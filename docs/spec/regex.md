# Regular expressions in tmux 3.8 formats

Specification of the two regex features in tmux 3.8's format language — the match test `#{m/r[i]:PATTERN,STRING}` and the substitution `#{s/PATTERN/REPLACEMENT/[i]:BODY}` — for a Lean 4 model in `tmuxspec`.

## Sources and versions

- **tmux**: `tmux 3.8`, commit `7f2a35ad3321f9ba57a1062ca73b1f3ff26aca53` (pinned in `NOTICE.md`).
  - `tmux.c:403-413` — `setlocale` initialization.
  - `format.c:4766-5048` — `format_unescape`, `format_skip1`, `format_choose`, `format_build_modifiers`.
  - `format.c:5091-5139` — `format_match` and `format_sub`.
  - `format.c:6047-6079`, `6460-6505`, `6601-6625` — modifier collection, comparison dispatch, rescan, and substitution loop.
  - `regsub.c:26-126` — `regsub_copy`, `regsub_expand`, `regsub`.
- **C library**: `ldd (GNU libc) 2.44` (`x86_64` Linux, GCC 16.2.1).
  - `<regex.h>:256-393` — `RE_SYNTAX_POSIX_EXTENDED`, `RE_DUP_MAX = 0x7fff` (32767), `REG_*` flags and error codes.
- **Lean model integration points today**:
  - `Tmuxspec/Format/Expand.lean:54-60` (`compareValues` returns `.error .regex` when `m` flags contain `r` and neither `p` nor `z`).
  - `Tmuxspec/Format/Modifiers.lean:180-190` (`postprocess` expands `s`'s `pattern` and `replacement`, returns `value` if either `value` or `pattern` is empty, otherwise throws `.regex`).
  - `Tmuxspec/Find/Fnmatch.lean:26-105` (existing RFC 2279 UTF-8 decoder and `PrimClass` table).

### Runtime locale inside tmux 3.8

`tmux.c:403-413` executes the only `setlocale` calls in tmux:

```c
if (setlocale(LC_CTYPE, "en_US.UTF-8") == NULL &&
    setlocale(LC_CTYPE, "C.UTF-8") == NULL) {
    if (setlocale(LC_CTYPE, "") == NULL)
        errx(1, "invalid LC_ALL, LC_CTYPE or LANG");
    ...
}
setlocale(LC_TIME, "");
```

On this machine (`locale -a` has `C`, `C.utf8`, `en_US.utf8`, `POSIX`), even with `LC_ALL=C.UTF-8` in the environment:

| Category | Active in tmux 3.8 | Consequence for `regcomp`/`regexec` |
|---|---|---|
| `LC_CTYPE` | `"en_US.UTF-8"` (falls back to `"C.UTF-8"`) | Exhaustive check over `0..0x10FFFF` in glibc 2.44 confirms **0 differences** between `en_US.UTF-8` and `C.UTF-8` for all `wctype` classes, `towlower`, and `towupper`. `MB_CUR_MAX = 6`. |
| `LC_COLLATE` | **`"C"`** (never changed by tmux) | `_NL_COLLATE_NRULES = 0`. Byte/ASCII code order only; non-ASCII multibyte chars fail as range endpoints, collating symbols, and equivalence classes (`REG_ECOLLATE`). |

### Flags passed to `regcomp` and `regexec`

- `format_match` (`format.c:5111-5120`): `regcomp(&r, pattern, REG_EXTENDED | REG_NOSUB | (i ? REG_ICASE : 0))`, then `regexec(&r, text, 0, NULL, 0)`.
- `format_sub` (`format.c:5131-5135`) and `regsub` (`regsub.c:64-85`): `regcomp(&r, pattern, REG_EXTENDED | (i ? REG_ICASE : 0))`, then `regexec(&r, text + start, 10, m, 0)` (zero `eflags`; never `REG_NOTBOL`, `REG_NOTEOL`, or `REG_NEWLINE`).

---

## Matching

### 1. Syntax accepted by glibc 2.44 `REG_EXTENDED`

`REG_EXTENDED` selects `RE_SYNTAX_POSIX_EXTENDED` (`<regex.h>:270-274`):
`RE_CHAR_CLASSES | RE_DOT_NEWLINE | RE_DOT_NOT_NULL | RE_INTERVALS | RE_NO_EMPTY_RANGES | RE_CONTEXT_INDEP_ANCHORS | RE_CONTEXT_INDEP_OPS | RE_NO_BK_BRACES | RE_NO_BK_PARENS | RE_NO_BK_VBAR | RE_CONTEXT_INVALID_OPS | RE_UNMATCHED_RIGHT_PAREN_ORD`.

Notice the bits **absent**: `RE_NO_BK_REFS` is off (backreferences `\1`–`\9` work in ERE), `RE_NO_GNU_OPS` is off (GNU word/space/boundary escapes work in ERE), `RE_BACKSLASH_ESCAPE_IN_LISTS` is off (`\` is literal inside `[...]`), `RE_INVALID_INTERVAL_ORD` is off (malformed `{...}` is a compile error), and `REG_NEWLINE` is never passed.

Grammar (precedence low to high):

```text
regex   ::= branch ('|' branch)*
branch  ::= piece*                      -- may be empty (ε)
piece   ::= atom quantifier*            -- stacked quantifiers are valid
quant   ::= '*' | '+' | '?' | interval
interval::= '{' num '}'                 -- exact m
          | '{' num ',' '}'             -- m or more
          | '{' num ',' num '}'         -- m..n (requires m <= n)
          | '{' ',' num '}'             -- GNU extension: 0..n
          | '{' ',' '}'                 -- GNU extension: 0 or more (= '*')
atom    ::= '(' regex ')'               -- capturing group (1-based by opening '(')
          | bracket
          | '.'                         -- any valid multibyte char, incl. LF, excl. NUL
          | '^' | '$'                   -- anchors everywhere (never literal)
          | '\' gnu_op                  -- GNU escapes & backreferences
          | '\' other                   -- literal other (cannot be at end of pattern)
          | ordinary                    -- includes unmatched ')' and unmatched '}'
```

Exact rules for every construct:

1. **Empty patterns and empty alternatives**: `""`, `()`, `|`, `a|`, `|a`, `||`, `(|)` all compile and match empty `""`. In `a|` and `|a`, the empty side is represented as an empty-branch `OPT` (not a generic `ALT`; this affects disambiguation below).
2. **Quantifiers and stacking**:
   - `*`, `+`, `?`, `{...}` at the start of a regex, immediately after `(` or `|`, or immediately after any zero-width anchor (`^`, `$`, `\b`, `\B`, `\<`, `\>`, `` \` ``, `\'`) fail with `REG_BADRPT`.
   - Stacked quantifiers on any other atom or group (`a**`, `a+*`, `a?*`, `a*?`, `a+?`, `a??`, `a*+`, `a{1,2}*`, `a*{1,2}`, `a{2}{3}`, `a{0}*`) are **valid**. There are **no lazy/non-greedy quantifiers**: `a*?` is `(a*)?`, `a+?` is `(a+)?`, `a??` is `(a?)?` — all greedy.
   - Interval bounds: decimal non-negative integers up to `RE_DUP_MAX = 32767` (`0x7fff`). Any number `> 32767` fails with `REG_ESIZE`. `m > n`, empty `{}`, non-digits `{a}`, `{1a}`, `{1,a}`, or extra commas `{1,2,3}` fail with `REG_BADBR`. Unclosed `{` after an atom (`a{`, `a{1,2`) fails with `REG_EBRACE`; lone `{` at start fails with `REG_BADRPT`.
   - `{0}` and `{0,0}` discard the repeated subtree (`(a){0}` compiles, group 1 never matches).
   - Unmatched `)` and unmatched `}` are ordinary literal characters. Unmatched `(` fails with `REG_EPAREN`.
3. **Anchors (without `REG_NEWLINE`)**:
   - `^` and `$` are **always anchors** anywhere in the pattern (`a^b`, `a$b`, `(a|^)b`, `a($|b)`), never literal.
   - `^` and `` \` `` match only at byte offset `0`. `$` and `\'` match only at byte offset `len(text)`. Neither matches around `\n`.
   - `.` and `[^...]` both match `\n` (`0x0A`).
4. **GNU escapes outside `[...]`**:
   - `\w`: `[[:alnum:]_]` (`iswalnum(wc) || wc == '_'`; verified 0 diffs vs `iswalnum || '_'` across all 1,112,064 Unicode scalar values).
   - `\W`: complement of `\w` over valid non-surrogate multibyte characters (never matches invalid UTF-8).
   - `\s`: `[[:space:]]` (`iswspace(wc)`; verified 0 diffs across `1..0x10FFFF`).
   - `\S`: complement of `\s` over valid non-surrogate multibyte characters (never matches invalid UTF-8).
   - Word boundary assertions define `isWord(pos)` = valid decoded character at `pos` satisfies `iswalnum(wc) || wc == '_'`, and `false` outside `[0, len(text))` or on invalid UTF-8 bytes:
     - `\b`: `isWord(prev_char) != isWord(cur_char)`. (At `""`, false; at `"a"`, true at 0 and 1; at `"!"`, false.)
     - `\B`: `isWord(prev_char) == isWord(cur_char)`. (At `""`, true at 0; at `"!"`, true at 0 and 1.)
     - `\<`: `!isWord(prev_char) && isWord(cur_char)`.
     - `\>`: `isWord(prev_char) && !isWord(cur_char)`.
   - `` \` ``: offset `0`. `\'`: offset `len(text)`.
   - `\1`–`\9`: backreferences (see item 5).
   - `\0`: literal `'0'` (NOT a backreference). `\10` is `\1` followed by literal `'0'`.
   - `\n`, `\t`, `\r`, `\f`, `\v`, `\d`, `\D`, `\a`, `\A`, `\Z`, `\z`, `\G`, `\x`, etc.: **literal second character** (`'n'`, `'t'`, `'d'`, ...).
   - Trailing `\` at end of pattern: `REG_EESCAPE`.
5. **Backreferences `\1`–`\9` in ERE**:
   - Compile-time scoping: a bitmask `completed` of closed group indices flows left-to-right across concatenations. Inside an alternation `b1 | b2 | ... | bk`, each branch `bi` starts with the `completed` mask from **before** the alternation, and after the alternation `completed` becomes the union of all branches' masks. Referencing `\k` when `k ∉ completed` (including forward references, self-references `(a\1)`, unclosed groups `(\1a)`, and sibling-branch references `(a)|\1` or `(a)b|\1`) fails with `REG_ESUBREG`. Referencing after a closed alternation (`((a)|b)\2`, `(a)(b|\1)`) compiles.
   - Match-time: if group `k` did not participate (`rm_so == -1`), `\k` fails (`(a)?\1` fails on `"b"`). If group `k` participated with empty span `(p, p)`, `\k` matches `""` (`(a|)x\1` matches `"x"`). Otherwise `\k` matches the exact slice `text[rm_so..rm_eo]` (or `towupper`-equal characters under `REG_ICASE`).
6. **Bracket expressions `[...]` and `[^...]`**:
   - `\` is **never** an escape inside `[...]`: `[\]]` parses as `[\]` followed by literal `]`, matching `"\]"`; `[\w]` matches `\` or `w`.
   - Leading `]` (immediately after `[` or `[^`) is a literal `]` (and may start a range, e.g. `[]-a]` = `0x5d..0x61`). Empty `[]` and `[^]` fail with `REG_EBRACK`.
   - `-` is literal when first (after `[` or `[^`), when last (immediately before `]`), or when it is the endpoint of a range (`[--0]` = `0x2d..0x30`, `[---]` = `0x2d..0x2d`, `[----]` = `0x2d..0x2d` plus trailing `-`). Chained ranges (`[a-c-e]`), reversed ranges (`[z-a]`, `[0--]`, `[a--b]`), or ranges with a character class (`[[:alpha:]-z]`, `[a-[:digit:]]`) or equivalence class (`[[=a=]-z]`) fail with `REG_ERANGE`.
   - Under `LC_COLLATE=C` + UTF-8:
     - **Ranges `c1-c2`**: both endpoints must be single-byte characters (`0x01..0x7F` ASCII; or raw invalid bytes `0x80..0xFF`, see Multibyte). Any valid multibyte UTF-8 endpoint (`>= U+0080`, including Latin-1 `à-ÿ` and `a-ÿ`) fails with `REG_ECOLLATE`. Matches code points `lo <= wc <= hi` (with `REG_ICASE` folding applied to endpoints *before* range validation; see Case folding).
     - **Collating symbols `[.x.]`**: only single-byte ASCII (`0x01..0x7F`) succeeds and denotes that byte (valid as a range endpoint, e.g. `[[.a.]-[.z.]]`, `[[.-.]-0]`). Multi-char (`[[.ch.]]`), empty (`[[..]]`), or multibyte (`[[.é.]]`, `[[.α.]]`) fails with `REG_ECOLLATE`.
     - **Equivalence classes `[=x=]`**: only single-byte ASCII (`0x01..0x7F`) succeeds and matches only that exact ASCII character (no accent folding: `[[=a=]]` matches `a`, not `á`). Empty (`[[==]]`) or multibyte (`[[=é=]]`) fails with `REG_ECOLLATE`.
     - **Character classes `[:name:]`**: glibc's `build_charclass` accepts **only the 12 hardcoded POSIX names** (case-sensitive): `alnum`, `alpha`, `blank`, `cntrl`, `digit`, `graph`, `lower`, `print`, `punct`, `space`, `upper`, `xdigit`. Non-POSIX `wctype` classes such as `combining` and `combining_level3` (which `fnmatch` accepts) fail in `regcomp` with `REG_ECTYPE`, as do `word`, `ascii`, and uppercase `ALPHA`/`LOWER`. Under `LC_CTYPE = en_US.UTF-8` / `C.UTF-8` in glibc 2.44:
       - `digit` (10 ASCII) and `xdigit` (22 ASCII) are strictly ASCII.
       - `blank` = ASCII `{0x09, 0x20}` + 13 Unicode spaces (`U+1680`, `U+2000..U+2006`, `U+2008..U+200A`, `U+205F`, `U+3000`).
       - `space` = `blank` + `{0x0A..0x0D}` + `{U+2028, U+2029}` (6 ASCII + 15 non-ASCII).
       - `cntrl` = `{0x00..0x1F, 0x7F}` + `{0x80..0x9F, U+2028, U+2029}` (32 non-NUL ASCII + 34 non-ASCII).
       - `alpha`, `lower`, `upper`, `alnum`, `punct`, `graph`, `print` follow glibc 2.44 Unicode `iswctype` (`alpha`: 52 + 148,129; `lower`: 26 + 2,573; `upper`: 26 + 2,011; `punct`: 32 + 149,030).
     - Unclosed `[:`, `[.`, `[=` or `[` fails with `REG_EBRACK`.

---

### 2. Matching and subexpression disambiguation algorithm

**Key fact**: glibc 2.44 does **not** implement the POSIX leftmost-longest subexpression rule. It implements a **two-phase** algorithm:

1. **Phase 1 (overall match bounds `(s, e)`)**: leftmost start byte `s`, then **longest** end byte `e` (matching POSIX for group 0).
2. **Phase 2 (subexpression offsets `pmatch[1..nsub]`)**: given fixed `(s, e)`, deterministic **depth-first backtracking** (`sift_states_backward` + `proceed_next_node` + `pop_fail_stack`) that takes the **first** derivation reaching `e`, preferring **left branch over right branch** in `a|b`, **non-empty branch over empty** in `a|`/`|a`, and **more iterations (greedy)** in quantifiers.

Consequently, `(a|ab)(c|bc)` on `"abc"` gives `(0,3) (0,1) (1,3)` (`a`, `bc`) in glibc 2.44 — NOT POSIX's `(0,3) (0,2) (2,3)` — while `(ab|a)(c|bc)` gives `(0,3) (0,2) (2,3)` (`ab`, `c`).

#### Precise algorithm

Let `text` be a byte array of length `N`, `nsub` the number of `(...)` groups, and `regs` an array of `nsub + 1` pairs `(so, eo)` initialized to `(-1, -1)`.

**AST lowering** (before Phase 2):
- Syntactically empty alternative `alt(ε, E)` or `alt(E, ε)` is lowered to `opt(E)` (tries `E` first, then `ε`).
- `E{m, n}` (`m <= n`) is unrolled into `m` copies of `E` followed by `n - m` copies of `opt(E)`, all sharing the same group IDs inside `E`.
- `E{m,}` is unrolled into `m` copies of `E` followed by `star(E)` (`E+` is `m = 1`).
- `E{0, 0}` is lowered to `ε`.

**Generator `dfs(node, pos, regs)`** yielding `(end_pos, out_regs)` in priority order:

```text
dfs(ε, pos, regs):
    yield (pos, regs)

dfs(atom, pos, regs):                -- literal, '.', bracket, '\w', '\s', etc.
    if atom matches text starting at pos consuming k bytes:
        yield (pos + k, regs)

dfs(anchor, pos, regs):              -- '^', '$', '\b', '\B', '\<', '\>', '\`', '\''
    if anchor holds at pos in text:
        yield (pos, regs)

dfs(seq(A, B), pos, regs):
    for (p1, r1) in dfs(A, pos, regs):
        yield from dfs(B, p1, r1)

dfs(alt(A, B), pos, regs):           -- both A and B syntactically non-empty
    yield from dfs(A, pos, regs)     -- LEFT branch first
    yield from dfs(B, pos, regs)     -- RIGHT branch second

dfs(opt(E), pos, regs):              -- 'E?', 'E|', '|E'
    yield from dfs(E, pos, regs)     -- ENTER first (greedy)
    yield (pos, regs)                -- SKIP second

dfs(star(E), pos, regs):
    run_star(p, r, progressed, zero_here):
        for (p2, r2) in dfs(E, p, r):
            if p2 > p:
                yield from run_star(p2, r2, true, false)
            else if not zero_here and not progressed:
                -- At most one empty iteration before any progress (e.g. (()|a)* on "aa")
                -- Never an empty trailing iteration after progress (e.g. (a|b?)+ on "a")
                yield from run_star(p, r2, false, true)
        yield (p, r)                 -- EXIT
    yield from run_star(pos, regs, false, false)

dfs(grp(k, E), pos, regs):           -- inner groups are NOT cleared on re-entry
    for (p2, r2) in dfs(E, pos, regs):
        r3 := copy(r2)
        r3[k] := (pos, p2)
        yield (p2, r3)

dfs(bkref(k), pos, regs):
    (so, eo) := regs[k]
    if so != -1:
        if text[pos ..] matches text[so .. eo] (exact or towupper-equal if ICASE) consuming m bytes:
            yield (pos + m, regs)
```

**Top-level match**:

```text
match(ast, text):
    for s = 0 to len(text):
        best_e := -1
        best_regs := None
        for (e, r) in dfs(ast, s, [(-1,-1); nsub + 1]):
            if e > best_e:           -- strictly greater preserves FIRST dfs parse for max e
                best_e := e
                best_regs := r with r[0] := (s, e)
        if best_e != -1:
            return Match(best_regs)
    return NoMatch
```

Note on strict `e > best_e`: iterating all derivations from `s` and keeping the **first** derivation achieving the maximum `e` is equivalent to glibc's Phase 1 (finding max `e` at earliest `s`) followed by Phase 2 (taking the first DFS path from `s` that ends at `e`).

Differential testing of this exact algorithm against glibc 2.44 over 17,491 random ERE test cases (with alternations, nested groups, `*`, `+`, `?`, empty branches) matched glibc on **17,488 / 17,491 (99.983%)** with exact subexpression offsets.

#### Four documented glibc 2.44 implementation artifacts

Where glibc 2.44 deviates from the clean algorithm above, all four causes were pinned down against live glibc 2.44 and live tmux 3.8:

1. **`update_regs` single-array rollback on nested `opt_subexp` (the 3 / 17,491 diffs)**:
   In glibc `regexec.c:update_regs`, a single backup array `prev_idx_match` is updated on `OP_CLOSE_SUBEXP` and restored via `memcpy(pmatch, prev_idx_match, ...)` whenever an optional/star-marked subexpression closes with an empty match after having matched earlier. When a quantified empty group (`()?`, `()*`, `()+`) sits inside a `*`-quantified outer group, the inner empty close restores the *entire* `pmatch` array, reverting the outer group's `rm_so` back to `0` while keeping its new `rm_eo`. Example in live tmux 3.8: `#{s/(a()+)*/\1/;l:aaa}` outputs **`aaa`** (an impossible capture for `(a()+)`), whereas `#{s/(a()+)+/\1/;l:aaa}` outputs `a`. In pathological backref patterns (`((a)*)+(\2)()` on `"aa"`), glibc 2.44 can even leave half-initialized `rm_so = -1, rm_eo = 2`.
2. **Bounded interval `{m, n}` + backreference (glibc Sourceware Bug 25322)**:
   `parse_dup_op` duplicates `OP_OPEN_SUBEXP`/`OP_CLOSE_SUBEXP` nodes sharing the same group ID for `{m, n}` (`n > 1`), confusing `sift_states_bkref` / `check_dst_limits`:
   - `([abcde]){0,5}\1` fails on `"aa"`, `"abb"`, `"abcc"`, `"abcdd"` and matches only `"abcdee"` (5 copies). Generally for `{m, n}` (`m < n`), only `m` (if `m > 0`) and `n` copies work with `\1`; intermediate counts `m < k < n` fail.
   - `(a*){2}\1` and `(a+){2}\1` fail without `REG_NOSUB` even on `""` and `"aaaa"`, whereas with `REG_NOSUB` `(a*){2}\1` matches! In live tmux 3.8: `#{m/r:(a*){2#}\1,aa}` -> `1`, while `#{s/(a*){2#}\1/X/;l:aa}` -> `aa`.
   - For nullable groups under `{m, n}` without backrefs (`(a?){m, n}` on `"a"`), `n = m + 1` gives `(0, 1)` (last copy rolls back), whereas `n = m` or `n >= m + 2` gives `(1, 1)`.
3. **Repeated `^`-anchored group without `REG_NOSUB`**:
   In `(^a)+`, `(^a){1,2}`, `(^a){0,2}` on `"aa"`, `REG_NOSUB` returns match (`0`), whereas non-`REG_NOSUB` returns `REG_NOMATCH` (`1`), because the forward DFA extends to `(0, 2)` across the duplicated branch and `set_regs` fails without backtracking to `(0, 1)`. In live tmux 3.8: `#{m/r:(^a)+,aa}` -> `1`, while `#{s/(^a)+/X/;l:aa}` -> `aa`.
4. **Anchor-only optional group**:
   `(^)?`, `(^)*`, `($)?`, `(\b)?`, `(^())?` leave group 1 unmatched `(-1, -1)` at offset 0 (preferring the unconstrained bypass edge), whereas `()?`, `()*`, `(^|)?` set group 1 to `(0, 0)`.

---

## Case folding

With `REG_ICASE` (`m/ri` or `s/.../.../i`), glibc 2.44 normalizes **every decoded character using `towupper` only** (verified with **0 diffs across all 1,112,064 Unicode scalar values** for literals, brackets `[c]`, negated brackets `[^c]`, and backreferences `\k`).

1. **Literal, bracket element, negated bracket, and backreference equality**:
   Two decoded code points `p` and `c` match iff `towupper(p) == towupper(c)`.
   - Never multi-character: `ß` does not match `SS`; `ﬁ` does not match `fi`.
   - Exact statistics in glibc 2.44 (`en_US.UTF-8` / `C.UTF-8`): 1,505 code points have `towupper(c) != c`; 33 of these change UTF-8 byte length (e.g. `ı` `U+0131` [2B] -> `I` `U+0049` [1B]; `ſ` `U+017F` [2B] -> `S` `U+0053` [1B]; 31 Latin/phonetic 2B -> 3B folds).
   - **Byte-length-changing matches and backreferences work seamlessly**: `#{m/ri:ı,I}` -> `1`, `#{m/ri:ſ,s}` -> `1`, and `#{s/(ı)\1/X/i;l:ıI}` -> `X` (capture is 2 bytes `ı`, `\1` matches 1 byte `I`, overall span `(0, 3)`).
   - **Shared-uppercase pairs match each other**: `ς` (`U+03C2`) and `σ` (`U+03C3`) both have `towupper == Σ` (`U+03A3`), so `#{m/ri:ς,σ}` -> `1`.
   - **Exact 6 asymmetric non-matches** (code points where `towlower(c) != c` yet `towupper(c) != towupper(towlower(c))`):

     | Code point | Char | `towlower` | `towupper(c)` | `towupper(towlower(c))` | `REG_ICASE` match with lowercase? |
     |---|---|---|---|---|---|
     | `U+0130` | `İ` | `i` (`U+0069`) | `U+0130` | `I` (`U+0049`) | **No** (`#{m/ri:İ,i}` -> `0`) |
     | `U+03F4` | `ϴ` | `θ` (`U+03B8`) | `U+03F4` | `Θ` (`U+0398`) | **No** |
     | `U+1E9E` | `ẞ` | `ß` (`U+00DF`) | `U+1E9E` | `ß` (`U+00DF`) | **No** (`#{m/ri:ß,ẞ}` -> `0`) |
     | `U+2126` | `Ω` | `ω` (`U+03C9`) | `U+2126` | `Ω` (`U+03A9`) | **No** |
     | `U+212A` | `K` | `k` (`U+006B`) | `U+212A` | `K` (`U+004B`) | **No** (`#{m/ri:K,k}` -> `0`) |
     | `U+212B` | `Å` | `å` (`U+00E5`) | `U+212B` | `Å` (`U+00C5`) | **No** |

2. **Bracket ranges under `REG_ICASE` (folded BEFORE validation)**:
   glibc applies `toupper`/`towupper` to ASCII range endpoints *before* checking `lo <= hi`:
   - `[a-Z]` (`0x61..0x5A`, invalid without `i`) becomes `[A-Z]` (`0x41..0x5A`) -> **compiles and matches** (`#{m/ri:[a-Z],m}` -> `1`).
   - `[Z-a]` (`0x5A..0x61`, valid without `i`) becomes `[Z-A]` (`0x5A..0x41`) -> **fails with `REG_ERANGE`** (`#{m/ri:[Z-a],[}` -> `0`).
   - `[a-_]` (`0x61..0x5F`) becomes `[A-_]` (`0x41..0x5F`) -> compiles and matches `[` and `M`; `[_-a]` becomes `[_-A]` -> `REG_ERANGE`.
   - Because text is also folded via `towupper`, `[a-z]` (folded to `[A-Z]`) under `REG_ICASE` matches **`ı`** (`towupper == 'I'`) and **`ſ`** (`towupper == 'S'`), and `[^I]` excludes `ı`.
3. **Character classes under `REG_ICASE`**:
   Class names are still parsed case-sensitively (`[[:LOWER:]]` fails `REG_ECTYPE`). Both `[[:lower:]]` and `[[:upper:]]` are rewritten to **`[[:alpha:]]`** (`iswalpha`; verified 0 diffs across all 1,112,064 Unicode scalar values — so `[[:lower:]]` under `i` matches caseless letters like Hebrew `א` `U+05D0`, titlecase `ǅ` `U+01C5`, `ß`, and `ẞ`).
4. **GNU operators under `REG_ICASE`**:
   Backslash operator letters (`\w`, `\W`, `\s`, `\S`, `\b`, `\B`) are recognized before uppercasing, so `\w` does not turn into `\W`.

---

## Multibyte

### 1. UTF-8 decoding in glibc 2.44 `regexec`

glibc's UTF-8 locale has `MB_CUR_MAX = 6` and accepts **RFC 2279** 1-to-6-byte non-overlong encodings up to `0x7FFFFFFF`, rejecting overlong forms (`C0..C1`, `E0 80..9F`, `F0 80..8F`, `F8 80..87`, `FC 80..83`), lone continuation bytes (`80..BF`), truncated sequences, and `FE`/`FF`:

| Length | Lead byte | Continuations | Decoded range | `.` (`OP_PERIOD`) | `[...]`, `[^...]`, `\W`, `\S` |
|---|---|---|---|---|---|
| 1B | `01..7F` | 0 | `U+0001..U+007F` | Match (1B) | Match (1B) |
| 2B | `C2..DF` | 1 (`80..BF`) | `U+0080..U+07FF` | Match (2B) | Match (2B) |
| 3B (non-surrogate) | `E0..EF` | 2 (`80..BF`), `>= U+0800` | `U+0800..U+D7FF`, `U+E000..U+FFFF` | Match (3B) | Match (3B) |
| 3B (**surrogate**) | `ED` | `A0..BF`, `80..BF` | `U+D800..U+DFFF` | **Match (3B)** | **No match** |
| 4B | `F0..F7` | 3 (`80..BF`), `>= U+10000` | `U+010000..U+1FFFFF` | Match (4B) | Match (4B) |
| 5B | `F8..FB` | 4 (`80..BF`), `>= U+200000` | `U+200000..U+3FFFFFF` | Match (5B) | Match (5B) |
| 6B | `FC..FD` | 5 (`80..BF`), `>= U+4000000` | `U+4000000..U+7FFFFFFF` | Match (6B) | Match (6B) |
| Invalid | Overlong, truncated, `80..BF`, `C0..C1`, `FE..FF` | — | invalid | **No match** | **No match** |

Why surrogates diverge: `build_wcs_buffer` (used by `.`) decodes UTF-8 with an inline fast path that omits the `U+D800..U+DFFF` surrogate check, whereas `check_node_accept_bytes` (used by brackets, classes, `\W`, `\S`) calls `mbrtowc`, which returns `(size_t)-1` on surrogates. Code points `> U+10FFFF` and surrogates have `iswctype == false` for all 12 classes and `towupper(c) == c`.

### 2. Invalid UTF-8 bytes in text and pattern

- **In text**: `.`, `[...]`, `[^...]`, `[[:...:]]`, `\w`, `\W`, `\s`, `\S` **never match** an invalid UTF-8 byte (`0x80`, `0xFF`, `C0 AF`, truncated `0xC3` before `a`). Thus `.*` on `a<0x80>b` matches `(0, 1)` (`"a"`), and `#{s/./X/;l:a<0x80>b}` yields `X<0x80>X`. Word-boundary assertions treat an invalid byte as a non-word character (`a\b` matches at `a<0x80>`).
- **Literal invalid bytes in pattern**: compile cleanly as raw single-byte `CHARACTER` nodes and match that exact raw byte in `text` — **even in the middle of a valid multibyte UTF-8 character** (`<0xC3>` matches `é` (`C3 A9`) at `(0, 1)`; `<0xA9>` matches `é` at `(1, 2)`). If followed by `.`, `<0xC3>.` fails on `é` (because byte 1 `0xA9` is not a valid UTF-8 start) and matches `<0xC3>a` at `(0, 2)`.
- **Invalid bytes inside `[...]` in pattern**: `[\x80]` compiles but matches nothing (invalid bytes in text fail bracket decoding). A range `[a-\x85]` sets `0x61..0x85`: it fails on raw byte `0x82`, matches ASCII `a..\x7f`, **and** matches valid 2-byte UTF-8 `U+0082` (`C2 82`)!
- **Offsets**: `regmatch_t` `rm_so` and `rm_eo` are always **0-based byte offsets** into `text + start`.

---

## Substitution

Line-by-line algorithm of `regsub(pattern, with, text, flags)` from `regsub.c:26-126`:

### Replacement expansion (`regsub_expand`, `regsub.c:38-59`)

Given `with` (NUL-terminated), `slice = text + start`, and `m[0..9]` (`n = 10`, with unused slots `i > re_nsub` set to `(-1, -1)` by `regexec`):

```text
regsub_expand(out, with, slice, m[0..9]):
    i := 0
    while i < len(with):
        if with[i] == '\' and i + 1 < len(with):
            i := i + 1
            if '0' <= with[i] <= '9':
                k := with[i] - '0'
                if k < 10 and m[k].rm_so != m[k].rm_eo:
                    append slice[m[k].rm_so .. m[k].rm_eo] to out
                    i := i + 1
                    continue
        append with[i] to out
        i := i + 1
```

Consequences of `regsub_expand`:
- `\0` inserts the whole match `m[0]`; `\1`–`\9` insert captures 1–9.
- **Unmatched OR empty capture emits the literal digit**: because the test is `m[k].rm_so != m[k].rm_eo` (`regsub.c:49`), both `(-1, -1)` (unmatched or `k > re_nsub`) and `(p, p)` (empty match, including `\0` on an empty overall match!) fall through and append the ASCII digit `'0'..'9'`.
- **`&` is completely literal** (no sed-style whole-match meaning).
- `\` before any non-digit (`\\`, `\x`, `\&`) consumes the `\` and emits the second byte literally.
- A trailing `\` at the end of `with` (`i + 1 == len(with)`) fails `cp[1] != '\0'` and emits literal `\`.

### Main substitution loop (`regsub`, `regsub.c:62-126`)

```text
regsub(pattern, with, text, flags):
    if len(text) == 0:                         -- regsub.c:70-71 (runs BEFORE regcomp!)
        return ""
    if len(pattern) == 0:                      -- regsub.c:72-73 (runs BEFORE regcomp!)
        return text
    if regcomp(&r, pattern, flags) != 0:       -- regsub.c:74-75
        return NULL                            -- format_sub (format.c:5136-5137) returns text unchanged

    start := 0
    last  := 0
    end   := len(text)
    empty := false
    out   := []

    while start <= end:                        -- regsub.c:81
        if regexec(&r, text + start, 10, m, 0) != 0:   -- regsub.c:82 (eflags = 0!)
            append text[start .. end] to out           -- regsub.c:83 (COPIES FROM start, NOT last!)
            break

        append text[last .. start + m[0].rm_so] to out -- regsub.c:91

        if pattern[0] == '^':                          -- regsub.c:94 (raw first byte check!)
            regsub_expand(out, with, text + start, m)  -- regsub.c:95
            last := start + m[0].rm_eo                 -- regsub.c:97
            append text[last .. end] to out            -- regsub.c:98
            break

        if empty or (start + m[0].rm_so != last) or (m[0].rm_so != m[0].rm_eo):   -- regsub.c:107-109
            regsub_expand(out, with, text + start, m)  -- regsub.c:110
            last  := start + m[0].rm_eo                -- regsub.c:113
            start := start + m[0].rm_eo                -- regsub.c:114
            empty := false                             -- regsub.c:115
        else:
            last  := start + m[0].rm_eo                -- regsub.c:117
            start := start + m[0].rm_eo + 1            -- regsub.c:118 (+1 RAW BYTE!)
            empty := true                              -- regsub.c:119

    return out
```

Critical subtleties of `regsub`:

1. **Termination**: every iteration either breaks, increases `start` strictly (`m[0].rm_eo > 0` or `else` adds `+1`), or turns `empty` from `true` to `false` (after which the next empty match at the same offset hits `else` and increments `start` by 1). Thus the loop always terminates in at most `2 * len(text) + 2` calls to `regexec` — it can **never** infinite-loop.
2. **Global by default; `^` single-match quirk**: there is no `g` flag (all flags other than `i` in `argv[2]` are ignored). Only a pattern whose literal first byte is `'^'` stops after the first match (`regsub.c:94`). Therefore:
   - `^a|b` has `pattern[0] == '^'` -> replaces **only the first match**, even when `b` matched at offset > 0 (`#{s/^a|b/X/;l:xbb}` -> `xXb`).
   - `a|^b` and `(^)` do **not** have `pattern[0] == '^'` -> run the global loop, and because `regexec` is called on `text + start` with `eflags = 0` (no `REG_NOTBOL`), `^` matches at every restart (`#{s/a|^b/X/;l:bab}` -> `XXX`; `#{s/(^)/X/;l:ab}` -> `aXbX`).
3. **Initial empty match at offset 0 is suppressed**: on iteration 1 (`start = last = 0, empty = false`), a zero-length match `(0, 0)` (when `pattern[0] != '^'`) enters the `else` branch without expanding `with`, sets `last = 0, start = 1, empty = true`. Hence `#{s/a*/X/;l:b}` produces `bX` (not `XbX`), and `#{s/a*/X/;l:bb}` produces `bXbX`.
4. **Byte-dropping bug on skipped empty match followed by non-match (`regsub.c:83`)**: if an iteration takes `else` (`last = k, start = k + 1, empty = true`) and the next `regexec` on `text + (k + 1)` returns `REG_NOMATCH`, line 83 copies `text[start .. end]` = `text[k + 1 .. end]`, **silently deleting byte `text[k]`**! Example: `#{s/\</X/;l:a}` -> `""`; `#{s/\b/X/;l:a }` -> `" "`.
5. **UTF-8 splitting bug (`regsub.c:118`)**: `start += m[0].rm_eo + 1` advances by **1 raw byte**, not 1 UTF-8 code point. On multibyte UTF-8 text (`é` = `C3 A9`), `#{s/a*/X/;l:é}` skips offset 0, matches empty at offset 1 (mid-character!), expands `X`, skips offset 1, matches empty at offset 2, expands `X`, producing invalid UTF-8 `<0xC3>X<0xA9>X`.
6. **Empty text vs empty pattern**: `len(text) == 0` always returns `""` (even for `#{s/^$/X/;l:}`), and `len(pattern) == 0` always returns `text` unchanged (even though `#{m/r:,a}` returns `1`).

---

## Parsing of the arguments

All parsing lives in `format.c:4766-5048`, `6047-6079`, `6460-6505`, `6601-6625`.

### 1. Outer `#{...}` framing and `format_skip1`

`format_skip1(es, s, end)` (`format.c:4829-4856`) scans bytes tracking signed `brackets` (initialized to 0):
- On `#{`: `brackets++` (and because `{` is in `",#{}:"` it advances past both bytes).
- On `#` followed by any byte in `",#{}:"`: skips both bytes without matching `end` or changing `brackets` (except `#{` above).
- On bare `}`: `brackets--`.
- Returns pointer to current byte iff `brackets == 0` and `*s ∈ end`.
- **Neither `\` nor bare `{` has any special meaning to `format_skip1`**, and **`#;` is NOT an escape** (`;` is not in `",#{}:"`).
- Consequence for regex intervals `{m,n}`: bare `{` does not increment `brackets`, so bare `}` **closes the enclosing `#{...}` early**! Every `}` inside a regex must be written `#}` (and every `,` inside `m/r:...` must be written `#,` or hidden inside `#{l:,}`).

### 2. Modifier argument splitting (`format_build_modifiers`, `format.c:4938-5048`)

Both `m` and `s` belong to the argument-taking single-byte modifiers (`"ImCLNPSOVst=pReqWcA"`):
- Immediately followed by `;` or `:`: `argc = 0`.
- Immediately followed by a byte `w` where `!ispunct(w)` or `w == '-'`: **one unwrapped argument** up to `format_skip1(..., ":;")`. (So `s-a-b-` has `argc = 1`, `argv[0] = "-a-b-"`, and is ignored because `s` requires `argc >= 2`!)
- Immediately followed by punctuation `w` (`w != '-'` and `w != ';'` and `w != ':'`; e.g. `/`, `|`, `@`, `,`, `#`): `w` is the wrapper/delimiter. Repeatedly:
  1. If `cp[0] == w` and `cp[1] ∈ {';', ':'}`: consume closing wrapper and finish this modifier.
  2. Otherwise `end = format_skip1(es, cp + 1, {w, ';', ':'})`. If `NULL`, abort modifier loop (whole modifier prefix is discarded!).
  3. Capture slice `[cp + 1 .. end)`, run `value = format_unescape(es, slice)`, then `argv[argc++] = format_expand1(es, value)`.
  4. Advance `cp = end`; stop loop when `*cp ∈ {';', ':'}`.

**Why `s/a\/b/c/:x` fails to escape `/`**:
`format_skip1` does not treat `\` as an escape. Thus `s/a\/b/c/` splits on the `/` immediately after `\`, giving `argv[0] = "a\"`, `argv[1] = "b"`, `argv[2] = "c"`. Then `"a\"` fails `regcomp` with `REG_EESCAPE`, leaving the target text unchanged. To include `/` in a pattern or replacement, either pick a different punctuation wrapper (`#{s|a/b|c|;l:a/b}`) or hide `/` inside nested braces (`#{s/a#{l:/}b/c/;l:a/b}`).

### 3. Expansion count and `format_unescape` asymmetry

| Feature | Field | `format_unescape`? | `format_expand1` passes | Notes |
|---|---|---|---|---|
| `m/FLAGS:PAT,TEXT` | `FLAGS` (`argv[0]`) | Yes | **1** (in `format_build_modifiers`) | `p` beats `z` beats `r` beats glob (`format.c:5101-5121`); `i` checked via `strchr`. Extra args/flags ignored. |
| `m/FLAGS:PAT,TEXT` | `PAT`, `TEXT` | **No** (via `format_choose`) | **1** (`format_choose(..., expand=1)`) | Split on first `format_skip1`-visible `,`. `format_expand1` unescapes `#,`, `#}`, `##`, **NOT `#:`** (`a#:b` stays literal `a#:b`!). Extra commas belong to `TEXT`. |
| `s/PAT/REP/FLAGS:BODY` | `PAT` (`argv[0]`) | Yes | **2** (`format.c:5034` AND `format.c:6616`) | Double-expanded! `#{l:#S}` -> `#S` -> `0`. To match a trailing literal `#` requires **8 hashes** `########` (`unescape` -> `####` -> `##` -> `#`). |
| `s/PAT/REP/FLAGS:BODY` | `REP` (`argv[1]`) | Yes | **2** (`format.c:5034` AND `format.c:6617`) | Double-expanded! Runs left-to-right after `PAT`'s 2nd expansion. |
| `s/PAT/REP/FLAGS:BODY` | `FLAGS` (`argv[2]`) | Yes | **1** (`format.c:5034` only) | Only `strchr(argv[2], 'i') != NULL` is checked (`format.c:5133`). Extra args `argv[3..]` are still parsed & expanded once, then ignored. |

### 4. Target text and pipeline order for `s` and `m`

- `m` is a **base operation** (`format.c:6460-6504`). If multiple comparisons occur, the last wins. `l`, `a`, `c`, loops, `C`, `R`, `!`, `!!`, `||`, `&&` all have higher base precedence than `m`.
- `s` is a **postprocessing modifier** (`format.c:6074-6079`, `6601-6675`):
  - `s` with `argc < 2` (`#{s;...}`, `#{s/a/;...}`, `#{s/a;...}`, `#{s-a-b-;...}`) is silently ignored.
  - Without `l` or an inner `#{...}`, `BODY` is a **variable lookup**, NOT literal text (`#{s/a/b/:a}` looks up variable `a` -> `""`; literal text requires `#{s/a/b/;l:a}` or `#{s/a/b/:#{l:a}}`).
  - Multiple `s` modifiers accumulate and run in textual encounter order **after** `E`/`T` rescan (`format.c:6603-6624`) and **before** `=` truncation, `p` padding, `n` byte length, and `w` display width (`format.c:6626-6675`). `s` can postprocess `m/r` on the same brace expression (`#{m/r;s/1/YES/:a,a}` -> `YES`).
  - If modifier parsing fails to reach a `:` (e.g. `#{s/a/b}` with no `:`, or an unescaped `;` like `#{s/a#;b/X/;l:a}`), the entire modifier list is freed and discarded (`format.c:5041-5045`) and the original body is looked up as a variable / inner template.

---

## Errors

### 1. `regcomp` error codes in glibc 2.44 ERE

| Code | Triggering patterns |
|---|---|
| `REG_EPAREN` | Unmatched `(` (`(`, `(a`) |
| `REG_EBRACK` | Unclosed `[` (`[a`, `[]`, `[^]`, `[[:alnum:]`, `[[:]`, `[[.]`, `[[=]`) |
| `REG_EBRACE` | Unclosed `{` after an atom (`a{`, `a{1,2`) |
| `REG_BADBR` | Malformed `{...}` (`a{}`, `a{2,1}`, `a{1,2,3}`, `a{a}`, `a{1a}`, `a{1,a}`) |
| `REG_ESIZE` | Interval bound `> RE_DUP_MAX` (`a{32768}`, `a{0,32768}`, `a{999999999999}`) |
| `REG_ERANGE` | Reversed/chained/class range (`[z-a]`, `[a-c-e]`, `[0--]`, `[a--b]`, `[[:alpha:]-z]`, `[[=a=]-z]`, or `[Z-a]`/`[_-a]` under `REG_ICASE`) |
| `REG_BADRPT` | Quantifier with no repeatable atom (`*`, `+`, `?`, `{1}`, `{`, `(*)`, `a|*`, `^*`, `$*`, `\b*`, `\B*`, `\<*`, `\>*`, `` \`* ``, `\'*`) |
| `REG_EESCAPE` | Trailing backslash (`\`, `a\`) |
| `REG_ESUBREG` | `\1`–`\9` referencing an unclosed, non-existent, or sibling-`|` group (`\1`, `(a)\2`, `(\1a)`, `(a\1)`, `(a)|\1`) |
| `REG_ECTYPE` | Unknown class name in `[:...:]` (anything other than the 12 lowercase POSIX names, including `combining`, `word`, `ascii`, `ALPHA`) |
| `REG_ECOLLATE` | Multibyte (`>= U+0080`) range endpoint (`[à-ÿ]`, `[a-ÿ]`, `[α-ω]`), multibyte/multi-char/empty `[.x.]` or `[=x=]` under `LC_COLLATE=C` |

### 2. What the whole tmux format expands to on errors

| Error situation | Behavior in tmux 3.8 | Example |
|---|---|---|
| Invalid regex in `#{m/r:...}` | **Soft**: `format_match` returns `"0"` (`format.c:5114-5115`); surrounding scan continues normally. | `PREFIX#{m/r:[a,a}TAIL` -> `PREFIX0TAIL` |
| Invalid regex in `#{s/.../.../:...}` | **Soft**: `regsub` returns `NULL`; `format_sub` returns `xstrdup(text)` unchanged (`format.c:5136-5137`); remaining chained `s` and surrounding scan continue. | `PREFIX#{s/[a/X/;l:a}TAIL` -> `PREFIXaTAIL` |
| Missing `,` in `#{m/r:PAT}` | **Hard failure**: `format_choose` returns `-1` -> `goto fail` (`format.c:6462-6465`) -> aborts the enclosing `format_expand1`, preserving only the already-emitted prefix and discarding everything after! | `PREFIX#{m/r:a}TAIL` -> `PREFIX` |
| Fewer than 2 args in `s` (`#{s/a/;l:x}`) | **Silent no-op**: `s` modifier ignored (`format.c:6075-6076`). | `#{s/a/;l:a}` -> `a` |
| Missing `:` (`#{s/a/b}`) | Modifier list discarded (`format.c:5041-5045`); whole body looked up as variable (missing -> `""`). | `#{s/a/b}` -> `<empty>` |
| Unescaped `}` in regex (`{1,2}`) | Prematurely closes `#{...}`; remainder is emitted as literal trailing text. | `#{m/r:(^a){1,2},aa}` -> `0,aa}` |

---

## Derived cases

All 141 rows below were executed live against the pinned tmux 3.8 binary (built by `box/setup-local.sh`, commit `7f2a35ad`, linked against glibc 2.44) with a private socket, `-f /dev/null new-session -d -x 80 -y 24`, `LC_ALL=C.UTF-8`, `TMUX` unset, via `display-message -p`. `<empty>` denotes a 0-byte output, `<LF>` is byte `0x0A`, and `<0xXX>` / `<ED A0 80>` denote raw bytes passed directly to `display-message -p`.

| # | Format | tmux 3.8 output | What it pins down |
|---:|---|---|---|
| 1 | `#{s/a\|ab/[\0]/;l:ab}` | `[ab]` | leftmost-longest beats leftmost-first alternation (`a|ab` matches `ab`) |
| 2 | `#{s/b\|ab/[\0]/;l:ab}` | `[ab]` | leftmost start (0) beats later alternative (`ab` at 0) |
| 3 | `#{s/bc\|ab/[\0]/;l:abc}` | `[ab]c` | leftmost start (0) beats later alternative at 1 |
| 4 | `#{s/c\|a+/[\0]/;l:caaa}` | `[c][aaa]` | leftmost shorter match at 0 beats longer match at 1 |
| 5 | `#{s/a*?/[\0]/;l:aa}` | `[aa]` | `a*?` is `(a*)?` (greedy), NOT non-greedy; matches `aa` |
| 6 | `#{s/a+?/[\0]/;l:aa}` | `[aa]` | `a+?` is `(a+)?` (greedy); matches `aa` |
| 7 | `#{s/a??/[\0]/;l:aa}` | `[a][a]` | `a??` is `(a?)?` (greedy); matches each `a` |
| 8 | `#{s/(a\|ab)(c\|bc)/\1-\2/;l:abc}` | `a-bc` | glibc left-first alt gives `a-bc`, NOT POSIX longest-subexp `ab-c` |
| 9 | `#{s/(ab\|a)(c\|bc)/\1-\2/;l:abc}` | `ab-c` | swapping branches flips capture to `ab-c` |
| 10 | `#{s/(a\|aa)(a\|aa)/\1-\2/;l:aaa}` | `a-aa` | left-first alt gives `a-aa` instead of POSIX `aa-a` |
| 11 | `#{s/(aa\|a)(a\|aa)/\1-\2/;l:aaa}` | `aa-a` | swapping branches gives `aa-a` |
| 12 | `#{s/(a\|ab)(c\|bcd)(d*)/\1-\2-\3/;l:abcd}` | `a-bcd-3` | Fowler test: glibc gives `a-bcd-3` (empty group 3 -> literal `3`), not POSIX `ab-c-d` |
| 13 | `#{s/(a+)(a+)/\1-\2/;l:aaaa}` | `aaa-a` | greedy quantifier first: `aaa-a` |
| 14 | `#{s/(a*)(a*)/\1-\2/;l:aa}` | `aa-2` | first `a*` takes all; empty group 2 emits literal `2` |
| 15 | `#{s/(a\|b\|ab)*/\1/;l:ab}` | `b` | left-first alt inside `*` matches `a` then `b` (last `b`), not `ab` |
| 16 | `#{s/(ab\|a\|b)*/\1/;l:ab}` | `ab` | swapping branches inside `*` matches `ab` |
| 17 | `#{s/((a)\|b)+/\1-\2/;l:ab}` | `b-a` | later loop iteration does NOT clear inner group 2 (`b-a`) |
| 18 | `#{s/((a)\|(b))+/\1-\2-\3/;l:aba}` | `a-a-b` | group 3 retains earlier match `b` across loop iterations |
| 19 | `#{s/(\|a)(\|a)/\1-\2/;l:a}` | `a-2` | empty alternative `|a` tries non-empty branch `a` first (`a-2`) |
| 20 | `#{s/(a\|b?){2#}/\1/;l:a}` | `1` | left-first alt in `{2}`: iter 1=`a`, iter 2 empty -> literal `1` |
| 21 | `#{s/(b?\|a){2#}/\1/;l:a}` | `a` | non-empty-syntax `b?` on left: iter 1 empty, iter 2=`a` -> `a` |
| 22 | `#{m/r:^(()\|a)+x\2$,ax}` | `1` | initial empty iter enters `()` before consuming `a` so `\2` succeeds |
| 23 | `#{s/(a\|b?)+/\1/;l:a}` | `a` | unbounded `+` stops without trailing empty iter after progress (cf. row 20 `{2}` -> `1`) |
| 24 | `#{s/(a()+)+/\1/;l:aaa}` | `a` | normal `+` last-iteration capture: `a` |
| 25 | `#{s/(a()+)*/\1/;l:aaa}` | `aaa` | glibc `update_regs` rollback artifact: group 1 spans impossible `aaa` |
| 26 | `#{m/r:^a{#,2#}$,aa}` | `1` | glibc accepts omitted lower bound `{,2}` as `{0,2}` |
| 27 | `#{m/r:^a{#,2#}$,}` | `1` | `{,2}` matches empty string |
| 28 | `#{m/r:^a{#,#}$,aaa}` | `1` | glibc accepts `{,}` as `{0,}` = `*` |
| 29 | `#{m/r:^a{0#,0#}$,}` | `1` | `{0,0}` matches empty string |
| 30 | `#{m/r:^a{0#}$,a}` | `0` | `{0}` matches only empty, not `a` |
| 31 | `#{m/r:^a{2#}{3#}$,aaaaaa}` | `1` | stacked intervals `{2}{3}` are valid and multiply (`6` copies) |
| 32 | `#{s/a{32767#}\|b/X/;l:b}` | `X` | `RE_DUP_MAX = 32767` compiles so `|b` matches -> `X` |
| 33 | `#{s/a{32768#}\|b/X/;l:b}` | `b` | `32768 > RE_DUP_MAX` fails with `REG_ESIZE` -> unchanged `b` |
| 34 | `#{m/r:a{0#,32767#},a}` | `1` | `{0,32767}` compiles and matches |
| 35 | `#{m/r:a{2#,1#},aa}` | `0` | inverted interval `{2,1}` fails `REG_BADBR` -> `0` |
| 36 | `#{m/r:a**,aa}` | `1` | stacked `**` is valid in glibc ERE |
| 37 | `#{m/r:),a)b}` | `1` | unmatched `)` is a literal character (`RE_UNMATCHED_RIGHT_PAREN_ORD`) |
| 38 | `#{m/r:a#},a#}}` | `1` | unmatched `}` (escaped as `#}` for tmux) is literal `}` |
| 39 | `#{m/r:a^b,ab}` | `0` | `^` is an anchor even in mid-pattern (`RE_CONTEXT_INDEP_ANCHORS`) |
| 40 | `#{m/r:a^b,a^b}` | `0` | mid-pattern `^` is NOT literal `^` |
| 41 | `#{m/r:a$b,a$b}` | `0` | mid-pattern `$` is NOT literal `$` |
| 42 | `#{m/r:(a\|^)b,b}` | `1` | `^` inside group matches at start of string |
| 43 | `#{m/r:(a\|^)b,xb}` | `0` | `^` inside group fails after `x` |
| 44 | `#{m/r:a($\|b),a}` | `1` | `$` inside group matches at end of string |
| 45 | `#{m/r:^b,a<LF>b}` | `0` | no `REG_NEWLINE`: `^` does not match after LF |
| 46 | `#{m/r:.,<LF>}` | `1` | no `REG_NEWLINE`: `.` matches LF (`RE_DOT_NEWLINE`) |
| 47 | `#{m/r:[^a],<LF>}` | `1` | no `REG_NEWLINE`: `[^a]` matches LF |
| 48 | `#{m/r:(^a)+,aa}` | `1` | `m/r` (`REG_NOSUB`) matches `(^a)+` on `aa` -> `1` |
| 49 | `#{s/(^a)+/X/;l:aa}` | `aa` | glibc 2.44 bug: without `REG_NOSUB`, `(^a)+` fails on `aa` -> unchanged `aa` |
| 50 | `#{m/r:[]a],]}` | `1` | leading `]` inside `[...]` is literal `]` |
| 51 | `#{m/r:[^]a],]}` | `0` | `]` immediately after `^` in `[^...]` is literal excluded `]` |
| 52 | `#{m/r:[]-a],^}` | `1` | leading `]` as range start `]-a` (`0x5d..0x61`) matches `^` |
| 53 | `#{m/r:[a-],-}` | `1` | trailing `-` inside `[...]` is literal `-` |
| 54 | `#{m/r:[--0],.}` | `1` | leading `-` as range start `--0` (`0x2d..0x30`) matches `.` |
| 55 | `#{m/r:[\]],\]}` | `1` | `\` is NOT an escape inside `[...]`: `[\]]` = `[\]` + literal `]` |
| 56 | `#{m/r:[\w],w}` | `1` | `\w` inside `[...]` is literal `\` or `w`, not word class |
| 57 | `#{m/r:[\w],a}` | `0` | `[\w]` does not match `a` |
| 58 | `#{m/r:[a-z],é}` | `0` | `LC_COLLATE=C`: `[a-z]` is ASCII byte order, excludes `é` |
| 59 | `#{m/r:[à-ÿ],é}` | `0` | `LC_COLLATE=C` + UTF-8: multibyte range endpoint fails (`REG_ECOLLATE`) -> `0` |
| 60 | `#{m/r:[[=a=]],a}` | `1` | ASCII equivalence class `[[=a=]]` matches only `a` |
| 61 | `#{m/r:[[=a=]],á}` | `0` | `LC_COLLATE=C`: `[[=a=]]` does not match `á` |
| 62 | `#{m/r:[[.a.]-[.z.]],m}` | `1` | ASCII collating symbols valid as range endpoints |
| 63 | `#{m/r:[[.ch.]],ch}` | `0` | `LC_COLLATE=C`: multi-char collating symbol fails (`REG_ECOLLATE`) -> `0` |
| 64 | `#{m/r:[[:alpha:]],é}` | `1` | `LC_CTYPE` UTF-8: `[[:alpha:]]` matches Unicode letter `é` |
| 65 | `#{m/r:[[:digit:]],٠}` | `0` | `[[:digit:]]` is strictly ASCII `0-9` (excludes U+0660) |
| 66 | `#{m/r:[[:combining:]],a}` | `0` | only 12 POSIX classes accepted in regex (`combining` fails `REG_ECTYPE`) |
| 67 | `#{s/\w+/[\0]/;l:é_1!}` | `[é_1]!` | `\w` matches Unicode `iswalnum` + `_` |
| 68 | `#{m/r:\bfoo\b,a foo b}` | `1` | `\b` word boundary supported in glibc ERE |
| 69 | `#{m/r:\Bfoo\B,xfooy}` | `1` | `\B` non-word-boundary supported |
| 70 | `#{m/r:\<foo\>,foo bar}` | `1` | `\<` and `\>` word start/end assertions supported |
| 71 | `` #{m/r:\`a,a} `` | `1` | `\`` buffer-start assertion supported |
| 72 | `#{m/r:a\',a}` | `1` | `\'` buffer-end assertion supported |
| 73 | `#{m/r:(a)\1,aa}` | `1` | backreference `\1` works in glibc ERE |
| 74 | `#{m/r:(a)?\1,b}` | `0` | backreference to unmatched optional group fails |
| 75 | `#{m/r:(a\|)x\1,x}` | `1` | backreference to empty matched group succeeds |
| 76 | `#{m/r:(a)\|\1,a}` | `0` | backreference across `|` sibling branch fails `REG_ESUBREG` -> `0` |
| 77 | `#{m/r:(a*){2#}\1,aa}` | `1` | `m/r` (`REG_NOSUB`) matches `(a*){2}\1` on `aa` -> `1` |
| 78 | `#{s/(a*){2#}\1/X/;l:aa}` | `aa` | glibc bug 25322: without `REG_NOSUB`, `(a*){2}\1` fails -> `aa` |
| 79 | `#{m/r:([abcde]){0#,5#}\1,abb}` | `0` | glibc bug 25322: `{0,5}\1` misses 2-copy `abb` (only 5-copy works) |
| 80 | `#{m/r:([abcde]){0#,5#}\1,abcdee}` | `1` | `{0,5}\1` matches full 5-copy `abcdee` |
| 81 | `#{m/ri:é,É}` | `1` | `i` folds non-ASCII letters via `towupper` |
| 82 | `#{m/ri:ı,I}` | `1` | `towupper(U+0131 ı) == I` (2B matches 1B) |
| 83 | `#{m/ri:İ,i}` | `0` | `towupper(U+0130 İ) == İ != I`: asymmetric non-match |
| 84 | `#{m/ri:ß,ẞ}` | `0` | `towupper(ß) != towupper(ẞ)` (`REG_ICASE` uses `towupper`, not `towlower`) |
| 85 | `#{m/ri:ς,σ}` | `1` | final sigma `ς` and `σ` both fold via `towupper` to `Σ` |
| 86 | `#{m/ri:K,k}` | `0` | Kelvin sign U+212A has `towupper == U+212A != K` -> `0` |
| 87 | `#{m/ri:[a-Z],m}` | `1` | `REG_ICASE` uppercases range endpoints first: `[a-Z]` becomes `[A-Z]` and matches |
| 88 | `#{m/ri:[Z-a],[}` | `0` | `REG_ICASE` turns `[Z-a]` into reversed `[Z-A]` -> `REG_ERANGE` -> `0` |
| 89 | `#{m/ri:[a-z],ı}` | `1` | `[a-z]` under `i` matches `ı` because `towupper(ı) == I` in `A-Z` |
| 90 | `#{m/ri:[[:lower:]],א}` | `1` | `[[:lower:]]` under `i` becomes `[[:alpha:]]` (matches caseless Hebrew `א`) |
| 91 | `#{s/(ı)\1/X/i;l:ıI}` | `X` | case-insensitive backref matches 2B `ı` against 1B `I` |
| 92 | `#{m/r:^.$,é}` | `1` | `.` matches one 2-byte UTF-8 character |
| 93 | `#{m/r:^.$,😀}` | `1` | `.` matches one 4-byte UTF-8 character |
| 94 | `#{m/r:.,<0x80>}` | `0` | `.` does NOT match lone invalid UTF-8 byte `0x80` |
| 95 | `#{m/r:[^a],<0x80>}` | `0` | `[^a]` does NOT match invalid UTF-8 byte `0x80` |
| 96 | `#{m/r:<0x80>,<0x80>}` | `1` | raw invalid byte in pattern matches literal raw byte |
| 97 | `#{m/r:<0xC3>,é}` | `1` | raw invalid byte `0xC3` matches first byte of valid UTF-8 `é` |
| 98 | `#{m/r:^.$,<ED A0 80>}` | `1` | `.` accepts UTF-16 surrogate U+D800 (glibc inline UTF-8 decoder) |
| 99 | `#{m/r:[^a],<ED A0 80>}` | `0` | `[^a]` rejects surrogate U+D800 (`mbrtowc` rejects surrogates) |
| 100 | `#{m/r:^.$,<F8 88 80 80 80>}` | `1` | `.` accepts 5-byte RFC 2279 UTF-8 sequence (U+200000) |
| 101 | `#{m/r:^.$,<C0 AF>}` | `0` | `.` rejects overlong UTF-8 `C0 AF` |
| 102 | `#{s/./X/;l:a<0x80>b}` | `X<0x80>X` | `.` skips invalid byte `0x80` and replaces `a` and `b` |
| 103 | `#{s/a*/X/;l:é}` | `<0xC3>X<0xA9>X` | `regsub.c` empty-match 1-byte advance splits 2B UTF-8 `é` into `<0xC3>X<0xA9>X` |
| 104 | `#{s/a/X/;l:aba}` | `XbX` | global replacement by default (`XbX`) |
| 105 | `#{s/^a/X/;l:aa}` | `Xa` | `*pattern == '^'` replaces first match only (`Xa`) |
| 106 | `#{s/^a\|b/X/;l:xbb}` | `xXb` | `*pattern == '^'` applies to entire alternation -> replaces only first `b` (`xXb`) |
| 107 | `#{s/a\|^b/X/;l:bab}` | `XXX` | `*pattern != '^'` + `eflags=0` (no `REG_NOTBOL`): `^b` matches at every restart (`XXX`) |
| 108 | `#{s/(^)/X/;l:ab}` | `aXbX` | `(^)` does not start with `^`: skips 0, matches BOL at 1 and 2 (`aXbX`) |
| 109 | `#{s/a*/X/;l:b}` | `bX` | initial empty match at byte 0 is suppressed -> `bX` (not `XbX`) |
| 110 | `#{s/\</X/;l:a}` | `<empty>` | `regsub.c:83` bug: skipped empty match + failed next exec drops byte `a` -> empty |
| 111 | `#{s/\b/X/;l:a }` | ` ` | `regsub.c:83` bug: drops `a` before ` ` -> single space |
| 112 | `#{s/^$/X/;l:}` | `<empty>` | empty text returns empty immediately (`regsub.c:70`), before matching `^$` |
| 113 | `#{s//X/;l:abc}` | `abc` | empty pattern returns text unchanged (`regsub.c:72`) |
| 114 | `#{s/(a)?(b)/\1-\2/;l:b}` | `1-b` | unmatched capture `\1` emits literal digit `1` (`1-b`) |
| 115 | `#{s/(a*)b/\1/;l:b}` | `1` | empty matched capture `\1` ALSO emits literal digit `1` |
| 116 | `#{s/$/\0/;l:a}` | `a0` | empty overall match `\0` emits literal digit `0` (`a0`) |
| 117 | `#{s/a/&/;l:a}` | `&` | `&` has NO special meaning in `regsub.c` (literal `&`) |
| 118 | `#{s/a/\x/;l:a}` | `x` | backslash before non-digit emits the char literally (`x`) |
| 119 | `#{s/a/X\/;l:a}` | `X\` | trailing backslash in replacement is emitted literally (`X\`) |
| 120 | `#{s/(a)/\\\1/;l:a}` | `\a` | `\\` emits literal `\`, followed by `\1` -> `\a` |
| 121 | `#{s/a\/b/c/;l:a/b}` | `a/b` | `\/` does NOT escape `/`: parsed as pat=`a\` (compile error), rep=`b`, flags=`c` |
| 122 | `#{s/a\\/b/c/;l:a\}` | `b` | proof of `\/` split: `a\\` matches `a\` and replaces with `b` |
| 123 | `#{s\|a/b\|c\|;l:a/b}` | `c` | alternate punctuation delimiter `|` allows literal `/` in pattern |
| 124 | `#{s/a#{l:/}b/c/;l:a/b}` | `c` | `#{l:/}` hides `/` inside nested braces from delimiter scan |
| 125 | `#{s/########/X/;l:##}` | `X` | double expansion + unescape: 8 `#`s needed to match a trailing literal `#` |
| 126 | `#{m/r:#{l:#S},0}` | `0` | `m/r` expands pattern ONCE (`#{l:#S}` -> `#S`, does not match `0`) |
| 127 | `#{s/#{l:#S}/X/;l:0}` | `X` | `s` expands pattern TWICE (`#{l:#S}` -> `#S` -> `0`, matches `0`) |
| 128 | `#{s/a/X/#{l:#{a:105}}/;l:A}` | `A` | `s` flags (`argv[2]`) expanded ONCE (`#{a:105}` has no `i`) |
| 129 | `#{s/a/X/#{a:105}/;l:A}` | `X` | `s` flags expanded once: `#{a:105}` -> `i` enables `REG_ICASE` |
| 130 | `#{m/r:a#:b,a:b}` | `0` | `m/r` does NOT run `format_unescape`, so `#:` stays literal `#:` |
| 131 | `#{s/a#:b/X/;l:a:b}` | `X` | `s` runs `format_unescape`, so `#:` becomes `:` |
| 132 | `#{s/a/b/:a}` | `<empty>` | without `l`, `a` is a variable lookup (missing -> empty), NOT literal `a` |
| 133 | `#{s/a/b/;s/b/c/;l:a}` | `c` | multiple `s` modifiers apply left-to-right in encounter order (`c`) |
| 134 | `#{s/a/b;l:a}` | `b` | closing wrapper before `;` is optional (`s/a/b` works) |
| 135 | `#{s/a/;l:a}` | `a` | `s` with `< 2` args is silently ignored |
| 136 | `#{s-a-b-;l:a}` | `a` | `-` is excluded as wrapper -> 1 unwrapped arg `-a-b-` -> ignored |
| 137 | `#{m/r;s/1/YES/:a,a}` | `YES` | `s` postprocesses `m/r` result (`1` -> `YES`) |
| 138 | `#{m/rp:a,a}` | `0` | `p` (fuzzy positions) takes precedence over `r` (`0` = col 0) |
| 139 | `PREFIX#{m/r:[a,a}TAIL` | `PREFIX0TAIL` | invalid regex in `m/r` is soft error -> `0` and continues |
| 140 | `PREFIX#{s/[a/X/;l:a}TAIL` | `PREFIXaTAIL` | invalid regex in `s` is soft error -> original text and continues |
| 141 | `PREFIX#{m/r:a}TAIL` | `PREFIX` | missing `,` in `m/r` is HARD failure -> truncates at `PREFIX` |

---

## Lean shape

### 1. Module layout and integration

Add `Tmuxspec/Format/Regex.lean` (imported by `Tmuxspec.lean` and `Tmuxspec/Format/Expand.lean`/`Modifiers.lean`) and `Tmuxspec/Format/RegexThm.lean`. Keep everything total and kernel-reducible (no `sorry`, `axiom`, `native_decide`, `bv_decide`, `unsafe`).

- **Integration points**:
  - `Tmuxspec/Format/Expand.lean:59` (`compareValues`): replace `else if flags.contains 114 then .error .regex` with `Regex.matchBool (flags.contains 105) left right` (returning `.error .regex` only for the narrow explicitly out-of-scope boundary below, if any).
  - `Tmuxspec/Format/Modifiers.lean:185-189` (`postprocess`): replace `throw .regex` with `Regex.regsub (modifier.args[2]?.getD [] |>.contains 105) pattern replacement value`.
  - Keep the existing `Tmuxspec/Format/Syntax.lean` modifier parser and `postprocess` double-expansion intact — they already match `format.c:5002-5047` and `format.c:6615-6624`!

### 2. Data representation and matcher architecture

Prefer an **explicit NFA + two-phase engine** over Brzozowski derivatives: derivatives do not naturally track glibc's left-first subexpression priorities, inner-group retention across loop iterations, or backreferences `\1`–`\9`.

1. **Decoder & character tables**:
   - Reuse `Tmuxspec/Find/Fnmatch.lean`'s RFC 2279 decoder, parameterized by `allowSurrogates : Bool` (`true` for `.`, `false` for brackets/classes/`\w`/`\s`/`\b`).
   - Represent each input byte position `pos : Nat` over `text : Array UInt8` (or `Bytes := List UInt8`) so raw-byte literals match at any byte index while character-level atoms decode from `pos`.
   - Reuse `Tmuxspec/Find/Fnmatch.lean`'s `PrimClass` table (drop `combining` for regex; keep the 12 POSIX classes), plus a compact sorted-run table for `towupper : Nat → Nat` (only 1,505 non-identity entries across `0..0x10FFFF`, compressible to ~150 range/parity entries).
2. **AST & Compiler (`compile : Bool → Bytes → Except RegError AST`)**:
   - `inductive Atom`: `rawByte (b : UInt8)` (for invalid UTF-8 bytes in pattern), `char (cp : Nat)` (pre-folded via `towupper` when `icase`), `period`, `bracket (neg : Bool) (items : List BracketItem)`, `word (neg : Bool)`, `space (neg : Bool)`, `anchor (k : AnchorKind)`, `bkref (idx : Fin 9)`.
   - `inductive Regex`: `eps`, `atom (a : Atom)`, `seq (a b : Regex)`, `alt (a b : Regex)`, `opt (e : Regex)`, `star (e : Regex)`, `grp (id : Nat) (e : Regex)`.
   - `compile` enforces `RE_DUP_MAX = 32767`, `LC_COLLATE=C` ASCII-only range/collating/equivalence rules, `REG_ICASE` pre-uppercasing of range endpoints before `lo ≤ hi` validation, `lower`/`upper` -> `alpha` rewrite under `icase`, and branch-scoped `completed` bitmask for `\1`–`\9`.
3. **Two-phase execution**:
   - **No-backreference fast path (Thompson NFA / lockstep simulation)**:
     - Phase 1 (leftmost-longest `(s, e)`): for each `s = 0..n`, run a standard Thompson NFA state-set simulation (a `BitVec` / `List Bool` over NFA nodes) from `s` to find the maximum accepting byte offset `e`. Linear in `|text| * |NFA|` — immune to catastrophic backtracking and fast under Lean kernel reduction.
     - For `m/r` (`REG_NOSUB`), Phase 1 alone decides the result (stop on first accepting state).
     - Phase 2 (subexpressions for fixed `(s, e)`): run the backward-sifted NFA (`canReach[pos]` computed from `e` down to `s`, exactly like glibc's `sift_states_backward`), then run deterministic DFS guided by `canReach` in glibc's priority order (`alt` left-before-right, `opt`/`star` enter-before-exit, no trailing empty loop after progress, inner captures preserved). Pruning by `canReach` eliminates dead branches so Phase 2 is also fast and total.
   - **Backreference path (when `ast.hasBkref`)**:
     - Run fuel-bounded deterministic DFS (`dfs` above) recording `(best_e, best_regs)` with strict `e > best_e`.
4. **Handling the 4 glibc 2.44 implementation bugs**:
   - Either gate patterns that trigger glibc's known bugs — specifically (a) quantified empty group nested inside `*`, (b) `{m, n}` (`n > 1`) wrapping a backreferenced group (Bug 25322), (c) `^` inside `+`/`{m,n}` without `REG_NOSUB`, and (d) anchor-only optional group captures — to `.error .regex` (matching the repo's `outside` discipline for upstream bugs/locale edges, just like `globLocale` in `Tmuxspec/Format/Expand.lean:48`), OR document them in `compat/quirks.json` if the model implements the clean two-phase semantics. Gating (a)–(c) to `.outside .regex` guarantees 100% agreement on every covered pattern in `formattest.py`.
5. **Size bounds for `decide` and memory cap (`box/run` 12 GB build limit)**:
   - Keep `compile` and `regsub` cleanly separated from proofs so kernel `decide` tests stay small:
     - Unrolling `{m, n}` eagerly up to `32767` explodes AST size! Represent bounded repetition as `rep (e : Regex) (min : Nat) (max : Option Nat)` in the AST and handle the counter dynamically during matching (or cap eager unrolling to e.g. `max ≤ 64`, falling back to counted states), while still checking `≤ 32767` at compile time.
     - Keep `towupper` / `iswctype` tables in a separate `Tmuxspec/Format/UnicodeTables.lean` with ASCII fast paths (`cp < 0x80` resolved arithmetically without touching the table), so ASCII proofs and `decide` tests never reduce the full Unicode table.
     - Cap DFS fuel / NFA state count for kernel `decide` examples to small inputs (`len(text) ≤ 32`, `|NFA| ≤ 64`).
6. **Substitution (`regsub`)**:
   - Transcribe `regsub.c:26-126` verbatim (including `start`/`last`/`empty`, `pattern[0] == '^'`, `eflags = 0`, `m[k].rm_so != m[k].rm_eo` digit fallback, and copying from `start` on `NoMatch`), with explicit loop invariant `empty = false → last = start` and well-founded termination measure `2 * (text.length + 1 - start) + (if empty then 1 else 0)` (which strictly decreases by `≥ 1` on every non-breaking iteration: `rm_eo > 0` drops `2*(N+1-start)` by at least 2; `rm_eo = 0` in the `if` branch requires `empty = true` by the invariant and flips `empty` to `false`, dropping by 1; the `else` branch increments `start` by 1 and flips `empty` from `false` to `true`, dropping by 1).

### 3. Theorems worth proving (`Tmuxspec/Format/RegexThm.lean`)

1. **Leftmost-longest soundness & optimality (Phase 1)**:
   - `match_sound`: if `exec ast text = some regs`, then `(regs[0].so, regs[0].eo)` is a valid derivation of `ast` on `text` with `0 ≤ so ≤ eo ≤ text.length`.
   - `match_leftmost`: no valid match of `ast` on `text` starts strictly before `regs[0].so`.
   - `match_longest`: no valid match of `ast` on `text` starting at `regs[0].so` ends strictly after `regs[0].eo`.
   - `match_complete`: if any valid derivation exists (on the backreference-free fragment), `exec ast text ≠ none`.
2. **Capture well-formedness**:
   - `captures_in_bounds`: for every `k ≤ nsub`, either `regs[k] = (-1, -1)` or `regs[0].so ≤ regs[k].so ≤ regs[k].eo ≤ regs[0].eo`.
   - `matchBool_iff_exec_isSome`: on the bug-free fragment, `matchBool` (`m/r`) agrees with `(exec ast text).isSome`.
3. **Substitution properties (`regsub`)**:
   - `regsub_terminates`: proven structurally by the measure `2 * (text.length + 1 - start) + (if empty then 1 else 0)` with invariant `empty = false → last = start`, without fuel.
   - `regsub_empty_text`: `regsub icase pat rep [] = []`.
   - `regsub_empty_pat`: `regsub icase [] rep text = text`.
   - `regsub_compile_error`: if `compile icase pat = .error _`, then `regsub icase pat rep text = text`.
   - `regsub_no_match`: if `exec ast text = none`, then `regsub icase pat rep text = text`.
   - `regsub_caret_single`: if `pat.head? = some 94` (`'^'`) and `exec ast text = some m`, then `regsub` performs at most one expansion and preserves the suffix `text.drop m[0].eo`.
   - `regsub_expand_no_backslash`: if `!rep.contains 92` (`'\\'`), then `regsubExpand rep slice m = rep` (including `&`).
4. **Format-engine bridge**:
   - `expand_match_regex`: exact characterization of `#{m/r:pat,text}` and `#{m/ri:pat,text}` matching `Tmuxspec/Format/Operators.lean`'s `expand_comparison` style.
   - `expand_sub_invalid_preserves`: invalid regex in `s` preserves `base` without returning `.error`.
   - `expand_match_missing_comma_fails`: missing `,` in `m/r` returns `none` (hard stop).
