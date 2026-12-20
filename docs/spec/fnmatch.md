# Specification of `fnmatch(pattern, name, 0)` for `tmuxspec`

Target resolution in tmux 3.8 (`cmd-find.c:312` in `cmd_find_get_session`, `cmd-find.c:501` in `cmd_find_get_window_with_session`) falls back to `fnmatch(pattern, name, 0) == 0` when exact and prefix matches find nothing. This memo specifies the exact total byte-level behavior of `fnmatch(pattern, name, 0)` under tmux 3.8's runtime locale on the reference Ubuntu 24.04 / glibc 2.39 (`libc6 2.39-0ubuntu8.8`) environment, verified against glibc 2.39 sources (`posix/fnmatch.c`, `posix/fnmatch_loop.c`, `locale/C-collate.c`, `locale/C-collate-seq.c`, `locale/coll-lookup.c`), live `tmux 3.8`, and `compat/fnmatch_observe.py`.

---

## 1. Runtime Locale in tmux 3.8

### Startup `setlocale` calls

`tmux.c:403-413` contains the only `setlocale` calls in the entire tmux 3.8 codebase (no `uselocale` or `newlocale` calls exist anywhere):

```c
if (setlocale(LC_CTYPE, "en_US.UTF-8") == NULL &&
    setlocale(LC_CTYPE, "C.UTF-8") == NULL) {
    if (setlocale(LC_CTYPE, "") == NULL)
        errx(1, "invalid LC_ALL, LC_CTYPE or LANG");
    s = nl_langinfo(CODESET);
    if (strcasecmp(s, "UTF-8") != 0 && strcasecmp(s, "UTF8") != 0)
        errx(1, "need UTF-8 locale (LC_CTYPE) but have %s", s);
}

setlocale(LC_TIME, "");
tzset();
```

### Active categories on the reference box

The box (`Ubuntu 24.04`, glibc `2.39-0ubuntu8.8`) has locales `C`, `C.utf8`, `en_US.utf8`, and `POSIX`, with default environment `LC_ALL=en_US.UTF-8`, `LANG=en_US.UTF-8`. Because tmux passes explicit locale names to `setlocale(LC_CTYPE, ...)` and never calls `setlocale(LC_ALL, ...)` or `setlocale(LC_COLLATE, ...)`:

| Category | Active value in tmux 3.8 | Effect on `fnmatch(..., 0)` |
|---|---|---|
| `LC_CTYPE` | `"en_US.UTF-8"` (first call succeeds; overrides even `LC_ALL=C` in env; `MB_CUR_MAX = 6`) | Enables wide-character pass (`MB_CUR_MAX != 1`) and Unicode `wctype`/`iswctype` classes (13 reachable classes, bit-for-bit identical to `C.UTF-8` across all `0..0x10FFFF`). |
| `LC_COLLATE` | **`"C"`** (C startup default, even when `LC_ALL=en_US.UTF-8`!) | `_NL_COLLATE_NRULES = 0`, `collseqmb[b] = b` for `0..0xFF`, `collseqwc[wc] = wc` for `0..0xFF` and `0xFFFFFFFF` for `wc >= 0x100`. |
| `LC_TIME` | Process env (`"en_US.UTF-8"` by default; `"C"` if `LC_ALL=C`) | Unused by `fnmatch`. |
| `LC_NUMERIC`, `LC_MONETARY`, `LC_MESSAGES`, GNU categories | `"C"` (never set) | Unused by `fnmatch`. |

### Environment flag affecting `fnmatch`

On the first `[` encountered in a process, glibc caches `posixly_correct = getenv("POSIXLY_CORRECT") != NULL ? 1 : -1` (`posix/fnmatch_loop.c:239-240`). When `POSIXLY_CORRECT` is unset (the default), both `[!...]` and `[^...]` negate bracket expressions; when set (even to `""`), only `[!...]` negates and `^` is literal.

### External confirmation against live `tmux 3.8`

All three observable categories and `POSIXLY_CORRECT` were confirmed black-box on a private `tmux -L <name> -f /dev/null` server on the box:

- **`LC_COLLATE = "C"`** (with `LC_ALL=en_US.UTF-8` in the server environment, sessions `a`, `á`, `β`, `é`, `B`):
  - `has-session -t '[[=a=]]'` succeeds (matches only `a`, not `á`; under `LC_COLLATE=en_US.UTF-8`, `[=a=]` matches both `a` and `á`, which would fail as ambiguous).
  - `has-session -t '[α-ω]'` fails (`can't find session: [α-ω]`; under `LC_COLLATE=en_US.UTF-8`, `[α-ω]` matches `β`).
  - `has-session -t '[a-z]'` succeeds (matches only `a`, excluding `á`, `é`, `B`; under `LC_COLLATE=en_US.UTF-8`, `[a-z]` matches `a`, `á`, `é`).
  - `display-message -p '#{m:[α-ω],β}'` -> `0`, `#{m:[[=a=]],á}` -> `0`, `#{m:[a-z],é}` -> `0`.
- **`LC_CTYPE = "en_US.UTF-8"`** (even with `LC_ALL=C LANG=C` in the server environment):
  - `display-message -p '#{m:[[:alpha:]],é}'` -> `1`.
  - `display-message -p '#{m:[[:combining:]],U+0301}'` -> `1` (`combining` does not exist in the `C` locale).
  - `has-session -t '?'` and `has-session -t '??'` both match session `é` (confirming wide pass AND wide-to-byte fallthrough in live tmux!).
- **`LC_TIME = ""`**:
  - `display-message -p '%c'` returns `'Sat 28 Nov 2026 07:54:28 PM UTC'` with `LC_ALL=en_US.UTF-8` and `'Sat Nov 28 19:54:28 2026'` with `LC_ALL=C`.
- **`POSIXLY_CORRECT`**:
  - With `POSIXLY_CORRECT=1` on session `x`: `has-session -t '[^a]'` returns exit code 1, while `has-session -t '[!a]'` returns 0. Without `POSIXLY_CORRECT`, both return 0.

---

## 2. Observer Script (`compat/fnmatch_observe.py`)

`compat/fnmatch_observe.py` uses only the Python standard library (`ctypes`, `locale`, `sys`), has no comments or docstrings, loads the process libc via `ctypes.CDLL(None)`, executes the exact `setlocale` sequence of `tmux.c:403-412` through `ctypes` (leaving `LC_COLLATE` and the other categories at `"C"`, as verified on a fresh `python3` process), and for each stdin line `<pattern hex> <name hex>` (`-` for empty, rejecting embedded `0x00`), calls `libc.fnmatch(pattern, name, 0)` and writes `<int>\n`.

Verified on the box to carry every non-NUL byte `0x01..0xFF` identically.

---

## 3. Exact Decision Procedure (`flags = 0`, `LC_CTYPE = en_US.UTF-8`, `LC_COLLATE = C`)

### 3.1 Return values

`fnmatch(pattern, name, 0)` returns:
- `0` on match,
- `1` (`FNM_NOMATCH`) on non-match or pattern syntax error,
- `-2` only on `ENOMEM` when allocating wide-char conversion buffers in `fnmatch_convert_to_wide` (`posix/fnmatch.c:245`, unreachable for normal inputs).

`-1` (`FNM_NOSYS`) never occurs (`EXT` is never called with `flags = 0`).

### 3.2 Top-level two-pass dispatch (wide-to-byte fallthrough)

In `posix/fnmatch.c:253-285`, because `MB_CUR_MAX == 6 != 1`:

1. Try converting `pattern` to `wchar_t[]` via `mbsrtowcs` (glibc RFC 2279 UTF-8 decoder, Section 4.1).
2. If that succeeds, try converting `name` to `wchar_t[]` via `mbsrtowcs`.
3. If both succeed, run `internal_fnwmatch(wpattern, wname, 0)`.
4. If the wide pass returned `0` (match), return `0`.
5. **Otherwise** — whether `pattern` failed to decode, `name` failed to decode, **or `internal_fnwmatch` returned `FNM_NOMATCH` (`1`)** (`posix/fnmatch.c:279: if (r == -2 || r == 0) return r;`) — **unconditionally run `internal_fnmatch(pattern, name, 0)` on the raw bytes** and return its result (`0` or `1`).

Thus, ignoring OOM:
```text
fnmatch(p, s, 0) == 0
  <=>  (valid_glibc_utf8(p) && valid_glibc_utf8(s) && match_core(wide=true,  decode(p), decode(s)))
    || match_core(wide=false, bytes(p), bytes(s))
```

### 3.3 Core matcher `match_core(wide, P, S)`

Both passes run the identical algorithm `posix/fnmatch_loop.c:39-962` over an alphabet of non-zero integers (`0x01..0x7FFFFFFF` for `wide=true`, `0x01..0xFF` for `wide=false`, with sentinel `0` at end-of-string). With `flags = 0`:
- `FNM_PATHNAME`/`FNM_FILE_NAME`, `FNM_NOESCAPE`, `FNM_PERIOD`, `FNM_LEADING_DIR`, `FNM_CASEFOLD`, and `FNM_EXTMATCH` are all **off**.
- **`/` and leading `.` are completely ordinary characters**: `*`, `?`, and `[!...]` all match `/` and leading `.`.
- Case folding is identity. Extended globs `*(...)`, `?(...)`, `+(...)`, `@(...)`, `!(...)` are **not** active.

Let `p` index into `P` and `n` index into `S`. Repeat until `P[p] == 0`:

1. **Empty pattern / end of pattern** (`P[p] == 0`):
   - Matches iff `S[n] == 0` (so `""` matches `""` only).
2. **`?` (`0x3F`)**:
   - Fails if `S[n] == 0`; otherwise consumes 1 element of `S` (`n += 1`).
3. **`\` (`0x5C`) outside brackets**:
   - Consumes the next pattern element `c = P[p++]`.
   - **Trailing `\`** (`c == 0`): immediately returns `FNM_NOMATCH` (even against `""` or `"\\"`).
   - Otherwise matches iff `S[n] != 0 && S[n] == c`, advancing `n += 1`.
4. **`*` (`0x2A`)**:
   - Collapses all immediately following `*` and `?` elements: each `*` is skipped; each `?` consumes 1 element of `S` (failing immediately if `S[n] == 0`).
   - If the collapsed run reaches `P[p] == 0`, returns **match** (`0`) regardless of remaining `S` (including empty `S`, `/`, and leading `.`).
   - Otherwise let `p'` be the position of the first non-`*/?` element `c` (note `c != 0`). Try each position `k` from `n` to `len(S) - 1`:
     - If `c != '['`, first filter by `S[k] == (P[p'+1] if c == '\\' else c)` (if `c == '\\'` and `P[p'+1] == 0`, no element of `S` equals `0`, so fails).
     - Match from `(p', k)` up to the next `*` (or end of `P`). Since with `flags = 0` and `LC_COLLATE = C` every `*`-free segment consumes a fixed number of elements (no multi-char collating elements, no `EXT`), taking the earliest `k` that matches up to the next `*` (glibc's `ends` optimization, `posix/fnmatch_loop.c:97-103, 180-224`) is semantically identical to nondeterministic `*` matching and avoids exponential backtracking.
   - If no `k < len(S)` succeeds, returns `FNM_NOMATCH`.
5. **Ordinary element `c`** (anything other than `?`, `\`, `*`, `[`):
   - Matches iff `S[n] != 0 && S[n] == c`, advancing `n += 1`.
6. **Bracket expression `[` (`0x5B`)**:
   - If `S[n] == 0`, immediately returns `FNM_NOMATCH` (before scanning the bracket, so even unclosed `[a` fails against `""`).
   - Save `p_init = p` (index immediately after `[`), `fn = S[n]`.
   - **Negation**: `neg = (P[p] == '!' || (!posixly_correct && P[p] == '^'))`; if `neg`, advance `p += 1`.
   - Read first element `c = P[p++]` **before** checking `c == ']'`. Thus a `]` immediately after `[`, `[!`, or `[^` is treated as an ordinary literal member (and may start a range, e.g. `[]-a]`), **not** as the closing bracket. Consequently `[]`, `[!]`, and `[^]` have no closing `]` and backtrack as unterminated `[` (matching literal `"[]"`, `"[!]"`, `"[^]"`!).
   - Enter the **bracket body loop** (each iteration inspects current `c`):
     - **6a. Unterminated `[` (`c == 0`)**:
       - Backtrack: restore `p = p_init`, treat `[` as an ordinary literal character (`fn == '['`), advance `n += 1` if equal, and resume the outer loop from `p_init` (so `[a*` matches `"[aXYZ"`, `[!a` matches `"[!a"`).
     - **6b. Escape (`c == '\\'`)**:
       - If `P[p] == 0`, immediately return `FNM_NOMATCH` (NO backtrack!).
       - Otherwise `c = P[p++]`, and jump to **6f (`normal_bracket`)** (so escaped chars work as literals and as range starts, e.g. `[\a-c]`, `[\]]`, `[\-]`, `[\!a]`; note `[\!a]` does not negate because negation was checked before the loop).
     - **6c. Character class (`c == '[' && P[p] == ':'`)**:
       - Save `startp = p` (at `:`). Scan `c = P[++p]` into class name buffer:
         - If buffer length reaches `CHAR_CLASS_MAX_LENGTH = 2048`, immediately return `FNM_NOMATCH` (NO backtrack).
         - If `c == ':' && P[p+1] == ']'`, advance `p += 2` and stop scanning.
         - **Range quirk (`posix/fnmatch_loop.c:291`)**: if `c < 'a' || c >= 'z'` (note **`>= 'z'`**, excluding `'z'`!), abort class scan, restore `p = startp`, set `c = '['`, and jump to **6f (`normal_bracket`)**! Thus `[:z:]`, `[:A:]`, `[:combining_level3:]`, and `[:` at EOF all fall back to literal `'['` followed by `':'`, etc.
       - Look up the scanned lowercase (`'a'..'y'`) name in `wctype` (Section 3.4):
         - If not one of the 13 valid classes (including empty `""` from `[[::]]`), immediately return `FNM_NOMATCH` (NO backtrack!).
         - If `fn` belongs to the class, jump to **6h (`matched`)**.
       - Advance `c = P[p++]` and skip range checking (a class cannot start a range: `[[:alpha:]-z]` treats `-` as literal).
     - **6d. Equivalence class (`c == '[' && P[p] == '='`)**:
       - Save `startp = p` (at `=`). Read `ch = P[++p]`.
       - If `ch == 0`, or `P[p+1] != '='`, or `P[p+2] != ']'`: restore `p = startp`, set `c = '['`, and jump to **6f (`normal_bracket`)**.
       - Otherwise advance `p += 3` (past `ch=]`). Note `\` is NOT special inside `[=x=]`, and `ch` may be `=`, `]`, `\`, or any wide char.
       - Because `LC_COLLATE = C` (`nrules = 0`): matches iff `fn == ch` (no accent folding: `[[=a=]]` does NOT match `á`). If matched, jump to **6h (`matched`)**.
       - Advance `c = P[p++]` and skip range checking (`[[=a=]-c]` treats `-` as literal).
     - **6e. Collating symbol (`c == '[' && P[p] == '.'`)**:
       - Save `startp = p` (at `.`). Scan `c = P[++p]` counting `c1` characters until `c == '.' && P[p+1] == ']'` (advancing `p += 2`), or if `c == 0` immediately return `FNM_NOMATCH` (NO backtrack!). `\` is NOT special inside `[.x.]`.
       - Because `LC_COLLATE = C` (`nrules = 0`): if `c1 != 1` (e.g. `[..]` or `[.ab.]`), immediately return `FNM_NOMATCH` (NO backtrack!).
       - Let `sym = P[startp + 1]`.
       - **Bug in `is_range` (`posix/fnmatch_loop.c:458`)**: `is_range = (P[p] == '-' && P[p+1] != 0)` — omits `&& P[p+1] != ']'`! Therefore in `[[.a.]-]`, `is_range` is true, so `sym` (`'a'`) is NOT tested as a literal, and then step 6g sees `P[p] == ']'` and does not run the range check — **`[[.a.]-]` fails to match `'a'`** (matching only `'-'`)!
       - If `!is_range && fn == sym`, jump to **6h (`matched`)**.
       - Set `cold = sym`, advance `c = P[p++]`, and proceed to **6g (range check)**.
     - **6f. `normal_bracket` (ordinary char, escaped char, or fallback `[`)**:
       - `is_range = (P[p] == '-' && P[p+1] != 0 && P[p+1] != ']')`.
       - If `!is_range && c == fn`, jump to **6h (`matched`)**.
       - Set `cold = c`, advance `c = P[p++]`, and proceed to **6g (range check)**.
     - **6g. Range check (entered only from 6e or 6f)**:
       - Runs iff `c == '-' && P[p] != ']'`. (Note: if `P[p] == 0` — i.e., `[a-` at EOF — `0 != ']'` IS true, so it enters the range check! If `P[p] == ']'` — i.e., `[a-]` — it skips the range check and leaves `c = '-'` for the next loop iteration, where `'-'` matches literally.)
       - Consume `cend = P[p++]`.
       - **Wide-mode `fcollseq` early-jump quirk (`posix/fnmatch_loop.c:630-635`)**:
         - If `wide == true` and `fn >= 0x100`, `__collseq_table_lookup(collseqwc, fn)` returns `0xFFFFFFFF` and **immediately jumps to `range_not_matched`** (skipping `cend` parsing of `[.x.]`, `\`, and `cend == 0`!), then executes `c = P[p++]` at the bottom of the range block!
         - Consequence 1: for `fn >= 0x100` (e.g. `β`), `[!a-\]]` consumes `\` as `cend`, skips escaping `]`, reads `]` as `c`, closes the bracket early, and leaves a trailing literal `]` (so `[!a-\]]` matches `"β]"` and NOT `"β"`, and `[!a-\]` matches `"β"`!). Similarly `[!a-[.c.]]` and even invalid `[!a-[.ab.]]` skip `[. ... .]` and match `"β]"`.
         - Consequence 2 (glibc 2.39 UB): if pattern ends with `[<char>-` immediately before NUL AND `fn >= 0x100`, `cend = P[p++]` consumes the NUL terminator, jumps over `if (cend == 0) return FNM_NOMATCH`, and `c = P[p++]` reads one `wchar_t` past the NUL terminator in `scratch_buffer`. (In a total Lean model, out-of-bounds reads yield sentinel `0`, causing backtrack to literal `[`, which fails since `fn >= 0x100 != '['`.)
       - Otherwise parse `cend`:
         - If `cend == '[' && P[p] == '.'`: scan `[.x.]` as in 6e (unterminated or `c1 != 1` -> immediate `FNM_NOMATCH`), set `cend = P[startp + 1]`. (Note: `[:...:]` and `[=...=]` are NOT recognized as range ends; `[` itself is used as `cend`.)
         - Else: if `cend == '\\'`, set `cend = P[p++]`; if `cend == 0`, immediately return `FNM_NOMATCH` (NO backtrack! This makes `[a-` and `[a-\` return `FNM_NOMATCH` rather than backtracking to literal `[`).
       - Compare using `LC_COLLATE = C` collation sequence (`locale/C-collate-seq.c`):
         - **Byte mode (`wide == false`)**: `collseqmb[b] = b` for all `0..0xFF`. Matches iff `cold <= fn && fn <= cend` (unsigned byte order).
         - **Wide mode (`wide == true`)**: `collseqwc(x) = x` if `x <= 0xFF`, else `~0` (`0xFFFFFFFF`). Since `fn <= 0xFF` here (`fn >= 0x100` already jumped out):
           - If `cold >= 0x100` (`lcollseq == ~0`): never matches (if `cend <= 0xFF`, `~0 <= cend` is false; if `cend >= 0x100`, `lcollseq == fcollseq` is `~0 == fn` which is false).
           - If `cold <= 0xFF` and `cend >= 0x100` (`hcollseq == ~0`): matches iff **`fn == cold`** (`posix/fnmatch_loop.c:802-810`)! (Example: `[é-α]` matches `é` in wide mode, does not match `ê`; `[a-α]` fails `b` in wide mode, then succeeds `b` via the byte fallback `[a-\xce\xb1]`!)
           - If `cold <= 0xFF` and `cend <= 0xFF`: matches iff **`cold <= fn && fn <= cend`**.
       - If range matched, jump to **6h (`matched`)**.
       - Advance `c = P[p++]` (so in `[a-c-e]`, the second `-` is NOT a range operator; it becomes a literal `-` on the next iteration!).
     - **Loop termination**: if `c == ']'`, break out of bracket loop without matching; then if `!neg`, return `FNM_NOMATCH`, else advance `n += 1` and continue outer loop.
   - **6h. `matched:` skip loop (`posix/fnmatch_loop.c:852-920`)**:
     - Once any atom inside `[...]` matches `fn`, glibc skips the remainder of the bracket until `]`, with **asymmetric validation**:
       - Loop `c = P[p++]` until `c == ']'`:
       - If `c == 0`: **unterminated `[`** — backtrack to `p = p_init`, discard both the match AND `neg`, match literal `'['` against `fn` (`[![` matches `"[!["`!).
       - If `c == '\\'`: if `P[p] == 0`, return `FNM_NOMATCH`; else skip `p += 1`.
       - If `c == '[' && P[p] == ':'`: save `startp = p`, `c1 = 0`; loop `c = P[++p]`, increment `++c1`:
         - If `c1 == 2048` (`CHAR_CLASS_MAX_LENGTH`), return `FNM_NOMATCH` (note `++c1` runs BEFORE the `:]` check, so 2046 `'a'`s pass and 2047 `'a'`s fail!).
         - If `P[p] == ':' && P[p+1] == ']'`, break (and `p += 2` after loop) — **does NOT validate the class name** (`[a[:foo:]]` and `[a[::]]` both match `"a"`!).
         - If `c < 'a' || c >= 'z'`, reset `p = startp - 2; break;` (then `p += 2`, leaving `p = startp` at `:` so the inner `]` closes the outer bracket early: `[a[:z:]]` and `[a[:A:]]` match `"a]"`!).
       - If `c == '[' && P[p] == '='`: read `c = P[++p]` (if `0`, return `FNM_NOMATCH`), read `c = P[++p]` (if `c != '=' || P[p+1] != ']'`, return `FNM_NOMATCH`), `p += 2`. **Unlike before matching, malformed `[=` here returns `FNM_NOMATCH` instead of falling back** (`[a[==]]` and `[a[=xy=]]` fail!).
       - If `c == '[' && P[p] == '.'`: loop `c = P[++p]`; if `c == 0`, return `FNM_NOMATCH`; stop at `c == '.' && P[p+1] == ']'` and `p += 2` — **does NOT check `c1 == 1`** (`[a[.ab.]]` and `[a[..]]` both match `"a"`!).
     - After finding closing `]`: if `neg`, return `FNM_NOMATCH`; else advance `n += 1` and continue outer loop.

### 3.4 Character classes in `LC_CTYPE = en_US.UTF-8` (and `C.UTF-8`)

Enumerating `_NL_CTYPE_CLASS_NAMES` in glibc 2.39's `en_US.UTF-8` and `C.UTF-8` yields 14 defined classes: the 12 POSIX classes plus `combining` and `combining_level3`. Because `fnmatch_loop.c:291` restricts class-name characters to `'a'..'y'`, `combining_level3` is unreachable (contains `_` and `3`), leaving **13 reachable classes**. Exhaustive verification over all `1,114,112` code points (`0..0x10FFFF`) confirms **0 differences** between `en_US.UTF-8` and `C.UTF-8` for all 13 classes, and `0` matches above `0x10FFFF` or on surrogates `0xD800..0xDFFF`.

| Class | ASCII (`0x00..0x7F`) | Non-ASCII (`>= 0x80`) in wide mode | Non-ASCII in byte mode (`_ISCTYPE`) | Exact relation / notes |
|---|---|---|---|---|
| `digit` | `'0'..'9'` (10) | **0** | 0 | Pure ASCII |
| `xdigit` | `'0'..'9'`, `'A'..'F'`, `'a'..'f'` (22) | **0** | 0 | Pure ASCII |
| `blank` | `0x09`, `0x20` (2) | **13**: `U+1680, U+2000..2006, U+2008..200A, U+205F, U+3000` | 0 | Excludes `U+00A0`, `U+2007`, `U+202F` |
| `space` | `0x09..0x0D`, `0x20` (6) | **15**: `blank` + `U+2028, U+2029` | 0 | `blank ∪ {0x0A..0x0D, U+2028, U+2029}` |
| `cntrl` | `0x00..0x1F`, `0x7F` (33) | **34**: `U+0080..0x009F, U+2028, U+2029` | 0 | Overlaps `space` on `0x09..0x0D, U+2028, U+2029` |
| `alpha` | `'A'..'Z'`, `'a'..'z'` (52) | **139,005** (770 runs, max `U+323AF`) | 0 | Primitive Unicode table |
| `lower` | `'a'..'z'` (26) | **2,522** (670 runs, max `U+1E943`) | 0 | Primitive Unicode table; `⊆ alpha` |
| `upper` | `'A'..'Z'` (26) | **1,956** (653 runs, max `U+1F189`) | 0 | Primitive Unicode table; `⊆ alpha`; `upper ∩ lower = {U+01C5, U+01C8, U+01CB, U+01F2}` |
| `punct` | `0x21..0x2F, 0x3A..0x40, 0x5B..0x60, 0x7B..0x7E` (32) | **148,166** (458 runs, max `U+10FFFD`) | 0 | Primitive Unicode table; includes `U+00A0` (NBSP), `U+200B`, symbols, emoji |
| `combining` | none (0) | **2,450** (310 runs, max `U+E01EF`) | 0 | Primitive Unicode table; valid class name in BOTH wide and byte modes (empty in byte mode, so `[![:combining:]]` matches any byte!) |
| `alnum` | `alpha ∪ digit` (62) | **139,005** | 0 | Exact identity: `alnum = alpha ∪ digit` |
| `graph` | `0x21..0x7E` (94) | **287,171** | 0 | Exact identity: `graph = alnum ∪ punct` |
| `print` | `0x20..0x7E` (95) | **287,184** | 0 | Exact identity: `print = graph ∪ (blank \ {0x09})` |

In **byte mode** (`internal_fnmatch`), `_ISCTYPE(b, wt)` / `iswctype(btowc(b), wt)` returns `false` for **every** byte `0x80..0xFF` across all 13 classes (`btowc(b) == WEOF` in UTF-8), and matches the exact ASCII column above for `0x00..0x7F`.

---

## 4. Multibyte Text, Invalid UTF-8, and the Unicode Table Cut

### 4.1 Glibc 2.39 UTF-8 decoding (`mbsrtowcs` in `en_US.UTF-8`)

Glibc 2.39's UTF-8 converter accepts **RFC 2279** 1-to-6-byte minimal sequences (`0x01..0x7FFFFFFF`, excluding UTF-16 surrogates), **not** RFC 3629 (`<= 0x10FFFF`):

| Length | Lead byte | Continuation bytes | Accepted scalar range | Rejected |
|---:|---|---|---|---|
| 1 | `0x01..0x7F` | 0 | `0x00000001..0x0000007F` | `0x00` terminates C string |
| 2 | `0xC2..0xDF` | 1 (`0x80..0xBF`) | `0x00000080..0x000007FF` | `0xC0..0xC1` (overlong) |
| 3 | `0xE0..0xEF` | 2 (`0x80..0xBF`) | `0x00000800..0x0000D7FF`, `0x0000E000..0x0000FFFF` | `< 0x800` (overlong), `0xD800..0xDFFF` (surrogates) |
| 4 | `0xF0..0xF7` | 3 (`0x80..0xBF`) | `0x00010000..0x001FFFFF` (includes `> U+10FFFF`!) | `< 0x10000` (overlong) |
| 5 | `0xF8..0xFB` | 4 (`0x80..0xBF`) | `0x00200000..0x03FFFFFF` | `< 0x200000` (overlong) |
| 6 | `0xFC..0xFD` | 5 (`0x80..0xBF`) | `0x04000000..0x7FFFFFFF` | `< 0x4000000` (overlong) |

Any lone continuation (`0x80..0xBF`), `0xFE`, `0xFF`, overlong encoding, surrogate, or truncated sequence causes `mbsrtowcs` to return `(size_t)-1`.

### 4.2 Behavior on valid and invalid multibyte inputs

- **Either `pattern` or `name` has an invalid UTF-8 byte anywhere**: `fnmatch_convert_to_wide` converts the entire string upfront; a single invalid byte even at the end (e.g. `pattern = "[[:alpha:]]*"`, `name = "é\xff"`) aborts the wide pass for the **entire** call and executes only `internal_fnmatch` on raw bytes (`é\xff` fails `[[:alpha:]]*` because `0xC3` is not ASCII alpha!).
- **Both `pattern` and `name` are valid glibc UTF-8**: `internal_fnwmatch` runs first on decoded code points; **if it returns `FNM_NOMATCH`, glibc still falls through to `internal_fnmatch` on the raw UTF-8 bytes**. Consequently:
  - `?` matches `"é"` (wide pass: 1 char), AND `??` **also** matches `"é"` (wide pass fails -> byte pass matches 2 bytes `\xc3\xa9`)!
  - `[é]?`, `[!a][!a]`, and `[!β][!β]` all match `"é"` via the byte fallthrough.
  - `[a-α]` matches `"b"` via the byte fallthrough (`[a-\xce\xb1]` has byte range `0x61..0xCE`), even though the wide pass rejects `"b"`.
  - `[α-ω]` fails on `"β"` (wide `collseqwc` lacks `>= 0x100`, byte pass has 1 bracket vs 2 bytes), while `[α-ω]?` matches `"β"` via byte fallthrough.
  - `[[:alpha:]]` matches `"é"` in wide pass, while `[[:alpha:]][[:alpha:]]` fails both passes (byte `_ISCTYPE` rejects `0xC3`).

### 4.3 Proposed exact cut for the Unicode class table

Because 8 of the 13 classes are either pure ASCII (`digit`, `xdigit`), tiny enumerated sets (`blank`: 13, `space`: 15, `cntrl`: 34), or exact Boolean combinations (`alnum`, `graph`, `print`), a byte-level Lean model stays 100% exact by isolating **only the 5 primitive non-ASCII predicates** (`alpha`, `lower`, `upper`, `punct`, `combining` on `0x80 <= cp <= 0x10FFFF`) behind a single function parameter:

```lean
inductive PrimClass | alpha | lower | upper | punct | combining
abbrev NonAsciiOracle := PrimClass → UInt32 → Bool
```

- All ASCII (`< 0x80`), all `> 0x10FFFF` (`false`), and all 8 small/derived classes are defined directly in Lean with zero external table.
- Theorems about `fnmatch` quantify over `oracle : NonAsciiOracle` (or assume the POSIX subset axioms `lower/upper ⊆ alpha`, `punct ∩ alpha = ∅`), staying independent of Unicode version tables.
- The executable binary / difftest harness instantiates `oracle` with a sorted array of closed intervals extracted from glibc 2.39's `en_US.UTF-8` (`770 + 670 + 653 + 458 + 310 = 2,861` runs total, binary-searched in $O(\log n)$), yielding exact bit-for-bit agreement with glibc 2.39 across all `0..0x7FFFFFFF`.

---

## 5. Verification & Test Vectors

### Differential fuzzing

A complete Python implementation of Section 3 & Section 4 was fuzzed against `compat/fnmatch_observe.py` on the box across **149,903** test pairs:
- 49,499 general random/multibyte/UTF-8/invalid-UTF-8 cases: **0 mismatches**.
- 80,404 bracket-heavy, arbitrary raw-byte (`0x01..0xFF`), and all-255-single-byte cases: **0 mismatches**.
- 20,000 bracket-heavy cases with `POSIXLY_CORRECT=1`: **0 mismatches**.

(Only patterns triggering glibc 2.39's known OOB stack read past NUL — `[<char>-` at EOF paired with `>= U+0100` — were excluded from fuzzing.)

### Curated 283-pair verification table

Every result below was produced directly by `compat/fnmatch_observe.py` on the box (default env, `POSIXLY_CORRECT` unset) and verified 100% against the specification. Entries marked `1st reading trap` highlight rules where a naive POSIX/glibc reading gets the wrong answer.

| # | Category | Pattern | Pattern hex | Name | Name hex | Result | Note |
|---:|---|---|---|---|---|---:|---|
| 1 | empty/literal | `` | `-` | `` | `-` | 0 | empty matches empty |
| 2 | empty/literal | `` | `-` | `a` | `61` | 1 | empty does not match non-empty |
| 3 | empty/literal | `a` | `61` | `` | `-` | 1 | non-empty does not match empty |
| 4 | empty/literal | `abc` | `616263` | `abc` | `616263` | 0 | exact ASCII literal |
| 5 | empty/literal | `abc` | `616263` | `ab` | `6162` | 1 | pattern longer than name |
| 6 | empty/literal | `ab` | `6162` | `abc` | `616263` | 1 | name longer than pattern |
| 7 | empty/literal | `a` | `61` | `A` | `41` | 1 | case-sensitive (flags=0) |
| 8 | empty/literal | `a b` | `612062` | `a b` | `612062` | 0 | space is literal |
| 9 | empty/literal | `a:b.c` | `613a622e63` | `a:b.c` | `613a622e63` | 0 | tmux punctuation literal |
| 10 | empty/literal | `$0` | `2430` | `$0` | `2430` | 0 | dollar literal |
| 11 | empty/literal | `é` | `c3a9` | `é` | `c3a9` | 0 | exact UTF-8 literal |
| 12 | empty/literal | `é` | `c3a9` | `e` | `65` | 1 | different UTF-8 vs ASCII |
| 13 | slash/dot | `*` | `2a` | `.a` | `2e61` | 0 | leading dot matched by `*` |
| 14 | slash/dot | `?` | `3f` | `.` | `2e` | 0 | leading dot matched by `?` |
| 15 | slash/dot | `?a` | `3f61` | `.a` | `2e61` | 0 | leading dot matched by `?` |
| 16 | slash/dot | `[!a]*` | `5b21615d2a` | `.a` | `2e61` | 0 | leading dot matched by negated bracket |
| 17 | slash/dot | `*` | `2a` | `a/b` | `612f62` | 0 | slash matched by `*` |
| 18 | slash/dot | `*` | `2a` | `/` | `2f` | 0 | bare slash matched by `*` |
| 19 | slash/dot | `a?b` | `613f62` | `a/b` | `612f62` | 0 | slash matched by `?` |
| 20 | slash/dot | `a[!x]b` | `615b21785d62` | `a/b` | `612f62` | 0 | slash matched by negated bracket |
| 21 | slash/dot | `a[/]b` | `615b2f5d62` | `a/b` | `612f62` | 0 | slash inside bracket |
| 22 | slash/dot | `a/*` | `612f2a` | `a/.b` | `612f2e62` | 0 | dot after slash matched by `*` |
| 23 | slash/dot | `a/?` | `612f3f` | `a/.` | `612f2e` | 0 | dot after slash matched by `?` |
| 24 | slash/dot | `foo*` | `666f6f2a` | `foo/bar` | `666f6f2f626172` | 0 | slash inside `*` tail |
| 25 | wildcard | `*` | `2a` | `` | `-` | 0 | `*` matches empty |
| 26 | wildcard | `**` | `2a2a` | `` | `-` | 0 | collapsed `**` matches empty |
| 27 | wildcard | `*` | `2a` | `abc` | `616263` | 0 | `*` matches arbitrary |
| 28 | wildcard | `?` | `3f` | `` | `-` | 1 | `?` requires 1 char |
| 29 | wildcard | `?` | `3f` | `a` | `61` | 0 | `?` matches 1 ASCII char |
| 30 | wildcard | `?` | `3f` | `ab` | `6162` | 1 | `?` does not match 2 ASCII chars |
| 31 | wildcard | `*?` | `2a3f` | `` | `-` | 1 | `*?` requires >= 1 char |
| 32 | wildcard | `*?` | `2a3f` | `a` | `61` | 0 | `*?` matches 1 char |
| 33 | wildcard | `?*` | `3f2a` | `a` | `61` | 0 | `?*` matches 1 char |
| 34 | wildcard | `*?*?*` | `2a3f2a3f2a` | `a` | `61` | 1 | collapsed `?` count >= 2 |
| 35 | wildcard | `*?*?*` | `2a3f2a3f2a` | `ab` | `6162` | 0 | collapsed `?` count == 2 |
| 36 | wildcard | `*?*?*` | `2a3f2a3f2a` | `abc` | `616263` | 0 | collapsed `?` count <= 3 |
| 37 | wildcard | `*a` | `2a61` | `ba` | `6261` | 0 | suffix match after `*` |
| 38 | wildcard | `*a` | `2a61` | `baa` | `626161` | 0 | multiple occurrences of `a` |
| 39 | wildcard | `*a` | `2a61` | `bab` | `626162` | 1 | suffix mismatch |
| 40 | wildcard | `a*b*c` | `612a622a63` | `axbxbxc` | `61786278627863` | 0 | multi-star greedy segment split |
| 41 | wildcard | `*ab*ab` | `2a61622a6162` | `abab` | `61626162` | 0 | adjacent segments |
| 42 | wildcard | `*ab*ab` | `2a61622a6162` | `aba` | `616261` | 1 | overlapping segments cannot reuse |
| 43 | wildcard | `a*` | `612a` | `a` | `61` | 0 | trailing `*` matches empty |
| 44 | wildcard | `*([a])` | `2a285b615d29` | `(a)` | `286129` | 0 | no `FNM_EXTMATCH` when flags=0 |
| 45 | escape | `\` | `5c` | `` | `-` | 1 | trailing backslash fails on empty |
| 46 | escape | `\` | `5c` | `\` | `5c` | 1 | trailing backslash fails on `\` |
| 47 | escape | `a\` | `615c` | `a` | `61` | 1 | trailing backslash after literal fails |
| 48 | escape | `a\` | `615c` | `a\` | `615c` | 1 | trailing backslash never matches literal `\` |
| 49 | escape | `*\` | `2a5c` | `a` | `61` | 1 | trailing backslash after `*` fails |
| 50 | escape | `*\` | `2a5c` | `a\` | `615c` | 1 | trailing backslash after `*` fails on `\` |
| 51 | escape | `\\` | `5c5c` | `\` | `5c` | 0 | escaped backslash matches `\` |
| 52 | escape | `\*` | `5c2a` | `*` | `2a` | 0 | escaped `*` matches literal `*` |
| 53 | escape | `\*` | `5c2a` | `a` | `61` | 1 | escaped `*` is not wildcard |
| 54 | escape | `\?` | `5c3f` | `?` | `3f` | 0 | escaped `?` matches literal `?` |
| 55 | escape | `\?` | `5c3f` | `a` | `61` | 1 | escaped `?` is not wildcard |
| 56 | escape | `\[a]` | `5c5b615d` | `[a]` | `5b615d` | 0 | escaped `[` is literal |
| 57 | escape | `\[a]` | `5c5b615d` | `a` | `61` | 1 | escaped `[` does not open bracket |
| 58 | escape | `\a` | `5c61` | `a` | `61` | 0 | escaped ordinary char matches itself |
| 59 | escape | `\é` | `5cc3a9` | `é` | `c3a9` | 0 | escaped multibyte char in wide mode |
| 60 | escape | `\`+`ff` | `5cff` | `ff` | `ff` | 0 | escaped invalid UTF-8 byte in byte fallback |
| 61 | bracket-basic | `[abc]` | `5b6162635d` | `b` | `62` | 0 | simple set hit |
| 62 | bracket-basic | `[abc]` | `5b6162635d` | `d` | `64` | 1 | simple set miss |
| 63 | bracket-basic | `[abc]` | `5b6162635d` | `` | `-` | 1 | bracket fails on empty name |
| 64 | bracket-basic | `[!abc]` | `5b216162635d` | `d` | `64` | 0 | `!` negation hit |
| 65 | bracket-basic | `[!abc]` | `5b216162635d` | `a` | `61` | 1 | `!` negation miss |
| 66 | bracket-basic | `[!abc]` | `5b216162635d` | `` | `-` | 1 | negated bracket still needs 1 char |
| 67 | bracket-basic | `[^abc]` | `5b5e6162635d` | `d` | `64` | 0 | `^` negates without POSIXLY_CORRECT |
| 68 | bracket-basic | `[^abc]` | `5b5e6162635d` | `a` | `61` | 1 | `^` negation miss |
| 69 | bracket-basic | `[^abc]` | `5b5e6162635d` | `^` | `5e` | 0 | `^` is not literal when negating |
| 70 | bracket-basic | `[a^]` | `5b615e5d` | `^` | `5e` | 0 | non-leading `^` is literal |
| 71 | bracket-basic | `[a!]` | `5b61215d` | `!` | `21` | 0 | non-leading `!` is literal |
| 72 | bracket-basic | `[!!]` | `5b21215d` | `!` | `21` | 1 | second `!` is negated char |
| 73 | bracket-basic | `[!!]` | `5b21215d` | `a` | `61` | 0 | `[!!]` matches non-`!` |
| 74 | bracket-basic | `[]a]` | `5b5d615d` | `]` | `5d` | 0 | leading `]` is literal member |
| 75 | bracket-basic | `[]a]` | `5b5d615d` | `a` | `61` | 0 | char after leading `]` |
| 76 | bracket-basic | `[!]a]` | `5b215d615d` | `]` | `5d` | 1 | `]` right after `!` is negated member |
| 77 | bracket-basic | `[!]a]` | `5b215d615d` | `b` | `62` | 0 | `[!]a]` matches other chars |
| 78 | bracket-basic | `[^]a]` | `5b5e5d615d` | `]` | `5d` | 1 | `]` right after `^` is negated member |
| 79 | bracket-basic | `[]-a]` | `5b5d2d615d` | `_` | `5f` | 0 | leading `]` as range start `]`(0x5d)..`a`(0x61) |
| 80 | bracket-basic | `[-a]` | `5b2d615d` | `-` | `2d` | 0 | leading `-` is literal |
| 81 | bracket-basic | `[-a]` | `5b2d615d` | `a` | `61` | 0 | char after leading `-` |
| 82 | bracket-basic | `[a-]` | `5b612d5d` | `a` | `61` | 0 | trailing `-` does not swallow `a` |
| 83 | bracket-basic | `[a-]` | `5b612d5d` | `-` | `2d` | 0 | trailing `-` is literal |
| 84 | bracket-basic | `[!-a]` | `5b212d615d` | `-` | `2d` | 1 | leading `-` after `!` is negated |
| 85 | bracket-basic | `[--0]` | `5b2d2d305d` | `.` | `2e` | 0 | `-` as range start `0x2d..0x30` |
| 86 | bracket-basic | `[+--]` | `5b2b2d2d5d` | `,` | `2c` | 0 | `-` as range end `0x2b..0x2d` |
| 87 | bracket-basic | `[a-c-e]` | `5b612d632d655d` | `b` | `62` | 0 | first range in chained `a-c-e` |
| 88 | bracket-basic | `[a-c-e]` | `5b612d632d655d` | `d` | `64` | 1 | second `-` in `a-c-e` is literal, not range |
| 89 | bracket-basic | `[a-c-e]` | `5b612d632d655d` | `-` | `2d` | 0 | second `-` in `a-c-e` matches literal `-` |
| 90 | bracket-basic | `[a-z]` | `5b612d7a5d` | `B` | `42` | 1 | C collate: `[a-z]` excludes uppercase `B` |
| 91 | bracket-basic | `[A-z]` | `5b412d7a5d` | `_` | `5f` | 0 | C collate: ASCII `A`(0x41)..`z`(0x7a) includes `_` |
| 92 | bracket-basic | `[z-a]` | `5b7a2d615d` | `m` | `6d` | 1 | reversed range matches nothing |
| 93 | bracket-escape | `[\]]` | `5b5c5d5d` | `]` | `5d` | 0 | escaped `]` inside bracket matches `]` |
| 94 | bracket-escape | `[\-]` | `5b5c2d5d` | `-` | `2d` | 0 | escaped `-` inside bracket matches `-` |
| 95 | bracket-escape | `[\\]` | `5b5c5c5d` | `\` | `5c` | 0 | escaped `\` inside bracket matches `\` |
| 96 | bracket-escape | `[\!a]` | `5b5c21615d` | `!` | `21` | 0 | escaped `!` at start does NOT negate |
| 97 | bracket-escape | `[\!a]` | `5b5c21615d` | `b` | `62` | 1 | escaped `!` at start is literal `!` |
| 98 | bracket-escape | `[\^a]` | `5b5c5e615d` | `^` | `5e` | 0 | escaped `^` at start does NOT negate |
| 99 | bracket-escape | `[a\-z]` | `5b615c2d7a5d` | `m` | `6d` | 1 | escaped `-` prevents range |
| 100 | bracket-escape | `[a\-z]` | `5b615c2d7a5d` | `-` | `2d` | 0 | escaped `-` matches literal `-` |
| 101 | bracket-escape | `[\a-c]` | `5b5c612d635d` | `b` | `62` | 0 | escaped range start `\a` starts range `a..c` |
| 102 | bracket-escape | `[A-\\]` | `5b412d5c5c5d` | `\` | `5c` | 0 | escaped `\` as range end `0x41..0x5c` |
| 103 | bracket-escape | `[A-\]]` | `5b412d5c5d5d` | `B` | `42` | 0 | escaped `]` as range end `0x41..0x5d`, closed by 2nd `]` |
| 104 | bracket-escape | `[A-\]]` | `5b412d5c5d5d` | `]` | `5d` | 0 | range `A..]` includes `]` |
| 105 | bracket-escape | `[A-\]` | `5b412d5c5d` | `B` | `42` | 1 | 1st reading trap: `\]` consumed as range end -> unclosed `[`! |
| 106 | bracket-escape | `[A-\]` | `5b412d5c5d` | `[A-]` | `5b412d5d` | 0 | unclosed `[A-\]` backtracks to literal `[` + `A-` + `\]` |
| 107 | bracket-escape | `[a-\-]` | `5b612d5c2d5d` | `a` | `61` | 1 | 1st reading trap: `a-\-` is empty range `0x61..0x2d`! |
| 108 | bracket-escape | `[a-\-]` | `5b612d5c2d5d` | `-` | `2d` | 1 | `[a-\-]` does NOT match `-` either |
| 109 | bracket-escape | `[a\]` | `5b615c5d` | `a` | `61` | 1 | escaped `]` leaves bracket unclosed |
| 110 | bracket-escape | `[a\]` | `5b615c5d` | `[a]` | `5b615d` | 0 | unclosed `[a\]` backtracks to literal `[` + `a` + `\]` |
| 111 | bracket-escape | `[\` | `5b5c` | `[\` | `5b5c` | 1 | trailing `\` inside `[` returns NOMATCH (no backtrack) |
| 112 | bracket-escape | `[a-\` | `5b612d5c` | `[a-\` | `5b612d5c` | 1 | trailing `\` as range end returns NOMATCH (no backtrack) |
| 113 | unterminated | `[` | `5b` | `[` | `5b` | 0 | bare `[` backtracks to literal `[` |
| 114 | unterminated | `[a` | `5b61` | `[a` | `5b61` | 0 | unterminated `[a` backtracks to literal `[` |
| 115 | unterminated | `[a` | `5b61` | `a` | `61` | 1 | unterminated `[a` does not match `a` |
| 116 | unterminated | `[a*` | `5b612a` | `[aXYZ` | `5b6158595a` | 0 | after backtrack, `*` is active wildcard |
| 117 | unterminated | `[]` | `5b5d` | `[]` | `5b5d` | 0 | 1st reading trap: `]` first leaves bracket unclosed -> matches `[]` |
| 118 | unterminated | `[]` | `5b5d` | `]` | `5d` | 1 | `[]` does NOT match `]` |
| 119 | unterminated | `[!]` | `5b215d` | `[!]` | `5b215d` | 0 | `[!]` unclosed -> backtracks to literal `[!]` |
| 120 | unterminated | `[^]` | `5b5e5d` | `[^]` | `5b5e5d` | 0 | `[^]` unclosed -> backtracks to literal `[^]` |
| 121 | unterminated | `[!a` | `5b2161` | `[!a` | `5b2161` | 0 | unclosed negated bracket backtracks to literal |
| 122 | unterminated | `[!a` | `5b2161` | `b` | `62` | 1 | unclosed negated bracket does not match `b` |
| 123 | unterminated | `[![` | `5b215b` | `[![` | `5b215b` | 0 | matched `[` in `matched:` loop hits NUL -> backtracks, ignores `!` |
| 124 | unterminated | `[!a-c` | `5b21612d63` | `[!a-c` | `5b21612d63` | 0 | unclosed bracket after closed range backtracks |
| 125 | unterminated | `[a-` | `5b612d` | `[a-` | `5b612d` | 1 | 1st reading trap: `[a-` hits `cend==0` -> NOMATCH, no backtrack! |
| 126 | unterminated | `[a\` | `5b615c` | `[a\` | `5b615c` | 1 | trailing `\` after `a` -> NOMATCH, no backtrack |
| 127 | unterminated | `[!a-\` | `5b21612d5c` | `[!a-\` | `5b21612d5c` | 1 | trailing `\` at range end -> NOMATCH, no backtrack |
| 128 | unterminated | `*[a` | `2a5b61` | `xx[a` | `78785b61` | 0 | `*` before unterminated `[` |
| 129 | unterminated | `*[a*b` | `2a5b612a62` | `x[aZZb` | `785b615a5a62` | 0 | `*` before and inside unterminated `[` |
| 130 | unterminated | `[[:alpha:]` | `5b5b3a616c7068613a5d` | `[[:alpha:]` | `5b5b3a616c7068613a5d` | 1 | unclosed bracket after valid class backtracks |
| 131 | charclass | `[[:alnum:]]` | `5b5b3a616c6e756d3a5d5d` | `7` | `37` | 0 | alnum ASCII digit |
| 132 | charclass | `[[:alnum:]]` | `5b5b3a616c6e756d3a5d5d` | `é` | `c3a9` | 0 | alnum non-ASCII letter |
| 133 | charclass | `[[:alnum:]]` | `5b5b3a616c6e756d3a5d5d` | `_` | `5f` | 1 | alnum excludes `_` |
| 134 | charclass | `[[:alpha:]]` | `5b5b3a616c7068613a5d5d` | `Z` | `5a` | 0 | alpha ASCII |
| 135 | charclass | `[[:alpha:]]` | `5b5b3a616c7068613a5d5d` | `é` | `c3a9` | 0 | alpha Latin-1 |
| 136 | charclass | `[[:alpha:]]` | `5b5b3a616c7068613a5d5d` | `β` | `ceb2` | 0 | alpha Greek |
| 137 | charclass | `[[:alpha:]]` | `5b5b3a616c7068613a5d5d` | `漢` | `e6bca2` | 0 | alpha CJK ideograph |
| 138 | charclass | `[[:alpha:]]` | `5b5b3a616c7068613a5d5d` | `5` | `35` | 1 | alpha excludes digit |
| 139 | charclass | `[[:blank:]]` | `5b5b3a626c616e6b3a5d5d` | `\t` | `09` | 0 | blank ASCII TAB |
| 140 | charclass | `[[:blank:]]` | `5b5b3a626c616e6b3a5d5d` | ` ` | `20` | 0 | blank ASCII space |
| 141 | charclass | `[[:blank:]]` | `5b5b3a626c616e6b3a5d5d` | `U+3000` | `e38080` | 0 | blank ideographic space |
| 142 | charclass | `[[:blank:]]` | `5b5b3a626c616e6b3a5d5d` | `U+00A0` | `c2a0` | 1 | 1st reading trap: NBSP is NOT in blank |
| 143 | charclass | `[[:cntrl:]]` | `5b5b3a636e74726c3a5d5d` | `\x01` | `01` | 0 | cntrl C0 |
| 144 | charclass | `[[:cntrl:]]` | `5b5b3a636e74726c3a5d5d` | `\x7f` | `7f` | 0 | cntrl DEL |
| 145 | charclass | `[[:cntrl:]]` | `5b5b3a636e74726c3a5d5d` | `U+0080` | `c280` | 0 | cntrl C1 |
| 146 | charclass | `[[:cntrl:]]` | `5b5b3a636e74726c3a5d5d` | `U+2028` | `e280a8` | 0 | cntrl LINE SEPARATOR |
| 147 | charclass | `[[:digit:]]` | `5b5b3a64696769743a5d5d` | `9` | `39` | 0 | digit ASCII |
| 148 | charclass | `[[:digit:]]` | `5b5b3a64696769743a5d5d` | `U+0660` | `d9a0` | 1 | digit is ASCII-only (excludes Arabic-Indic ٠) |
| 149 | charclass | `[[:graph:]]` | `5b5b3a67726170683a5d5d` | `!` | `21` | 0 | graph ASCII |
| 150 | charclass | `[[:graph:]]` | `5b5b3a67726170683a5d5d` | ` ` | `20` | 1 | graph excludes space |
| 151 | charclass | `[[:graph:]]` | `5b5b3a67726170683a5d5d` | `U+00A0` | `c2a0` | 0 | NBSP IS in graph |
| 152 | charclass | `[[:lower:]]` | `5b5b3a6c6f7765723a5d5d` | `z` | `7a` | 0 | lower ASCII |
| 153 | charclass | `[[:lower:]]` | `5b5b3a6c6f7765723a5d5d` | `é` | `c3a9` | 0 | lower Latin-1 |
| 154 | charclass | `[[:lower:]]` | `5b5b3a6c6f7765723a5d5d` | `U+01C5` | `c785` | 0 | titlecase `ǅ` is in BOTH lower and upper |
| 155 | charclass | `[[:upper:]]` | `5b5b3a75707065723a5d5d` | `U+01C5` | `c785` | 0 | titlecase `ǅ` is in BOTH upper and lower |
| 156 | charclass | `[[:upper:]]` | `5b5b3a75707065723a5d5d` | `É` | `c389` | 0 | upper Latin-1 |
| 157 | charclass | `[[:print:]]` | `5b5b3a7072696e743a5d5d` | ` ` | `20` | 0 | print includes space |
| 158 | charclass | `[[:print:]]` | `5b5b3a7072696e743a5d5d` | `\t` | `09` | 1 | print excludes TAB |
| 159 | charclass | `[[:print:]]` | `5b5b3a7072696e743a5d5d` | `U+3000` | `e38080` | 0 | print includes non-ASCII blank |
| 160 | charclass | `[[:punct:]]` | `5b5b3a70756e63743a5d5d` | `!` | `21` | 0 | punct ASCII |
| 161 | charclass | `[[:punct:]]` | `5b5b3a70756e63743a5d5d` | `U+00A0` | `c2a0` | 0 | 1st reading trap: NBSP IS in punct! |
| 162 | charclass | `[[:punct:]]` | `5b5b3a70756e63743a5d5d` | `😀` | `f09f9880` | 0 | emoji IS in punct/graph/print |
| 163 | charclass | `[[:space:]]` | `5b5b3a73706163653a5d5d` | `\n` | `0a` | 0 | space ASCII LF |
| 164 | charclass | `[[:space:]]` | `5b5b3a73706163653a5d5d` | `U+2028` | `e280a8` | 0 | space includes LINE SEPARATOR |
| 165 | charclass | `[[:space:]]` | `5b5b3a73706163653a5d5d` | `U+00A0` | `c2a0` | 1 | 1st reading trap: NBSP is NOT in space! |
| 166 | charclass | `[[:xdigit:]]` | `5b5b3a7864696769743a5d5d` | `f` | `66` | 0 | xdigit ASCII hex |
| 167 | charclass | `[[:xdigit:]]` | `5b5b3a7864696769743a5d5d` | `U+FF21` | `efbca1` | 1 | xdigit is ASCII-only (excludes fullwidth Ａ) |
| 168 | charclass | `[[:combining:]]` | `5b5b3a636f6d62696e696e673a5d5d` | `U+0301` | `cc81` | 0 | 1st reading trap: 13th glibc class `combining`! |
| 169 | charclass | `[[:combining:]]` | `5b5b3a636f6d62696e696e673a5d5d` | `a` | `61` | 1 | `combining` has 0 ASCII chars |
| 170 | charclass | `[[:combining_level3:]]` | `5b5b3a636f6d6269...333a5d5d (22B)` | `U+0301` | `cc81` | 1 | `_` breaks class scan -> normal_bracket |
| 171 | charclass | `[[:combining_level3:]]` | `5b5b3a636f6d6269...333a5d5d (22B)` | `:]` | `3a5d` | 0 | fallback matches `:` then literal `]` |
| 172 | charclass | `[[:foo:]]` | `5b5b3a666f6f3a5d5d` | `a` | `61` | 1 | invalid class name -> immediate NOMATCH |
| 173 | charclass | `[[:foo:]a]` | `5b5b3a666f6f3a5d615d` | `a` | `61` | 1 | invalid class before match -> immediate NOMATCH |
| 174 | charclass | `[a[:foo:]]` | `5b615b3a666f6f3a5d5d` | `a` | `61` | 0 | 1st reading trap: invalid class AFTER match is skipped unchecked! |
| 175 | charclass | `[[::]]` | `5b5b3a3a5d5d` | `a` | `61` | 1 | empty class name fails before match |
| 176 | charclass | `[a[::]]` | `5b615b3a3a5d5d` | `a` | `61` | 0 | empty class name skipped unchecked after match |
| 177 | charclass | `[[:z:]]` | `5b5b3a7a3a5d5d` | `z]` | `7a5d` | 0 | 1st reading trap: `c >= z` bug makes `[:z:]` fallback to literals! |
| 178 | charclass | `[a[:z:]]` | `5b615b3a7a3a5d5d` | `a]` | `615d` | 0 | `c >= z` bug in `matched:` closes bracket early! |
| 179 | charclass | `[a[:A:]]` | `5b615b3a413a5d5d` | `a]` | `615d` | 0 | non-lowercase in `matched:` `[:A:]` closes bracket early |
| 180 | charclass | `[a[:a*2046:]]` | `5b615b3a61616161...613a5d5d (2053B)` | `a` | `61` | 0 | max skipped class length in `matched:` is 2046 (`++c1 < 2048`) |
| 181 | charclass | `[a[:a*2047:]]` | `5b615b3a61616161...613a5d5d (2054B)` | `a` | `61` | 1 | 2047 `a`s hits `++c1 == 2048` -> NOMATCH |
| 182 | charclass | `[[:alpha:]-z]` | `5b5b3a616c7068613a5d2d7a5d` | `-` | `2d` | 0 | `-` after class is literal `-`, not range |
| 183 | charclass | `[A-[:alpha:]]` | `5b412d5b3a616c7068613a5d5d` | `B]` | `425d` | 0 | range end does not parse `[:`, uses `[` as `cend` -> `A..[` + trailing `]` |
| 184 | equiv | `[[=a=]]` | `5b5b3d613d5d5d` | `a` | `61` | 0 | C collate (`nrules=0`): matches exact `a` |
| 185 | equiv | `[[=a=]]` | `5b5b3d613d5d5d` | `á` | `c3a1` | 1 | 1st reading trap: C collate -> `[=a=]` does NOT match `á`! |
| 186 | equiv | `[[=a=]]` | `5b5b3d613d5d5d` | `A` | `41` | 1 | C collate: `[=a=]` does not match `A` |
| 187 | equiv | `[[=é=]]` | `5b5b3dc3a93d5d5d` | `é` | `c3a9` | 0 | wide mode `[=é=]` matches `é` |
| 188 | equiv | `[[=\=]]` | `5b5b3d5c3d5d5d` | `\` | `5c` | 0 | `\` is not escape inside `[=...=]` |
| 189 | equiv | `[[=]=]]` | `5b5b3d5d3d5d5d` | `]` | `5d` | 0 | `]` inside `[=]=]` matches `]` |
| 190 | equiv | `[[===]]` | `5b5b3d3d3d5d5d` | `=` | `3d` | 0 | `=` inside `[===]` matches `=` |
| 191 | equiv | `[[==]]` | `5b5b3d3d5d5d` | `[]` | `5b5d` | 0 | malformed `[==]` before match falls back to literal `[`, `=`, closes early |
| 192 | equiv | `[[==]]` | `5b5b3d3d5d5d` | `=]` | `3d5d` | 0 | malformed `[==]` matches `=` + trailing `]` |
| 193 | equiv | `[[=xy=]a]` | `5b5b3d78793d5d615d` | `[a]` | `5b615d` | 0 | 2-char `[=xy=]` falls back before match, closes at inner `]` |
| 194 | equiv | `[a[==]]` | `5b615b3d3d5d5d` | `a` | `61` | 1 | 1st reading trap: malformed `[==]` AFTER match -> immediate NOMATCH! |
| 195 | equiv | `[a[=xy=]]` | `5b615b3d78793d5d5d` | `a` | `61` | 1 | 2-char `[=xy=]` AFTER match -> immediate NOMATCH! |
| 196 | equiv | `[a[=a]` | `5b615b3d615d` | `a` | `61` | 1 | unterminated `[=` after match -> immediate NOMATCH |
| 197 | equiv | `[[=a=]-c]` | `5b5b3d613d5d2d635d` | `b` | `62` | 1 | `[=a=]` cannot start a range |
| 198 | equiv | `[[=a=]-c]` | `5b5b3d613d5d2d635d` | `-` | `2d` | 0 | `-` after `[=a=]` is literal |
| 199 | equiv | `[a-[=c=]]` | `5b612d5b3d633d5d5d` | `=]` | `3d5d` | 0 | range end does not parse `[=`, uses `[` (`a..[` empty) + `=` + `]` |
| 200 | equiv | `[A-[=c=]]` | `5b412d5b3d633d5d5d` | `B]` | `425d` | 0 | `A..[` matches `B`, inner `]` closes, trailing `]` matches `]` |
| 201 | equiv | `[![=a=]]` | `5b215b3d613d5d5d` | `b` | `62` | 0 | negated equivalence class |
| 202 | collsym | `[[.a.]]` | `5b5b2e612e5d5d` | `a` | `61` | 0 | C collate: single-char `[.a.]` matches `a` |
| 203 | collsym | `[[.a.]]` | `5b5b2e612e5d5d` | `b` | `62` | 1 | single-char `[.a.]` misses `b` |
| 204 | collsym | `[[.é.]]` | `5b5b2ec3a92e5d5d` | `é` | `c3a9` | 0 | wide mode single-char `[.é.]` matches `é` |
| 205 | collsym | `[[...]]` | `5b5b2e2e2e5d5d` | `.` | `2e` | 0 | `[...]` has `c1=1`, char `.` |
| 206 | collsym | `[[.].]]` | `5b5b2e5d2e5d5d` | `]` | `5d` | 0 | `[.].]` matches `]` |
| 207 | collsym | `[[.\.]]` | `5b5b2e5c2e5d5d` | `\` | `5c` | 0 | `\` is not escape inside `[. .]` |
| 208 | collsym | `[[.a.]-c]` | `5b5b2e612e5d2d635d` | `b` | `62` | 0 | `[.a.]` as range start |
| 209 | collsym | `[a-[.c.]]` | `5b612d5b2e632e5d5d` | `b` | `62` | 0 | `[.c.]` as range end |
| 210 | collsym | `[[.a.]-[.c.]]` | `5b5b2e612e5d2d5b2e632e5d5d` | `b` | `62` | 0 | both range ends as collating symbols |
| 211 | collsym | `[[.a.]-]` | `5b5b2e612e5d2d5d` | `a` | `61` | 1 | 1st reading trap: `is_range` omits `p[1]!=]` -> `a` does NOT match! |
| 212 | collsym | `[[.a.]-]` | `5b5b2e612e5d2d5d` | `-` | `2d` | 0 | `[[.a.]-]` still matches literal `-` |
| 213 | collsym | `[[.ab.]]` | `5b5b2e61622e5d5d` | `ab` | `6162` | 1 | multi-char `[.ab.]` fails when `nrules=0` |
| 214 | collsym | `[[.ab.]a]` | `5b5b2e61622e5d615d` | `a` | `61` | 1 | multi-char `[.ab.]` before match -> immediate NOMATCH |
| 215 | collsym | `[[..]]` | `5b5b2e2e5d5d` | `.` | `2e` | 1 | empty `[..]` (`c1=0`) -> immediate NOMATCH |
| 216 | collsym | `[a[.ab.]]` | `5b615b2e61622e5d5d` | `a` | `61` | 0 | 1st reading trap: `[.ab.]` AFTER match is skipped unchecked! |
| 217 | collsym | `[a[..]]` | `5b615b2e2e5d5d` | `a` | `61` | 0 | empty `[..]` AFTER match is skipped unchecked |
| 218 | collsym | `[[.a` | `5b5b2e61` | `[[.a` | `5b5b2e61` | 1 | unterminated `[.` -> immediate NOMATCH (no backtrack) |
| 219 | collsym | `[a[.b` | `5b615b2e62` | `a` | `61` | 1 | unterminated `[.` after match -> immediate NOMATCH |
| 220 | wide-range | `[à-ÿ]` | `5bc3a02dc3bf5d` | `é` | `c3a9` | 0 | both bounds and target <= U+00FF -> wide range works |
| 221 | wide-range | `[\x01-ÿ]` | `5b012dc3bf5d` | `ÿ` | `c3bf` | 0 | U+00FF is last code point in `collseqwc` |
| 222 | wide-range | `[\x01-ÿ]` | `5b012dc3bf5d` | `Ā` | `c480` | 1 | U+0100 has `fcollseq == 0xffffffff` -> fails range |
| 223 | wide-range | `[α-ω]` | `5bceb12dcf895d` | `β` | `ceb2` | 1 | 1st reading trap: `LC_COLLATE=C` `collseqwc` lacks >= U+0100! |
| 224 | wide-range | `[α-ω]` | `5bceb12dcf895d` | `α` | `ceb1` | 1 | even lower endpoint `α` fails `[α-ω]`! |
| 225 | wide-range | `[α-α]` | `5bceb12dceb15d` | `α` | `ceb1` | 1 | even `[α-α]` fails on `α`! |
| 226 | wide-range | `[é-α]` | `5bc3a92dceb15d` | `é` | `c3a9` | 0 | 1st reading trap: `hcollseq==~0` matches `lcollseq==fcollseq`! |
| 227 | wide-range | `[é-α]` | `5bc3a92dceb15d` | `ê` | `c3aa` | 1 | `hcollseq==~0` rejects `ê != é` |
| 228 | wide-range | `[é-α]` | `5bc3a92dceb15d` | `α` | `ceb1` | 1 | `fcollseq==~0` rejects `α` |
| 229 | wide-range | `[ÿ-Ā]` | `5bc3bf2dc4805d` | `ÿ` | `c3bf` | 0 | `ÿ`(0xff) matches `[ÿ-Ā]` via `lcollseq==fcollseq` |
| 230 | wide-range | `[ÿ-Ā]` | `5bc3bf2dc4805d` | `Ā` | `c480` | 1 | `Ā`(0x100) fails `[ÿ-Ā]` |
| 231 | wide-range | `[a-α]` | `5b612dceb15d` | `a` | `61` | 0 | wide matches `a` via `lcollseq==fcollseq` |
| 232 | wide-range | `[a-α]` | `5b612dceb15d` | `b` | `62` | 0 | 1st reading trap: wide fails, byte fallback `[a-\xce]` matches `b`! |
| 233 | wide-range | `[a-α]` | `5b612dceb15d` | `é` | `c3a9` | 1 | wide fails (`é != a`) AND byte fails (2 bytes vs 1) |
| 234 | wide-range | `[Ā-z]` | `5bc4802d7a5d` | `a` | `61` | 1 | `lcollseq==~0` fails `lcollseq <= hcollseq` |
| 235 | wide-range | `[Ā-z]` | `5bc4802d7a5d` | `Ā` | `c480` | 1 | `fcollseq==~0` fails |
| 236 | wide-range | `[α-a]` | `5bceb12d615d` | `a` | `61` | 1 | both wide and byte (`\xb1..a` empty) fail |
| 237 | wide-range | `[!a-\]` | `5b21612d5c5d` | `β` | `ceb2` | 0 | 1st reading trap: `fcollseq(β)==~0` skips `\]` escape -> `]` closes! |
| 238 | wide-range | `[!a-\]` | `5b21612d5c5d` | `x` | `78` | 1 | for `x<=0xff`, `\]` IS escaped -> unclosed `[` -> NOMATCH |
| 239 | wide-range | `[!a-\]]` | `5b21612d5c5d5d` | `β` | `ceb2` | 1 | early jump closes on 1st `]`, leaving trailing `]` -> NOMATCH |
| 240 | wide-range | `[!a-\]]` | `5b21612d5c5d5d` | `β]` | `ceb25d` | 0 | early jump closes on 1st `]`, trailing `]` matches `]` -> MATCH! |
| 241 | wide-range | `[!a-[.c.]]` | `5b21612d5b2e632e5d5d` | `β` | `ceb2` | 1 | early jump skips `[.c.]` -> 1st `]` closes, trailing `]` unmatched |
| 242 | wide-range | `[!a-[.c.]]` | `5b21612d5b2e632e5d5d` | `β]` | `ceb25d` | 0 | early jump skips `[.c.]` -> matches `β]`! |
| 243 | wide-range | `[!a-[.ab.]]` | `5b21612d5b2e61622e5d5d` | `β]` | `ceb25d` | 0 | early jump even skips invalid `[.ab.]` -> matches `β]`! |
| 244 | wide-range | `[!a-[.ab.]]` | `5b21612d5b2e61622e5d5d` | `x` | `78` | 1 | for `x<=0xff`, invalid `[.ab.]` fails with NOMATCH |
| 245 | wide-range | `[!a-\]β]` | `5b21612d5c5dceb25d` | `ββ]` | `ceb2ceb25d` | 0 | early jump closes on 1st `]`, leaving literal `β]` |
| 246 | fallthrough | `?` | `3f` | `é` | `c3a9` | 0 | wide pass matches 1 code point |
| 247 | fallthrough | `??` | `3f3f` | `é` | `c3a9` | 0 | 1st reading trap: wide fails, byte fallback matches 2 UTF-8 bytes! |
| 248 | fallthrough | `???` | `3f3f3f` | `é` | `c3a9` | 1 | 3 `?`s fail both wide (1) and byte (2) |
| 249 | fallthrough | `?` | `3f` | `€` | `e282ac` | 0 | wide pass matches 3-byte UTF-8 |
| 250 | fallthrough | `??` | `3f3f` | `€` | `e282ac` | 1 | 2 `?`s fail wide (1) and byte (3) |
| 251 | fallthrough | `???` | `3f3f3f` | `€` | `e282ac` | 0 | byte fallback matches 3 UTF-8 bytes of `€`! |
| 252 | fallthrough | `?` | `3f` | `😀` | `f09f9880` | 0 | wide pass matches 4-byte UTF-8 |
| 253 | fallthrough | `????` | `3f3f3f3f` | `😀` | `f09f9880` | 0 | byte fallback matches 4 UTF-8 bytes of `😀`! |
| 254 | fallthrough | `[é]?` | `5bc3a95d3f` | `é` | `c3a9` | 0 | 1st reading trap: byte fallback sees `[\xc3\xa9]?` -> MATCH! |
| 255 | fallthrough | `[!a][!a]` | `5b21615d5b21615d` | `é` | `c3a9` | 0 | byte fallback matches `\xc3` and `\xa9` neither `a`! |
| 256 | fallthrough | `[!é]` | `5b21c3a95d` | `é` | `c3a9` | 1 | wide fails, byte `[!\xc3\xa9]` fails on `\xc3` |
| 257 | fallthrough | `[!β][!β]` | `5b21ceb25d5b21ceb25d` | `é` | `c3a9` | 0 | byte fallback: `\xc3,\xa9` not in `{\xce,\xb2}` -> MATCH! |
| 258 | fallthrough | `[!α][!α]` | `5b21ceb15d5b21ceb15d` | `β` | `ceb2` | 1 | byte fallback: `\xce` IS in `{\xce,\xb1}` -> NOMATCH |
| 259 | fallthrough | `[α-ω]?` | `5bceb12dcf895d3f` | `β` | `ceb2` | 0 | byte fallback: `\xce` in `[\xce\xb1-\xcf\x89]` + `?` -> MATCH! |
| 260 | fallthrough | `[[:alpha:]][[:alpha:]]` | `5b5b3a616c706861...613a5d5d (22B)` | `é` | `c3a9` | 1 | byte `_ISCTYPE` is ASCII-only -> `\xc3` fails -> NOMATCH |
| 261 | fallthrough | `[[:alpha:]]` | `5b5b3a616c7068613a5d5d` | `é` | `c3a9` | 0 | wide pass matches `é` |
| 262 | utf8/invalid | `?` | `3f` | `ff` | `ff` | 0 | invalid UTF-8 name -> byte fallback matches 1 byte |
| 263 | utf8/invalid | `?` | `3f` | `c3` | `c3` | 0 | truncated 2-byte UTF-8 -> byte fallback matches 1 byte |
| 264 | utf8/invalid | `??` | `3f3f` | `c0af` | `c0af` | 0 | overlong 2-byte UTF-8 -> byte fallback (2 bytes) |
| 265 | utf8/invalid | `?` | `3f` | `c0af` | `c0af` | 1 | overlong rejected by `mbsrtowcs` -> `?` does not match 2 bytes |
| 266 | utf8/invalid | `?` | `3f` | `eda080` | `eda080` | 1 | UTF-16 surrogate rejected -> `?` fails on 3 bytes |
| 267 | utf8/invalid | `???` | `3f3f3f` | `eda080` | `eda080` | 0 | UTF-16 surrogate -> byte fallback matches 3 bytes |
| 268 | utf8/invalid | `?` | `3f` | `f4908080` | `f4908080` | 0 | 1st reading trap: glibc `mbsrtowcs` accepts U+110000 as 1 wide char! |
| 269 | utf8/invalid | `????` | `3f3f3f3f` | `f4908080` | `f4908080` | 0 | and byte fallback ALSO matches 4 bytes of U+110000 |
| 270 | utf8/invalid | `?` | `3f` | `f888808080` | `f888808080` | 0 | 1st reading trap: glibc accepts 5-byte UTF-8 (0x200000) as 1 wide char! |
| 271 | utf8/invalid | `?` | `3f` | `f887bfbfbf` | `f887bfbfbf` | 1 | overlong 5-byte rejected by `mbsrtowcs` |
| 272 | utf8/invalid | `?` | `3f` | `fc8480808080` | `fc8480808080` | 0 | glibc accepts 6-byte UTF-8 (0x4000000) as 1 wide char! |
| 273 | utf8/invalid | `?` | `3f` | `fdbfbfbfbfbf` | `fdbfbfbfbfbf` | 0 | glibc accepts max 6-byte 0x7FFFFFFF as 1 wide char |
| 274 | utf8/invalid | `[\xc0-\xff][\x80-\xbf]` | `5bc02dff5d5b802dbf5d` | `é` | `c3a9` | 0 | invalid UTF-8 pattern -> byte fallback matches UTF-8 bytes of `é` |
| 275 | utf8/invalid | `[[:alpha:]]*` | `5b5b3a616c7068613a5d5d2a` | `é`+`ff` | `c3a9ff` | 1 | 1st reading trap: trailing invalid byte forces whole match to byte mode! |
| 276 | utf8/invalid | `[[:alpha:]]*` | `5b5b3a616c7068613a5d5d2a` | `a`+`ff` | `61ff` | 0 | byte mode `[[:alpha:]]` still matches ASCII `a` |
| 277 | utf8/invalid | `[[:alpha:]]*` | `5b5b3a616c7068613a5d5d2a` | `é`+`a` | `c3a961` | 0 | without invalid byte, wide mode matches `é` |
| 278 | utf8/invalid | `*`+`ff` | `2aff` | `é`+`ff` | `c3a9ff` | 0 | invalid pattern byte forces byte mode, `*` matches `\xc3\xa9` |
| 279 | utf8/invalid | `ff`+`[[:alpha:]]` | `ff5b5b3a616c7068613a5d5d` | `ff`+`é` | `ffc3a9` | 1 | invalid pattern forces byte mode; `é` fails `[[:alpha:]]` |
| 280 | utf8/invalid | `ff`+`[![:combining:]]` | `ff5b215b3a636f6d62696e696e673a5d5d` | `ff`+`a` | `ff61` | 0 | `combining` is valid in byte mode too (empty set, negated matches `a`) |
| 281 | utf8/invalid | `ff`+`[[:combining:]]` | `ff5b5b3a636f6d62696e696e673a5d5d` | `ff`+`80` | `ff80` | 1 | byte mode `_ISCTYPE` rejects all high bytes |
| 282 | utf8/invalid | `[\x80-\xff]` | `5b802dff5d` | `ff` | `ff` | 0 | byte mode unsigned range `0x80..0xff` works |
| 283 | utf8/invalid | `\`+`é`+`ff` | `5cc3a9ff` | `é`+`ff` | `c3a9ff` | 0 | byte mode `\` escapes lead byte `\xc3`, rest matches literally |

---

## 6. What Stored Session and Window Names Can Hold (tmux 3.8)

### `session_check_name` no longer exists in tmux 3.8

Contrary to older tmux releases (where `session_check_name` forbade or replaced `:` and `.` with `_`), **tmux 3.8 has no `session_check_name`**. Both session names (`cmd-new-session.c:114-120`, `cmd-rename-session.c:57-63`, `session.c:135-148`) and window names (`cmd-new-session.c:104-110`, `cmd-new-window.c:86-92`, `cmd-rename-window.c:54-60`, `cmd-break-pane.c:114-172`, `window.c:558-570`, `names.c:98,169`, `input.c:2839-2852`) use the exact same two functions in `tmux.c:303-325`:

- `check_name(const char *name)` (`tmux.c:320-325`): returns `utf8_isvalid(name)`.
- `clean_name(const char *name, int untrusted)` (`tmux.c:303-317`): returns `NULL` if `!utf8_isvalid(name)`; if `untrusted != 0`, replaces `#` with `_` wherever `cp[0] == '#' && cp[1] == '('`; then calls `utf8_stravis(&new_name, copy, VIS_OCTAL|VIS_CSTYLE|VIS_TAB|VIS_NL)`.
- `window_set_name(w, new_name, untrusted)` (`window.c:558-570`): calls `clean_name(new_name, untrusted)` and replaces `w->name` if non-`NULL` (silently keeping the old name on invalid input).
- Non-command creation paths: `session_create` without explicit name generates `"%u"` or `"%s-%u"` (`session.c:138-147`, prefix from `clean_name(group, 0)`); `window_create` initializes `""` (`window.c:420`), then `default_window_name` -> `parse_window_name` -> `clean_name(..., 0)` or `""` (`names.c:108-174`).

### Exact byte acceptance and rewrite rules (verified on live `tmux 3.8`)

1. **Empty string `""`**: **accepted** for both sessions (`new-session -s ''`, `rename-session ''`) and windows (`rename-window ''`), stored as `""`.
2. **ASCII `0x01..0x7F`** (all 127 non-NUL ASCII bytes swept on live `tmux 3.8`):
   - **Rejected** (`utf8_isvalid`, `utf8.c:842`): all C0 controls `0x01..0x1F` (including `\t`, `\n`, `\r`, BEL, ESC) and DEL `0x7F` (`invalid session/window name`).
   - **Accepted**: all 95 printable ASCII bytes `0x20..0x7E`, **including `:`, `.`, `;` (escaped as `\;` in argv), space, `$`, `@`, `%`, `*`, `?`, `[`, `]`, `!`, `^`, `\`**. Neither `:` nor `.` is rewritten!
   - **Rewritten**:
     - **`\` (`0x5C`) is always doubled to `\\`**, because `clean_name` passes `VIS_OCTAL|VIS_CSTYLE|VIS_TAB|VIS_NL` without `VIS_NOSLASH` (`compat/vis.c:60-63`). Verified: `new-session -s 'a\b'` and `rename-window 'a\b'` both store `a\\b` (`61 5c 5c 62`).
     - When `untrusted == 1` (`names.c:98` automatic-rename, `input.c:2851` `ESC k ... ESC \` with `allow-rename on`): `#(` is rewritten to `_(` (verified: `ESC k #(cmd) ESC \` stores `_(cmd)`). When `untrusted == 0` (explicit `new-session`/`rename-session`/`new-window`/`rename-window`), `format_single*` runs before `check_name` (so `##(x)` becomes `#(x)` and is stored verbatim as `#(x)`).
     - All other bytes in `0x20..0x7E` are stored verbatim (`isvisible` in `compat/vis.c:41-51` is true for all `0x20..0x7E` because `VIS_SP` is not set).
3. **High bytes and UTF-8** (verified on live `tmux 3.8`):
   - **Rejected**: all lone high bytes `0x80..0xFF`, all overlong UTF-8 (`C0 AF`, `E0 80 AF`, `F0 80 80 AF`), UTF-16 surrogates (`U+D800..U+DFFF`), 4-byte `>= U+140000` (`0xF5..0xF7`), and 5-/6-byte UTF-8 (`0xF8..0xFD`) — `utf8_open` (`utf8.c:714-721`) only opens `0xC2..0xDF` (2B), `0xE0..0xEF` (3B), and `0xF0..0xF4` (4B).
   - **Accepted and stored verbatim** (`utf8_strvis`, `utf8.c:769-776`): all valid 2-, 3-, and 4-byte sequences accepted by `utf8_open` + glibc `mbtowc` + `utf8_width` (`utf8.c:558-609`), which is **every non-surrogate code point `U+0080..U+13FFFF`**!
     - Includes C1 controls `U+0080..U+009F` (`utf8.c:582` forces width 0; verified stored verbatim).
     - Includes `U+110000..U+13FFFF` (`F4 90 80 80 .. F4 BF BF BF`) because `utf8_open` permits lead byte `0xF4` and glibc's `mbtowc` accepts up to `0x7FFFFFFF` (verified: `rename-session` and `rename-window` both store `f4 90 80 80` and `f4 bf bf bf` verbatim, while rejecting `f5 80 80 80`).

### Consequence for the `name` side of `fnmatch(pattern, name, 0)`

Every stored session or window name in tmux 3.8 is **guaranteed to be valid glibc UTF-8** (`0x20..0x7E` and non-surrogate 2-to-4-byte UTF-8 `U+0080..U+13FFFF`), free of `0x00..0x1F` and `0x7F`, with backslashes appearing only in pairs (`\\`). Thus `fnmatch_convert_to_wide(name)` always succeeds on stored names; only `pattern` (raw user target string) can trigger decode failure. However, because glibc 2.39 falls through from wide `FNM_NOMATCH` to `internal_fnmatch`, the byte-level pass is still live for every valid UTF-8 `(pattern, name)` pair!

---

## 7. Proposed Lean 4 Shape (No Mathlib)

Consistent with `Tmuxspec/Parse/Types.lean` (`abbrev Bytes := List UInt8`) and the no-`sorry`/no-`axiom`/no-`native_decide`/no-`unsafe` rules:

```lean
namespace Tmuxspec.Target

abbrev Bytes := List UInt8

inductive PrimClass where
  | alpha | lower | upper | punct | combining
deriving DecidableEq, Repr

inductive CharClass where
  | alnum | alpha | blank | cntrl | digit | graph
  | lower | print | punct | space | upper | xdigit | combining
deriving DecidableEq, Repr

abbrev NonAsciiOracle := PrimClass → UInt32 → Bool

structure Config where
  posixlyCorrect : Bool := false
  nonAscii : NonAsciiOracle

inductive BracketRes where
  | matched (rest : List UInt32)
  | noMatch
  | unterminated

inductive SkipRes where
  | closed (rest : List UInt32)
  | syntaxErr
  | unterminated
```

### Helper structure

1. **`decodeGlibcUtf8 (bs : Bytes) : Option (List UInt32)`**
   Decodes glibc RFC 2279 1-to-6-byte sequences (`0x01..0x7FFFFFFF`, no overlongs, no `0xD800..0xDFFF`). Stops at first NUL if modeling C-string truncation (`bs.takeWhile (· != 0)` at top level).
2. **`isAsciiClass (cls : CharClass) (b : UInt8) : Bool`** and **`isWideClass (oracle : NonAsciiOracle) (cls : CharClass) (cp : UInt32) : Bool`**
   Implements Section 3.4 directly: pure ASCII tables for `< 0x80`, exact small lists for non-ASCII `blank` (13), `space` (15), `cntrl` (34), exact identities for `alnum`/`graph`/`print`, `false` for `cp > 0x10FFFF`, and `oracle` for the 5 primitive non-ASCII classes.
3. **`parseClassName (rest : List UInt32) : ClassScanRes`** (`ok cls after | invalid | fallback`)
   Scans up to 2048 `'a'..'y'` code points until `:]`, returning `fallback` on `< 'a' || >= 'z'`, `invalid` on `len == 2048` or unknown class name.
4. **`scanCollsym (rest : List UInt32) : Option (UInt32 × List UInt32)`**
   Scans until `.]`; returns `some (ch, after)` iff `c1 == 1`, else `none` (immediate `FNM_NOMATCH`).
5. **`skipMatched (rest : List UInt32) : SkipRes`**
   Exact model of `matched:` (`fnmatch_loop.c:854-917`): handles `\`, unchecked `[:...:]` (with `++c1 < 2048` and `c < 'a' || c >= 'z'` reset to `:`), strict 1-char `[=x=]`, unchecked `[. ... .]`, and NUL -> `.unterminated`.
6. **`evalBracket (wide : Bool) (cfg : Config) (fn : UInt32) (pInit : List UInt32) : BracketRes`**
   Handles `!`/`^`, leading `]`, calls `bracketLoop` implementing 6a-6g (including `wide` `collseqwc` cutoff at `0xFF`, `fcollseq == ~0` early jump, `[[.a.]-]` `is_range` quirk, and `skipMatched` on match).
7. **`matchSeg (wide : Bool) (cfg : Config) (pat str : List UInt32) : Option (List UInt32 × List UInt32)`**
   Matches a `*`-free prefix of `pat` against a prefix of `str` (handling `?`, `\`, literal, and `[` via `evalBracket` with `.unterminated` backtracking to literal `[`):
   - `matchSeg [] [] = some ([], [])`, `matchSeg [] (_ :: _) = none`,
   - `matchSeg ('*' :: rest) s = some ('*' :: rest, s)`,
   - otherwise consumes one pattern item and one string element and recurses.
8. **`collapseStars (pat str : List UInt32) : Option (List UInt32 × List UInt32)`**
   Consumes all leading `*` and `?` (failing on `?` if `str = []`), returning `(pat', str')` with `pat'` empty or not starting with `*`.
9. **`findFirstSeg (wide : Bool) (cfg : Config) (pat str : List UInt32) : Option (List UInt32 × List UInt32)`**
   Tries `matchSeg pat s` across all non-empty suffixes `s` of `str`, returning the first `some (nextPat, nextStr)`.
10. **`matchCore (wide : Bool) (cfg : Config) (pat str : List UInt32) : Bool`**
    - If `pat` starts with `'*'`: `collapseStars` -> if `pat' = []` return `true`; else `findFirstSeg pat' str'` -> `none => false`, `some ([], []) => true`, `some (nextPat, nextStr) => matchCore nextPat nextStr`.
    - Otherwise: `matchSeg pat str` -> `none => false`, `some ([], []) => true`, `some (nextPat, nextStr) => matchCore nextPat nextStr`.
11. **Top-level entry point**:
    ```lean
    def fnmatchWith (cfg : Config) (pat name : Bytes) : Bool :=
      let p := pat.takeWhile (· != 0)
      let s := name.takeWhile (· != 0)
      let wideHit :=
        match decodeGlibcUtf8 p, decodeGlibcUtf8 s with
        | some wp, some ws => matchCore true cfg wp ws
        | _, _ => false
      wideHit || matchCore false cfg (p.map UInt8.toUInt32) (s.map UInt8.toUInt32)

    def fnmatch (oracle : NonAsciiOracle) (pat name : Bytes) : Bool :=
      fnmatchWith { nonAscii := oracle } pat name
    ```

### What makes it terminate (no fuel needed)

Every recursive helper has a simple, strict natural-number measure provable by `omega` + standard list-length lemmas:

| Function | Termination measure | Why it strictly decreases |
|---|---|---|
| `decodeGlibcUtf8 bs` | `bs.length` | Every branch consumes 1..6 bytes. |
| `parseClassName`, `scanCollsym` | `rest.length` | Consumes 1 element per step. |
| `skipMatched rest` | `rest.length` | Plain char pops 1; `\x` pops 2; `[=x=]` pops 4; `[. ... .]` pops `>= 3`; `[:...:]` valid pops `>= 4`, and fallback resets to `:` which is 1 shorter than `'[' :: ':' :: tail`. |
| `bracketLoop c rest` | `rest.length` | Every branch (including `[:` and `[=` fallback to `normal_bracket`, where `:`/`=` is immediately popped into `c'`, and wide `fcollseq == ~0` early jump, which pops `-`, `cend`, `c'`) strictly reduces `rest.length`. Also yields proof `rest'.length < pInit.length` whenever `evalBracket = .matched rest'`. |
| `collapseStars pat str` | `pat.length` | Pops one `*` or `?` per step; yields `pat'.length ≤ pat.length`. |
| `matchSeg pat str` | `pat.length` | `?` and literal pop 1; `\x` pops 2; closed `[` pops to `rest'` with `rest'.length < pInit.length < pat.length`; unterminated `[` pops 1 (`'['`). Yields proof that if `pat` does not start with `'*'` and `matchSeg pat str = some (nextPat, _)`, then `nextPat.length < pat.length`. |
| `findFirstSeg pat str` | `str.length` | Drops head of `str` on each miss. |
| `matchCore pat str` | **`pat.length`** | When `pat` starts with `'*'`, `collapseStars` pops at least `'*'` (`pat'.length < pat.length`), and `matchSeg` returns `nextPat.length ≤ pat'.length < pat.length`. When `pat` does not start with `'*'`, `matchSeg` consumes at least one element before returning a `*`-headed `nextPat`, so `nextPat.length < pat.length`. |

This reproduces glibc's $O(|P| \cdot |S|)$ `ends`-pointer algorithm structurally, terminates by `pat.length` alone, and keeps the model total, pure, and proof-friendly without Mathlib.
