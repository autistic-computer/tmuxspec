# tmux 3.8 format engine

Source pin `7f2a35ad3321f9ba57a1062ca73b1f3ff26aca53`. This contract describes the bytes handed to and returned by the expander. A calling command can first parse command arguments and later print, parse JSON or draw the result. For example, `display-message` normally selects the time entry point, `-l` bypasses expansion, `-a` can enumerate variables, and `-j` can parse and reprint JSON. The built-in callbacks' individual meanings belong to the variables memo. (`NOTICE.md:7`, `format.c:4232–4248`, `cmd-display-message.c:108–162`.)

## Byte scanner and entry points

- Inputs and intermediate strings are NUL-terminated. For a `Bytes` input, use the prefix before the first zero byte. The output carries neither the C terminator nor implicit quoting. The scan copies ordinary bytes as-is, even if they are controls or invalid UTF-8. Expansion results are appended as bytes and do not re-enter the caller's scan. A failed construct stops that invocation and preserves its accumulated prefix. (`format.c:6743–6757`, `format.c:6786–6808`, `format.c:6678–6703`, `format.c:6873–6887`.)
- `format_expand` starts with depth zero, no expand flags, fresh timer origin and empty calendar cache. `format_expand_time` starts the same way with `FORMAT_EXPAND_TIME`. `format_single` creates a default tree, calls `format_expand`, then frees the tree. `format_single_from_state` passes the supplied client and the find state's session, window link and pane. `format_single_from_target` takes both the target client and target find state from the command-queue item. Default creation uses the command's issuing client as the job client, or null without an item, with tag and tree flags both zero. (`format.c:6890–6977`.)
- A tree has two clients. `ft->client` is the client passed to creation and owns the job cache and cycle timer. `ft->c` comes from defaults and supplies target-side client data. Item initialization imports `command`, copies populated item formats and copies the mouse event. Defaults classify the tree from the explicit pane, link or session, in that order, before inferring a missing session from the contextual client, link from the current session window, and pane from the active pane of that link. Install the client, session, link/window and pane, taking the window from the link or pane only when the window field is unset. The pane's top mode may add formats. Defaults also select the top paste buffer. (`format.c:172–189`, `format.c:4250–4259`, `format.c:4269–4301`, `cmd-queue.c:292–304`, `format.c:6979–7087`.)

| Bytes at scan cursor | Action |
| --- | --- |
| `#{` | Find the closing `}` with `skip` starting at the opening hash, replace the body, consume the closer. Missing closer or replacement failure ends the scan at the prefix already emitted. (`format.c:6798–6808`, `format.c:6879–6887`.) |
| `#(` | Match parentheses by raw byte count, starting at one, incrementing for every `(` and decrementing for every `)`. Quotes, backslashes, styles and brace expressions have no effect on the count. Missing closer ends the scan even when jobs are disabled. A complete job is empty when either no-jobs flag is set, otherwise use the job result described below. (`format.c:6761–6797`, `format.c:6879–6887`.) |
| One or more `#` immediately followed by `[` | Copy the entire hash run and opening bracket. Set the current style-end pointer with `skip` to the first eligible `]`, starting from the first hash. A missing `]` clears that bound and scanning continues. Continue scanning inside the brackets. The bound only suppresses letter aliases. (`format.c:6809–6832`, `format.c:6856–6863`.) |
| Two or more `#`, followed by any byte other than `[` or by NUL | Emit one hash per complete pair. If odd, leave the last hash to be scanned again with the following byte. (`format.c:6815–6845`.) |
| `#,` or `#}` | Emit the second byte alone, inside or outside a style. (`format.c:6846–6855`.) |
| `#D #F #H #I #P #S #T #W #h` | Elsewhere these invoke the same replacement path as the names `pane_id`, `window_flags`, `host`, `window_index`, `pane_index`, `session_name`, `pane_title`, `window_name`, `host_short` respectively. The precise test is that the pointer **after** the letter is beyond the last style-end bound, or there is no bound. (`format.c:221–279`, `format.c:6856–6877`.) |
| `#` plus any other byte | Copy hash and byte. This includes unmapped letters, `#:`, `#]`, whitespace and bytes ≥128. (`format.c:6756–6760`, `format.c:6856–6872`.) |
| Final lone `#` | Discard it and finish. (`format.c:6756–6757`.) |

**`skip(s, endBytes)`.** Start signed brace depth at zero. For each byte, increment it at `#{` first. For a hash followed by one of `, # { } :`, step over both bytes without testing either as an end byte. Otherwise decrement depth at a raw `}`, then return the current byte if it belongs to `endBytes` and depth is zero. Return absent at NUL. This counts nested `#{...}`, does nothing special for raw `{`, and can go negative on a bare `}`. A bare `}` can return the depth to zero and itself be the match. Backslashes, quoted strings, jobs and styles do not introduce quoting regions in this helper. Calls within expansion use `format_skip1` with a timer check at entry and every 10,000 iterations. The exported `format_skip` uses the same algorithm without a timer. (`format.c:4827–4863`, `format.c:6798–6802`, `format.c:4829–4855`.)

**Limits and flags.** A null/empty input or timer failure at entry returns empty. Otherwise a depth of 100 returns empty and logs `reached loop limit (100)`. At an accepted entry increment depth and normally decrement at the scan's exit. Copied state preserves origin, depth and calendar cache, and ORs the requested flags. Sibling scans do not consume one another's depth. The exception is failed `strftime` in a time-enabled entry, which returns after incrementing and leaves the increment in the particular state being used. (`format.c:136–151`, `format.c:313–324`, `format.c:6717–6741`, `format.c:6882–6887`.)

The elapsed check is unsigned millisecond subtraction and passes only when below 100. The timer prefers monotonic time, falling back to realtime. A failed check logs `reached time limit (<elapsed>)`. In addition to expansion entry and `skip`, `unescape` and `strip` sample every 10,000 iterations and return empty on failure. A failed skip yields its usual absent result, so its caller may stop with a prefix, consider a separator missing, or clear a style bound. The plain byte-copy loop, raw parenthesis loop, width/trim, regular expressions and other library calls have no per-byte elapsed check here. The limit is sampled, so it is possible to finish an invocation after 100 ms. (`format.c:137–143`, `tmux.c:288–300`, `format.c:4748–4855`, `format.c:6747–6769`, `format.c:6614–6675`.)

In a time-enabled entry containing `%`, first run `strftime` on the **entire input** into an 8192-byte buffer. Populate the state cache with `time(NULL)` and `localtime_r` when cached time equals zero. The latter return is unchecked here. A zero `strftime` return logs `format is too long` and returns empty. Scan the produced string, including any new hashes. Ordinary lookup output avoids this pass unless an explicit rescan reaches it. Raw time expansions reached recursively can apply `strftime` again. (`format.c:491–495`, `format.c:6717–6741`, `format.c:6585–6612`.)

| Flag | Effect |
| --- | --- |
| Tree `FORMAT_NONE`, `FORMAT_LAST` | Zero is the no-flags value. `FORMAT_LAST` is defined as `0x10` and has no engine read. (`tmux.h:2679–2686`, `format.c:4282–4301`, `format.c:6894–6913`.) |
| Tree `FORMAT_STATUS` `0x1` | Mark job for status updates and permit an animation cycle. (`format.c:453–457`, `format.c:5974–6005`.) |
| Tree `FORMAT_FORCE` `0x2` | Force job restart on an otherwise identical expanded command. (`format.c:428–449`.) |
| Tree `FORMAT_NOJOBS` `0x4` | Complete job constructs substitute empty. (`format.c:6773–6783`.) |
| Tree `FORMAT_VERBOSE` `0x8` | Enable engine logging even with debug logging level zero. With an item, send a separate command-queue print line for each log, starting with hash and up to ten indentation spaces from depth. Debug logs include the function name. These diagnostics are separate from the expansion bytes. (`format.c:281–311`.) |
| Tags `FORMAT_PANE`, `FORMAT_WINDOW` | High bits `0x80000000` and `0x40000000` ORed with ids for loop jobs. Tags partition job identities. (`tmux.h:2684–2686`, `format.c:77–85`, `format.c:5389`, `format.c:5468`.) |
| State `FORMAT_EXPAND_TIME` `0x1`, `FORMAT_EXPAND_NOJOBS` `0x2`, `FORMAT_EXPAND_NOCYCLE` `0x4` | Enable the time prepass, suppress nested jobs, and suppress cycles respectively. Job command and output expansions set the latter two and clear the former. `T` sets the former on a state copy. (`format.c:148–151`, `format.c:424–428`, `format.c:453–457`, `format.c:5982–5989`, `format.c:6601–6612`, `format.c:6728–6741`, `format.c:6776–6783`.) |

## Modifier parsing

Given the copied body, try a prefix of modifiers ending at an unconsumed `:`. On success the body becomes the suffix after that colon. If parsing stops anywhere else, discard the modifier list and use the entire original body. An initial colon can therefore introduce zero modifiers. A single `;` can be skipped at the start of each parser pass, even at the beginning. A second adjacent `;` encountered in that pass is not skipped. Modifier argument expansions can already have happened when the prefix is discarded. (`format.c:4937–5048`, `format.c:6047–6059`.)

1. First recognize a one-byte name from `labdnwETSWPOVL!<>A` when immediately followed by `;` or `:`. Then recognize `|| && !! != == <= >=` with the same requirement after the second byte. Then try a one-byte name from `ImCLNPSOVst=pReqWcA`. If followed immediately by `;` or `:`, it has no arguments. Any other name stops the parse. (`format.c:4900–4905`, `format.c:4957–4998`.)
2. For that last group with arguments, inspect the next byte. If libc `ispunct` is false or the byte is `-`, take one unwrapped argument from that byte through the next `skip` match for `:;`, exclusive. No such match stops the parse. If the byte is punctuation other than `-`, use it as a wrapper and argument separator. The initial wrapper is consumed. Scan each argument with `skip` for any of the wrapper, `;` or `:`. Continue from a wrapper found between fields, or end the modifier at a found `;` or `:`. A wrapper directly followed by `;` or `:` is consumed as a closing wrapper without adding an empty argument. The final wrapper is optional. Adjacent wrappers can form an empty field before another wrapper or field. A failed argument scan leaves the cursor at the last wrapper being examined and records the arguments gathered so far, then the outer parser tries to continue from there. `/` is conventional. A comma or another punctuation byte can be the wrapper. There is no general backslash escape for it. Only `skip`'s hash escapes and nested braces affect delimiter recognition. (`format.c:4988–5047`, `format.c:4829–4855`.)
3. For each captured field, run `format_unescape` and then expand the result immediately, left to right, with the current state. `unescape` tracks signed brace depth, incrementing at `#{`, decrementing for each raw `}` it visits. At depth zero, a hash followed within the slice by `, # { } :` emits its follower and consumes both. The preceding increment means an encountered `#{` itself survives. At nonzero depth it copies one byte at a time, so even a `}` after a hash can alter depth. Final hash in the slice survives this helper and can then be lost in expansion. The `l` operation calls the same helper but stops before that extra expansion. (`format.c:4766–4796`, `format.c:5002–5038`, `format.c:6335–6340`.)
4. `format_strip` is separate and is used on the already expanded custom time pattern. It tracks the same signed depth, but at a hash followed by a member of `, # { } :`, it copies the hash only if depth is nonzero, and always lets the next byte be visited separately. C `strchr` also matches NUL here, so a final hash is dropped at depth zero. For example, at depth zero a run of hashes directly before a comma loses all those hashes. (`format.c:4798–4825`, `format.c:6149–6164`.)

Modifier parsing does not make lookup names dynamic. With no special base operation, a body containing the literal byte substring `#{` is expanded as a template in its own right, including if the apparent opener is escaped. Its output is the value. Otherwise the entire body is an exact lookup key. An unknown prefix or an invalid modifier list can thus still contain an inner template that expands. (`format.c:5041–5047`, `format.c:6581–6598`.)

## Lookup

`format_find` selects the first matching source in the following order. An entry that shadows a later source still shadows it when its conversion gives empty or missing. (`format.c:4624–4678`.)

1. Options, probing server globals, pane if present, window if present, global window, session if present, global session. Each probe uses `options_parse_get(..., only=0)`. It requires a nonempty input, accepts an optional suffix whose first `[` starts a nonempty key and whose first following `]` must be the last byte, and canonicalizes all-decimal keys to unpadded unsigned decimal within `UINT_MAX`. Other nonempty keys keep their bytes. On each tree try the exact option name, then its mapped old name, before advancing to the parent. No prefix abbreviation lookup. A matching option stops scope search even if the subkey is absent or the option is scalar. (`format.c:4624–4639`, `options.c:40–75`, `options.c:153–162`, `options.c:270–295`, `options.c:758–805`.)
2. The built-in table uses `bsearch` and `strcmp`. A known callback returning null ends lookup with a missing value. Built-in types are string and timeval, with only `tv_sec` read for the latter. `Table` here means the registry of callbacks, not a third expression value type. List-looking callback strings are ordinary text. (`format.c:4232–4248`, `format.c:4641–4649`, `format.c:4711–4714`.)
3. The tree's own exact-key entry. A nonzero stored time is a timestamp, an ordinary value is copied, a callback is evaluated lazily and its result is cached, coercing callback null to an empty *present* string. `format_add_tv` stores seconds with a null string and callback. Consequently an entry created with seconds zero goes down the string path and attempts `xstrdup(NULL)`. A zero built-in timestamp is a missing value without that tree-entry path. (`format.c:214–219`, `format.c:4382–4454`, `format.c:4650–4664`, `format.c:4681–4714`, `xmalloc.c:86–94`.)
4. Unless `t` was requested, the session environment, then global environment only if there was no session entry. A removed session entry shadows the global one. Hidden entries with a value can be read, and the contextual/issuing client environment is not part of ordinary lookup. (`format.c:4666–4678`, `environ.c:100–108`, `format.c:6318–6324`.)

Option text conversion uses `numeric=1` in lookup and `numeric=0` in `O`. A string or user option supplies its bytes. Number is signed decimal, key uses `key_string_lookup_key(code, 0)`, colour `colour_tostring`, flag signed decimal in lookup or `on`/`off` in `O`, choice its choice label, command `cmd_list_print(..., 0)`. Treat the existing option printers as the primitives for these conversions. A whole array is the element strings joined by single spaces in array order, empty when there are no elements. Numeric keys sort before others, numerically, and the rest by `strcmp`. An indexed miss is empty, no fallback. A scalar ignores a valid subkey. (`format.c:4635–4638`, `format.c:5510–5513`, `format.c:5561–5564`, `options.c:78–99`, `options.c:126–142`, `options.c:187–222`, `options.c:719–756`.)

After selection, with `t` set, take the nonzero typed time or parse text as decimal in `0..INT64_MAX`. Zero, malformed text or absence gives missing. `t` returns directly after date conversion, bypassing the path and quote modifiers. Without `t`, nonzero time is signed decimal seconds and missing stays missing. For a present value, apply the selected flags in this order `basename → dirname → default shell escape → single-quote shell escape → hash doubling → argument escape`. This happens only where `format_find` is called, including the first lookup of a conditional condition. Normal replacement maps a missing value to empty. Keep `Option` until after the condition's fallback decision. (`format.c:4680–4745`, `format.c:6523–6547`, `format.c:6585–6598`.)

For every bounded integer conversion below, use `strtonum` semantics. On the bundled path this is `strtoll` base ten, which accepts initial whitespace and a sign, requires some digits and end-of-string after them and checks overflow and the inclusive bounds. Numeric parsing in `e` follows a different rule. (`compat/strtonum.c:30–66`, `format.c:5879–5894`.)

## Evaluation and modifier precedence

Parse and expand every modifier's arguments before choosing a base operation. The modifier list fills bits and slots. Bits accumulate. The last comparison (including `m`), n-ary boolean operator, and `C` wins its respective slot. The last valid-arity `e` wins. Substitutions with at least two arguments accumulate in textual order. Each argument-bearing `=` or `p` resets its width even on bad numbers. A supplied `=` marker replaces the old one and an omitted marker leaves it in place. Animation step and custom time template also persist when omitted. `S W P L` share a single sort record, and `O V` share a flag string, updated by occurrences with exactly one argument. The sort record is global and a nested replacement during argument expansion resets it, even if the nested modifier prefix is discarded. (`format.c:6034–6067`, `format.c:6071–6294`, `format.c:5008–5039`.)

Use the first applicable base operation in this order. `I` with a recognized flag, `A`, `l`, `a`, `c`, `S`, `W`, `P`, `L`, `O`, `V`, window `N`, session `N`, `C`, `R`, `!`, `!!`, the selected `||`/`&&`, the selected comparison, a body beginning with `?`, `e`, then lookup or inner-template expansion. A valid branch yielding empty goes on to the postprocessing below. The hard failures are missing session for window `N` or `W`, missing window for `P` and missing comma for a comparison or `R`. They stop this invocation's scan at its prefix. An arithmetic error produces an empty value and continues. (`format.c:6296–6505`, `format.c:6505–6599`, `format.c:6690–6703`, `format.c:6804–6808`.)

### Splitting and Boolean operations

`format_choose` splits at the first `skip`-visible comma, requiring it and allowing either side empty. The right side is the entire remaining suffix, including any other commas. When expansion is requested it expands left and then right. `format_true` is false for absent, empty or exactly the byte `0`. Anything else, including `00` and a space, is true. (`format.c:4865–4898`.)

| Form | Arguments and result |
| --- | --- |
| `== != < > <= >=` | No modifier arguments. Split and expand both operands, compare with `strcmp` (unsigned byte lexicographic order), and emit `1` or `0`. A missing separator is a hard failure. (`format.c:4966–4985`, `format.c:6460–6504`.) |
| `! !!` | No modifier arguments. Expand the entire body, test truth, invert only for `!` and emit `1` or `0`. An empty body gives `1` for `!` and `0` for `!!`. (`format.c:4966–4985`, `format.c:5158–5172`, `format.c:6450–6453`.) |
| `\|\| &&` | No modifier arguments. Split the body repeatedly on visible commas, expand operands as reached and stop at the first true for OR or false for AND. At least one operand is visited, even for an empty body. A leading, doubled or trailing visible comma can supply an empty operand. With no separator this is unary truth conversion. Emit `1` or `0`. (`format.c:4974–4985`, `format.c:5174–5210`, `format.c:6454–6459`.) |
| `?cond,yes,elif,yes2,...,else` | `?` is a body prefix, not a modifier name. Read successive condition/value pairs and optionally an unpaired final default. The test first uses the **raw** condition as a lookup key with lookup modifiers. If missing, expand the condition and treat an unchanged result as false. Test a present or changed result with `format_true`. Expand only the selected value or final default. If a condition is false and its value has no following separator, return empty. With no first separator the entire suffix after `?` is the default and is expanded. A literal `1` with no entry by that name is false. `#{l:1}` is a condition that expands to true, and `#{l:0}` is false with an ordinary missing raw condition key. (`format.c:4937–5048`, `format.c:6505–6580`.) |

### Match, search, substitute and arithmetic

- **`m[flags]:pattern,text`.** One flag field is used, default empty. Split and expand the body with `format_choose`. With neither `p` nor `z`, no `r` means whole-string libc `fnmatch` with zero flags, plus `FNM_CASEFOLD` for `i`. `r` selects POSIX extended regex with `REG_NOSUB`, plus `REG_ICASE` for `i`. A regex can match a substring unless anchored. Compile/exec errors and nonmatches produce `0`. Success gives `1`. With `p` use fuzzy positions, else with `z` use fuzzy Boolean. These modes use their own smart-case logic irrespective of `i/r`. Missing comma is a hard failure. Extra fields and unknown flags are ignored. (`format.c:5091–5123`, `format.c:6460–6504`.)
- **`C[flags]:term`.** Expand the whole body, first argument independently enables case-insensitivity with `i` and regex with `r`. With no pane return `0`. Otherwise use the pane's base screen and visible rows from top to bottom. The row string is `grid_view_string_cells`, without style output, with trailing `isspace` bytes stripped. In glob mode match `*term*` without quoting term bytes and use `FNM_CASEFOLD` for `i`. Regex mode uses `REG_EXTENDED` and optionally `REG_ICASE`. A bad regex or no hit gives `0`, otherwise give the decimal one-based row of the first hit. An empty glob term can match the first row. (`format.c:5141–5156`, `format.c:6416–6426`, `window.c:2122–2168`, `grid-view.c:229`.)
- For both glob paths, the compatibility header uses `FNM_IGNORECASE` when `FNM_CASEFOLD` is missing and the former exists. If neither is defined, `FNM_CASEFOLD` is zero and `i` has no glob effect. (`compat.h:217–223`.)
- **`s/pattern/replacement/[flags]:body`.** Accept two or more fields, ignore fewer. The third field's `i` enables `REG_ICASE` and extra fields are ignored. Apply in encounter order **after** rescan. The previously expanded first two fields are each expanded again, in order, using the current expansion state. Use extended regex and preserve the input on compilation error. Empty text or pattern is an identity. (`format.c:6074–6079`, `format.c:5125–5139`, `format.c:6614–6624`, `regsub.c:62–79`.)
- Substitution details. Exec each search on the suffix starting at byte offset `start`, with ten match slots and zero exec flags. Initially `start=last=0`. On no match copy the suffix from `start` to end and stop. On a hit first copy the gap from `last` to match start. A pattern whose first byte is `^` replaces just the first hit and appends the suffix after it. Otherwise emit the replacement and set `last=start=matchEnd` if the previous iteration skipped an empty hit, this hit starts later than `last`, or the hit is nonempty. Clear the skip flag. For the other case, set `last=matchEnd` and `start=matchEnd+1` and set the skip flag. Stop when `start` has passed the byte length. This is the actual zero-length match rule, including the use of `start` rather than `last` for the no-match tail. In replacement, a backslash with a following byte consumes the slash. A following ASCII digit inserts the corresponding capture if nonempty (digit 0 is the whole match), otherwise emits the digit itself. A following nondigit is emitted literally, a terminal backslash is literal, and `&` has no special role. (`regsub.c:26–59`, `regsub.c:77–125`.)
- **`e/operator/[flags]/[precision]:left,right`.** One to three fields establish the arithmetic slot. Other arities leave it as it was. Operators are `+ - * / % m == != > >= < <=`, where `m` and `%` both mean `fmod`. Invalid operator or precision, missing comma and incomplete numeric conversion give empty. `f` anywhere in the second field enables floating mode and sets the default precision to two. The default otherwise is zero. The supplied precision is a bounded decimal `-100..100`, stored in an unsigned int and passed as the dynamic `%.*f` precision. On the usual C ABI a negative value acts as omitted precision (six), including in integer mode. Extra commas belong to the right operand. (`format.c:97–98`, `format.c:6110–6114`, `format.c:5807–5877`, `format.c:5933–5946`, `format.c:6581–6585`.)
- Arithmetic uses `strtod` for both expanded operands and checks only that the end pointer points at NUL. An empty operand is accepted as zero, and whitespace-only and trailing whitespace fail. There is no `errno`, division-by-zero, NaN or infinity check. Without `f`, cast operands to `long long` then back to double before applying even the comparison operators. Arithmetic is still double. Comparisons give a double 0 or 1. Equality uses `fabs(left-right) < 1e-9` and inequality `> 1e-9`, so they need not be complements. For output, with `f` use the double result, otherwise cast it to `long long` and then double, then format with `%.*f`. This truncates finite representable integer-mode fractions toward zero before printing. Treat out-of-range or nonfinite float-to-integer casts as outside defined behavior. Floating division/remainder special values, rounding, accepted number spellings and output need the build's runtime semantics. (`format.c:5879–5937`.)

### Fuzzy modes of `m`

`format_match_fuzzy` sets the viewport to `max(1, format_width(text))`. A missing mask gives `0` in `z` and empty in `p`. A present mask gives `1` in `z` and a comma-separated list of set zero-based display columns in increasing order in `p`. A present empty mask also prints empty positions. The following defines that mask, with `style_parse` and the UTF-8 decoder as primitives. (`format.c:5050–5089`, `fuzzy.c:534–561`.)

1. Scan the **expanded text** into glyphs with current alignment initially left. Apply the hash parity rule used by `format_width`, emitting the displayed number of hashes, plus a literal bracket on even runs before `[`. Odd runs before a bracket consume the style, ending text scan if it has no closer. A successful `style_parse` updates current alignment, mapping default to left. Skip raw nonprintable single bytes, treat a failed UTF-8 decode as one raw byte before this filter, and keep decoded multibyte glyphs. Record each retained glyph's byte sequence, width and offset in its alignment, keeping the glyphs in original scan order for matching. (`fuzzy.c:108–229`.)
2. Empty or all-space/pipe query matches with no bits set. Otherwise split groups on raw `|` and terms on ASCII spaces. Skip spaces and empty pipe groups. A group needs at least one term, all positive terms must match and all inverted terms must fail. Strip an optional leading `!`, then leading single quote for exact or leading `^` for exact prefix, then trailing `$` for exact suffix. Empty terms after stripping fail the group. Inverse terms always use exact matching. Both anchors together require a whole-text exact match. Unadorned positive terms match a subsequence. ASCII case folds unless an uppercase ASCII byte occurs anywhere in the query. Other code points compare their decoded bytes exactly. (`fuzzy.c:92–106`, `fuzzy.c:382–406`, `fuzzy.c:435–525`, `fuzzy.c:551–609`.)
3. For a subsequence, greedily choose the first forward ending position, then backtrack greedily from that end to compact the span. Score `12` at position zero, otherwise `8` if preceded by one of space, hyphen, underscore, slash, period, colon, minus `min(first,10)`. For subsequent positions add `6` when contiguous, otherwise `8` if preceded by a boundary. Subtract span length minus number of matches. For an exact match with length `k`, score `1000+6k`, plus `200` for prefix and `100` for suffix, plus `12` at position zero or `8` after a boundary, minus `min(start,10)`. For an unanchored exact match also subtract the remaining glyph count after the match. Use the highest exact score, retaining the earliest on a tie. For each matching group sum its positive term scores and union their marked glyphs. Inverse terms add no score or bits. Choose the highest-scoring successful group, retaining the first on a tie. (`fuzzy.c:53–61`, `fuzzy.c:81–90`, `fuzzy.c:264–433`, `fuzzy.c:475–497`, `fuzzy.c:583–609`.)
4. Let `W` be viewport width and `wl,wc,wr,wa` the alignment widths for left, centre, right, absolute-centre. While left + centre + right exceeds `W`, decrement centre if positive, else right if positive, else left. Cap absolute-centre at `W`. Their destination starts are `0`, `wl + ((W-wr)-wl)/2 - wc/2`, `W-wr`, `(W-wa)/2` respectively, with integer division. Source starts are `0`, `originalCentre/2-wc/2`, `originalRight-wr`, `0` respectively. For a marked glyph whose starting offset is within its retained source interval, set all its width's columns starting at its destination offset, clipped to the viewport. A wide glyph whose start was clipped contributes no bits. No separate highlight data is returned. (`fuzzy.c:231–245`, `fuzzy.c:612–665`.)

For a model that takes only the alignment projection of `style_parse`, tokenize on space, comma and LF, rejecting tokens over 255 bytes. The style augments the preceding state. `align=left/centre/right/absolute-centre` selects one of the four values, `noalign` resets alignment, and `default` resets cell fields and link while preserving alignment. The names are case-insensitive. Any other token still has to pass the style parser. One bad token restores the original style and prevents the alignment update for that whole directive. Treat validation of other directives, colours and attributes as given from the pin's style parser. Fuzzy scanning does not implement the draw effects of `ignore`, lists, padding or width directives. (`style.c:63–125`, `style.c:126–209`, `style.c:210–298`, `fuzzy.c:160–227`.)

### Remaining bases and lookup modifiers

| Form | Arguments and result |
| --- | --- |
| `l:body` | Return the body's `format_unescape` result. Preserve inner brace syntax and do not evaluate it at this stage. (`format.c:4766–4796`, `format.c:6335–6340`.) |
| `a:body` | Expand body, parse decimal 32 through 126 inclusive, give that single ASCII byte. Bad input gives empty. (`format.c:6118–6120`, `format.c:6342–6352`.) |
| `c[flags]:body` | Expand body and parse a colour. Without an `f` or `b` flag, use `colour_force_rgb` and print six lower-case hex digits without `#`. Failure gives empty. An `f` requests foreground SGR, `b` requests background and wins if both are present. In SGR mode case-insensitive `none` gives `ESC[0m`, invalid colour and absent escape give empty. Only the first argument contributes flags. (`format.c:6124–6132`, `format.c:6354–6381`, `colour.c:187–200`, `colour.c:293–343`.) |
| `I[flags]:body` | First flag field enables raw-key client terminal capability `c`, terminal feature `f` and client environment `e`. Without a recognized flag selection falls through normally. With one selected, a missing contextual client, null terminal or unattached flags gives empty. Otherwise the three tests run in that order and the last selected result wins. Capability and feature give `1`/`0`, environment gives entry bytes or empty. Key is not expanded. Capability and feature names are exact, and feature `utf8` tests the terminal client's UTF-8 flag. (`format.c:6139–6148`, `format.c:6296–6326`, `tty-term.c:801–818`, `tty-features.c:488–509`, `tmux.h:2318`.) |
| `A[count]:frames` | One optional decimal step in `1..100`, default one and invalid resets to one. In status mode unless `NOCYCLE` is set, a nonempty raw body is split on **every** comma, including escaped and nested commas, with empty frames allowed. Return frame `(start_ms/(count*100)) % frame_count` without expansion or unescaping. With multiple frames and a job client, arm a 100 ms timer if none pending, for a status redraw unless a message or prompt is active. Disabled or empty frames give empty. (`format.c:145–146`, `format.c:6098–6106`, `format.c:5949–6015`, `format.c:6328–6333`.) |
| `N[flags]:body` | No arguments or `w` in the first field selects window lookup, else `s` selects session lookup, else no effect. Window wins if across multiple occurrences both are set. Expand body to an exact name. Window checks each link in the current session, with no session a hard failure. Session checks every session. Return `1`/`0`. (`format.c:6183–6189`, `format.c:6408–6415`, `format.c:5212–5228`, `format.c:5293–5315`.) |
| `R:piece,count` | Modifier fields are unused. Split and expand both operands. Missing comma is a hard failure. Count is decimal `1..10000` and product of count and piece's byte length must be at most 65536. Invalid count or excess size gives empty. Otherwise concatenate count copies, including an empty result for an empty piece. (`format.c:91–95`, `format.c:6278–6280`, `format.c:6427–6449`.) |
| `b d` | Argumentless. Select libc `basename` and/or `dirname` from `libgen.h` for looked-up values, including decimal typed times unless `t` is set. If both, apply basename first whatever the modifier order. The POSIX path behavior strips trailing slashes, keeps the last component for basename and its containing path for dirname. Empty input gives `.` for both, and an ordinary relative single component has dirname `.`. All-slash/root cases use the build's `libgen` behavior, including the permitted special handling of `//`. Lookup absence bypasses both. (`format.c:22–26`, `format.c:4966–4972`, `format.c:6121–6135`, `format.c:4711–4724`.) |
| `q[flags]` | No field selects `format_quote_shell`. In a first field, `s` wins, then either `e` or `h`, then `a`, else no effect. These select single-quote shell escape, hash doubling and tmux argument escaping respectively. Multiple `q` occurrences can select multiple escapes, run in the fixed lookup order. (`format.c:6166–6176`, `format.c:4725–4744`.) |
| `t[flags]` | Select time conversion during lookup. Each occurrence tests first field for `p`, then `r`, then `d`, then `f` with a second field. The first three set pretty, relative and difference bits. The last sets the custom template after `format_strip`. Unknown flags or `f` without a second field leave plain conversion. Multiple occurrences can accumulate bits, and execution then prefers `r` over `d` over `p` over custom/default. Extra fields are ignored. (`format.c:6149–6165`, `format.c:4680–4708`.) |

Colour input parsing recognizes `#` plus exactly six hexadecimal digits, case-insensitive `colour`/`color` plus decimal 0–255, `default`/`terminal`, theme names, basic and bright names or their exact numbers, then the case-insensitive named-colour table. A `grey` or `gray` prefix is handled first in that last path. Unsuffixed it gives `bebebe`. With a suffix it requires a decimal in `0..100` and uses the C-rounded `2.55*n` for all three channels, giving failure if conversion fails. The forced RGB conversion uses the 256-colour table for palette codes and the corresponding base 0–15 entries for basic/bright colours. Default, terminal and theme slots have no forced RGB output. (`colour.c:187–200`, `colour.c:385–535`, `colour.c:564–571`, `colour.c:1151–1172`.)

For SGR, resolve theme slots from the contextual client's theme colours when present, else use the terminal palette fallback. Let `o` be 30 for foreground, 40 for background. Output `ESC[om` with `o+9` for default/terminal, `ESC[(o+8);2;r;g;bm` for RGB, `ESC[(o+8);5;nm` for 256-colour, `ESC[(o+n)m` for basic code and `ESC[(o+n-30)m` for bright code `n`. The pin's apparent RGB and 256 downgrade tests each bitwise-AND **different** terminal-flag and colour-flag bit positions. Both tests are therefore zero with these masks, including on a terminal lacking RGB/256 support. (`colour.c:29–106`, `colour.c:293–343`, `tmux.h:745–746`, `tmux.h:1735–1739`.)

### Quote and time functions

- `format_quote_shell` prepends a backslash to each of `| & ; < > ( ) { } $`, backtick, backslash, both quote bytes, `* ? [ #`, space, `= %`, LF and tab. Every other byte, including `]`, is copied. Empty stays empty. `format_quote_shell_single` wraps the whole value in single quotes and rewrites each embedded single quote as four bytes `'\''`. Empty becomes `''`. `format_quote_style` doubles every hash unconditionally. (`format.c:4456–4511`.)
- `args_escape` returns `''` for empty. Choose double quotes if any of space, hash, single quote, semicolon, dollar, either brace or percent occurs. Else choose single quotes if a double quote occurs. If the value is a single non-space byte and quoting was selected or it equals tilde, return backslash and the byte directly. Otherwise use `utf8_stravis` with `VIS_OCTAL|VIS_CSTYLE|VIS_TAB|VIS_NL`, adding `VIS_DQ` for double quotes. Wrap according to the selected quotes. Prefix an escaped string starting in tilde with backslash if unquoted or double-quoted. (`arguments.c:604–649`.)
- That visual escape copies accepted multibyte UTF-8 as-is and, on decode failure, retries from the original byte. In double-quoted mode dollar bytes are emitted directly, with a preceding slash when followed by an alphabetic byte, underscore or opening brace. Other bytes use `vis` with next-byte context. The bundled `vis` emits visible ASCII and space, escaping backslash and double quote in its double-quoted mode. Controls with C escapes use `\n \r \b \a \v \t \f`, other non-visible bytes use three-digit octal with a backslash. Use the build's `vis` if supplied by libc. (`utf8.c:755–809`, `compat/vis.c:40–118`.)
- Default `t` calls `ctime_r` and cuts at the first LF, with failure missing. Custom `t` calls `localtime_r` (failure missing), then `strftime` into a 512-byte stack buffer. It ignores the `strftime` result and duplicates the buffer. Failed custom formatting therefore has no portable defined output contract from this pin. It is different from the checked 8192-byte time prepass. (`format.c:4696–4708`, `format.c:6728–6741`.)
- `format_pretty_time(t, seconds)` samples wall time and clamps it up to `t`. If either local-time conversion fails give empty. For age <24 hours return `%H:%M` (with seconds flag `%H:%M:%S`, though `t` passes false). Otherwise, if same calendar month and year or age <28 days, return `%a%d`. Otherwise, if earlier month of the same year or strictly later month of the previous year, return `%d%b`. Otherwise `%h%y`. Its nine-byte buffer and unchecked `strftime` result constrain portability with longer localized abbreviations. (`format.c:4513–4555`, `format.c:4694–4695`.)
- `format_relative_time` returns missing for a future timestamp, `0s` at equality, otherwise splits elapsed seconds into unsigned days, hours, minutes, seconds. Print the largest nonzero unit and the immediately smaller unit only if nonzero. Thus one day and two minutes prints `1d` and 61 seconds prints `1m1s`. For less than one minute print seconds. `format_time_difference` prints the signed decimal difference of wall time and timestamp as C `long`, including negative values if representable. (`format.c:4557–4606`.)

## Loops, scope and ordering

Each loop builds an output by concatenating the bytes returned for each item, with no implicit separator. Each iteration gets a fresh tree with the original command item and flags, default context and the listed local entries. It does not copy arbitrary entries from the outer tree, although item formats can recur via creation and the pane's mode can add entries during defaults. Use a copied expansion state with the new tree each time. `loop_index` is the zero-based index in the actual enumeration, `loop_last_flag` is `1` on the last iteration and `0` otherwise. A result with no items is empty. `S W P` split the raw body with `format_choose(..., expand=0)` into normal and active templates, falling back to the entire body for all items when no separator is found. Expand just the chosen template in each iteration. `L O V` use the whole body as the template. (`format.c:4250–4301`, `format.c:4865–4889`, `format.c:5246–5290`, `format.c:5371–5427`, `format.c:5451–5492`, `format.c:5495–5600`, `format.c:5684–5804`.)

| Form | Domain, flags and iteration context |
| --- | --- |
| `S[flags]` | All sessions. First flag field selects `i` ascending session id (default), else `n` name, else `t` newest activity first. `r` independently reverses. Use the active template only for the session id attached to the outer **contextual** client. Default the child with that client, the iterated session, and inferred current link and active pane. Child tag zero. (`format.c:5230–5291`, `format.c:6190–6209`, `format.c:7015–7029`, `sort.c:152–203`, `sort.c:478–499`.) |
| `W[flags]` | Links in the current session, hard failure without session. `i` or default preserves link order (ascending link index), else `n` name, else `t` newest activity first. `r` reverses. The active template is for the session's current link. Child gets the outer contextual client, original session, iterated link, inferred active pane, with tag `FORMAT_WINDOW \| windowId`. See neighbour entries below. (`format.c:5348–5428`, `format.c:6210–6229`, `format.c:7015–7029`, `window.c:198–202`, `sort.c:251–306`, `sort.c:611–633`.) |
| `P[flags]` | All panes in the window's pane list, hard failure without window. First argument chooses `i` ascending pane index, else `z` ascending z index, else ascending pane id (creation order), including no argument. `r` reverses. Index is pane-base-index plus position in the pane list. Z index is the count of preceding floating panes in the z list, plus one for a nonfloating pane. Use the active template for the window's active pane. Child gets outer contextual client, session and link plus the iterated pane, with tag `FORMAT_PANE \| paneId`. (`format.c:5430–5493`, `format.c:6230–6247`, `sort.c:205–249`, `sort.c:561–583`, `window.c:1275–1310`.) |
| `L[flags]` | Clients in server queue order filtered to `CLIENT_ATTACHED` and lacking `CLIENT_UNATTACHEDFLAGS`. `i` or default preserves that order, else `n` name, else `t` newest activity first. `r` reverses. No active split. Child uses the iterated client both as the job client and contextual client, tag zero, and passes the outer session, link and pane through defaults. If the outer session is absent, the iterated client's session can supply it. (`format.c:5760–5804`, `format.c:6258–6277`, `format.c:7015–7029`, `sort.c:105–150`, `sort.c:450–476`, `tmux.h:2318–2321`.) |

Sort-by-name uses bytewise `strcmp`, ties in comparator sorts fall back to name (pane screen title for panes), and reverse negates the comparator with its tie-break. Exact comparator ties have the build's `qsort` ordering. `SORT_ORDER` skips sorting and `r` reverses the existing list. `S W P L` only inspect the first argument. Unrecognized flags do not reject the modifier. The names in the table assume that loop supplies the sort record. When chained, the last of these modifiers fills the record, even when an earlier-precedence loop supplies the actual domain. The shared comparator then implements that criterion for the selected domain or falls back to its name/title on a criterion it does not handle. In particular a cross-loop `P` can select creation order for a session, window or client loop, ascending timestamp with a name tie-break. A cross-loop `S` can select true link index for windows; clients' `SORT_INDEX` case falls through to client name. Pane activity order in this cross-loop case is ascending `active_point`. (`format.c:6043–6052`, `format.c:6190–6277`, `format.c:6383–6399`, `sort.c:38–61`, `sort.c:105–306`.)

For `W`, `window_after_active` and `window_before_active` test whether the immediately preceding or following item in the current enumeration is the session's current link. When a neighbour exists, set `next_window_index` or `prev_window_index` to its link index and `next_window_active` or `prev_window_active` to its current-window Boolean. For each direct user option of that neighbour's window tree, add `next_@name` or `prev_@name` with the option's text (numeric mode). No placeholder variables are set for an absent neighbour. (`format.c:5317–5346`, `format.c:5380–5408`, `options.c:258–267`.)

**`O[flags]`.** Empty flags default to `s`. If `v` is present choose the server global option tree. Otherwise `g` requests global and scope precedence is `w` window, `s` session, `p` pane. Global pane is invalid, `g` without a scope selects global session, and otherwise no matching scope or missing object gives empty. Enumerate only directly owned options by exact-name order. For a nonempty array emit one iteration per ordered item. For an empty array or a scalar emit one iteration. Child tag zero, contextual tuple retained. (`format.c:6248–6252`, `format.c:5495–5599`, `format.c:5601–5682`, `options.c:78–99`, `options.c:147–151`, `options.c:258–267`.)

- Set `option_name`, `option_value` (numeric flag mode off), `option_is_array`, `option_is_hook` (metadata marks hook), `option_is_user` (no table entry) and `option_array_count` (zero for scalar and empty array). (`format.c:5502–5526`, `format.c:5552–5583`.)
- For an array item, `option_array_key` and `option_array_index` are both the stored key string. `option_array_first` and `option_array_last` test position within its array. A scalar or empty array has both key strings empty and both flags equal to `option_is_array`. The index counts flattened emitted rows. Last is last option, and for an array item also last item. (`format.c:5515–5532`, `format.c:5566–5589`, `format.c:5648–5674`.)

**`V[flags]`.** The flag string must be exactly empty/`s` for session, `g` for global, or `c` for **job client** environment. Missing scope or any other flag string gives empty. Iterate directly owned entries in name order, including hidden and removed entries, with child tag zero and contextual tuple retained. Set `environ_name`, `environ_value` (empty when removed), `environ_hidden` and `environ_removed` along with the loop fields. (`format.c:6253–6257`, `format.c:5684–5758`, `environ.c:32–40`, `environ.c:72–81`.)

Reentrant loops require care. Each of the four sort getters used here returns a function-static array. An inner loop of the same kind can overwrite its outer enumeration, even with no server mutation. The outer loop retains its original size and reads later elements and neighbour fields from that same array. If an inner loop reallocates it, the original pointer can be invalid. For a pure model, either carry these lists as shared scratch with a generation check, or declare reached same-kind reentry outside the first model. A snapshot of each loop at its start is a useful restriction with that exclusion. (`format.c:5255–5278`, `format.c:5380–5416`, `format.c:5460–5481`, `format.c:5779–5795`, `sort.c:450–499`, `sort.c:561–583`, `sort.c:611–633`.)

## Postprocessing, style and text widths

Apply the following stages in this exact order even when the modifiers were written in another order. These stages run on every successful base operation, including an empty result. (`format.c:6601–6688`.)

1. `E` expands the value with the same state, inheriting time mode if already set. Otherwise `T` expands using a state copy with the time flag set. If both are present only the `E` path runs. A looked-up value by itself does not expand again. (`format.c:6177–6182`, `format.c:6601–6612`.)
2. Apply all accepted `s` operations in textual order with the extra pattern and replacement expansions specified above. (`format.c:6074–6079`, `format.c:6614–6624`.)
3. `=width` or `=/width/marker/` takes the first field as a signed decimal in `-10000..10000`. Omitted, bad or zero width leaves truncation inactive, subject to earlier occurrences. Positive calls `format_trim_left` and keeps a prefix. Negative calls `format_trim_right` and keeps a suffix. If the returned bytes differ from the original, append the marker after a positive trim or prepend it after a negative one. The marker was expanded as an argument and does not reduce the content's width budget. `strcmp`, even on an equal-width rewrite, decides whether it is used. Extra fields are ignored. (`format.c:88–89`, `format.c:6080–6089`, `format.c:6626–6649`.)
4. `pwidth` takes its first field with the same bounds. Omitted, bad or zero has no padding effect, subject to earlier occurrences. Positive calls `utf8_padcstr`, appending spaces until the width, while negative calls `utf8_rpadcstr`, prepending spaces. The function names' comments do not determine the side. Both use `utf8_cstrwidth` on raw bytes, so style syntax and hash escapes count here. Already wide-enough strings are unchanged. (`format.c:88–89`, `format.c:6090–6097`, `format.c:6651–6662`, `utf8.c:962–1028`.)
5. `n` replaces the string with decimal `strlen` (byte count). Then `w` replaces with decimal `format_width`. With both, `w` measures the decimal byte count's text. Both are argumentless. (`format.c:4966–4972`, `format.c:6107–6109`, `format.c:6136–6138`, `format.c:6664–6676`.)

### Styles and glyphs

The expander copies a style opener, including every hash in the run before `[`, and uses the raw closing-bracket position to suppress just aliases. It still handles braces, jobs, hash pairs and escapes within the range, and a later opener can replace the bound. The closing bracket is otherwise ordinary text. For example, nested replacement output may itself contain a style even when there was no raw style in the caller. No `style_parse` is done by this scan. It is the separate renderer that interprets unescaped styles and removes or acts on the directives. Width and trim recognize style extent and parity without validating the style contents. (`format.c:6809–6877`, `format-draw.c:648–674`, `format-draw.c:757–835`, `format-draw.c:1109–1118`.)

For the width and trim helpers, `format_leading_hashes` takes a maximal run of `k` hashes. If the following byte is not `[`, the run occupies `ceil(k/2)` cells and the helper points after it. Before `[` the run contributes `floor(k/2)` cells. For even `k` the pointer is at the literal bracket. For odd `k` the pointer is at the final `#`, from which `format_skip(cp+2, "]")` finds the style's closer. A well-delimited style uses zero cells. The returned count can retain literal hashes plus an odd opener. (`format-draw.c:646–674`, `format-draw.c:1107–1118`.)

To decode a multibyte candidate, `utf8_open` accepts leads `C2..DF E0..EF F0..F4` for lengths two, three, four. `utf8_append` collects the requested bytes and flags noncontinuations, then validates conversion and obtains width. Conversion is `mbtowc` or configured utf8proc. Width first checks tmux's default and option-adjusted cache, then configured `utf8proc_wcwidth` or libc `wcwidth`. A negative libc width maps to zero for U+0080..U+009F and one otherwise. With no override the accepted width must be in `0..255`. This treats code points individually. Use the actual byte-decoder state on invalid UTF-8. The loops in these helpers advance to the first byte after a completed candidate (or its NUL boundary before completion). (`utf8.c:317–435`, `utf8.c:556–609`, `utf8.c:703–753`, `format-draw.c:1119–1128`.)

| Helper | Traversal and result |
| --- | --- |
| `format_width` | Sum hash-run contributions, skipping odd styles, and valid UTF-8 widths. Return **zero for the whole string** if an odd style has no closer. Printable ASCII `20..7E` is one cell and other noncandidate bytes zero. A failed/incomplete multibyte candidate is consumed with no width and without rewind. (`format-draw.c:1098–1131`.) |
| `format_trim_left(x,k)` | Starting with cell count zero, process while input remains and count < `k`. For a hash run contribute and keep at most the remaining cells, emitting one hash for original run length one, else two raw hashes per kept cell. Then copy any complete odd style verbatim even if the just-processed hash contribution exhausted the limit. Stop on an incomplete odd style, preserving the prefix so far. Copy a whole valid UTF-8 glyph only if its width fits, but add its width either way. Copy/count printable ASCII, drop other raw bytes. On a failed UTF-8 candidate resume just after its original lead, so interior bytes can be revisited. Limit zero gives empty. (`format-draw.c:1133–1196`.) |
| `format_trim_right(x,k)` | Compute `total=format_width(x)` first. If `total<=k`, return the original byte string. Else `skip=total-k`. Scan from the beginning using display width. Keep only the hash cells beyond the skipped prefix, one raw hash for original run length one, else two per kept cell. Copy complete odd styles at **every** position, including the skipped prefix. Stop on an incomplete odd style. Copy a valid multibyte glyph or printable ASCII only when its starting width is at least `skip`. A glyph crossing the cut is wholly dropped. Add width regardless, drop other raw bytes, and resume just after the lead on UTF-8 failure. (`format-draw.c:1198–1266`.) |
| `utf8_cstrwidth`, for padding | There is no special hash or style treatment. Sum accepted UTF-8 widths. On a failed candidate retry from its lead in the raw-byte path. Count one for raw `*s > 0x1f && *s != 0x7f`, using the build's C `char` signedness. This can count a raw high byte on an unsigned-char build. (`utf8.c:962–985`.) |

## Jobs and other external inputs

**`#(command)`.** For a balanced job with jobs enabled, the cache is global without a job client and otherwise per job client. The key is tag and the **raw** command body. Expand the body using a copied state with nested jobs and cycles disabled and time mode off. First use and a changed expanded command force a start, as does `FORMAT_FORCE`. Kill an in-flight job on force. Otherwise start only if no job runs and the last time field differs from the current wall-clock second. Update the last time and reset the updated flag on a start attempt. A failure to start records `<'raw' didn't start>`. An existing job older than one second with no output gets `<'raw' not ready>`. Older cached output survives a successful restart until replaced. Mark the job as a status consumer when requested. Until it has output, substitute empty. Otherwise expand the cached output once with the same copied job state, then append it. (`format.c:55–85`, `format.c:392–458`, `format.c:6773–6797`.)

Starts are asynchronous with `JOB_NOWAIT` and no session, use the system shell `-c` and discard stderr. The child takes the global-derived environment with the standard tmux additions and without hidden/removed entries. Client-dependent cwd resolution prefers the config client while loading configuration, otherwise the unattached job client's cwd or its session cwd, then home or slash. The child tries that cwd, home, then slash and updates `PWD`. Job output and spawn success are runtime observations. (`format.c:439–445`, `job.c:70–107`, `job.c:131–186`, `environ.c:214–226`, `environ.c:251–285`, `server-client.c:3080–3097`.)

On readable output, drain complete libevent lines and save only the last such line, marking updated. A status job can request a status update once per changed last-second field, updating that field in the callback. On completion, clear the running job and use the first remaining complete line if any, otherwise all remaining bytes as a NUL-terminated buffer. Replace old output only if this final value starts nonzero or there was no earlier update. Clear the status flag after its completion update. Evict jobs at least 3600 seconds after their last time, except future timestamps, or immediately on forced cleanup such as loss of a client. (`format.c:326–390`, `format.c:460–484`, `format.c:500–520`.)

| Input or primitive | What the model needs |
| --- | --- |
| Monotonic/read timer and wall clock | An ordered stream of elapsed-check observations, or fixed passes under a stated within-budget harness assumption, plus the original timer value used by animation and wall-clock seconds for prepasses, relative/pretty times and job cache. State also carries cached local-time breakdown. (`format.c:313–324`, `format.c:436–449`, `format.c:4513–4606`, `format.c:4748–4764`, `format.c:5992–5998`, `format.c:6717–6741`, `format.c:6890–6914`.) |
| libc/build/locale | Supply byte classification (especially `ispunct`), `strtonum`, numeric/path/date helpers, UTF-8 decode and width with tmux cache and optional utf8proc, `fnmatch`, POSIX ERE compile/exec and visual escaping. The pin tries `en_US.UTF-8` then `C.UTF-8` then environment for `LC_CTYPE`, in the last case requiring a UTF-8 codeset. It selects `LC_TIME` from the environment and calls `tzset`. The calls here leave the other locale categories alone. Fix timezone and libc for reproducibility. (`tmux.c:403–413`, `utf8.c:410–435`, `utf8.c:556–609`, `format.c:4680–4724`, `format.c:5002–5010`, `format.c:5091–5139`.) |
| Floating point and C representation | Numeric parsing/printing, double arithmetic and `fmod`/`fabs`, float-to-int conversion domain, varargs/negative precision ABI convention, fixed-width counters, and C `char` signedness. Resource failures and cases relying on undefined C behavior should be a distinct observation. (`format.c:5810–5946`, `format.c:4750–4764`, `utf8.c:964–985`.) |
| Snapshot and context creation | Lookups with provenance and absence, inherited options, environments including removal, both clients and their state, session/window/pane lists, indices and sort times, active selections, pane mode and visible rows, terminal capabilities, features and theme palette. Supply finite row lists for `C`. Row conversion uses visible grid coordinates, limits to used cells, omits padding and emits a tab for a tab cell. (`format.c:4624–4689`, `format.c:5212–5804`, `format.c:6296–6326`, `format.c:6354–6426`, `format.c:6979–7087`, `window.c:2122–2168`, `grid-view.c:227–235`, `grid.c:1201–1249`.) |
| Job and observation state | Cache and event history, environment, cwd, subprocess output and readiness, status redraws/cycle scheduling, logging/command-queue lines. Can be inputs/transitions instead of subprocess or GUI access. (`format.c:281–311`, `format.c:326–484`, `format.c:5949–6015`.) |

**First-model boundary and harness.** A small useful scope is plain scanning, ordinary typed lookup, style handling and postprocessing on fixed ASCII/UTF-8 widths, bounded strings, Boolean and comparison operations, `R`, `a` and the ordinary quote/path helpers under a pinned runtime. Supply zero-flag glob matching through the existing model or an oracle. The model may initially return `outside` on reaching an enabled job, a time prepass with `%`, time conversion on a found timestamp, regex or fuzzy operations, arithmetic, stateful status animation, or a snapshot operation for which no observation is supplied. Color escape, client queries, pane search and loops can be classified by their selected operation too. This proposal is about coverage. The native behavior at these sites is above. A disabled job or animation has a known empty result. (`Tmuxspec/Find/Fnmatch.lean:1`, `format.c:5091–5156`, `format.c:5807–5946`, `format.c:5974–6015`, `format.c:6296–6459`, `format.c:6717–6783`.)

For text-only detection, use the scanner and modifier recognizer, including quoting, nested braces and the prefix rollback rule. The presence of raw `#(` or `e` anywhere is not an exact classifier. A conservative prescreen can reject even unselected branches, an active time entry with a percent, potential to enable a time prepass via `T`, potential for unsupported operations in evaluated argument fragments, or any value-driven rescan whose produced bytes are not known. Exact reachability in general is impossible from the original bytes alone. `E`/`T` can read a variable that returns job or unsupported syntax, `strftime` can emit new bytes, operator flags can themselves be expansions, and lookup can choose a different conditional branch or loop body. For exact accounting, instrument the interpreter to report outside at the actual unsupported call, including calls made speculatively during modifier parsing. The harness can use fixed fixture inputs for those dynamic decisions and stop or count outside as in the options harness. (`format.c:4988–5048`, `format.c:6505–6612`, `format.c:6717–6808`, `README.md:119–135`.)

## Laws and a Lean 4 shape

Assume finite C strings inside the defined-behavior, resource and clock domain above. State claims about returned bytes separately from trace effects. (`format.c:281–324`, `format.c:4748–4764`, `format.c:6717–6741`.)

- **Plain identity.** If a scan is admitted, there is no hash, and the time prepass is off or its percent trigger is absent, the result is the input bytes up to NUL. For empty input the result is empty at any depth. Time entry with a percent is a counterexample to unconditional plain identity. (`format.c:6717–6757`.)
- **Hash reduction.** An admitted plain scan of exactly `##` returns `#`, and one hash returns empty. More generally a maximal hash run at end yields floor(length/2) hashes. Immediately before `[` the run survives verbatim. Re-expansion is not in general idempotent, for instance `##` then `#` then empty. (`format.c:6756–6759`, `format.c:6809–6845`.)
- **Lookup opacity.** With no base or postprocessing modifier and an exact key without inner-template syntax, the result is the chosen lookup text, decimal typed seconds or empty on miss. A returned `#{...}` is inert in that scan. (`format.c:4680–4745`, `format.c:6585–6612`, `format.c:6678–6688`.)
- **Conditional reduction and short circuit.** Fix admitted, nonexpiring plain scan states, no condition-name shadowing, no other modifiers, and raw two-branch templates `x` and `y` whose enclosing condition has exactly its two top-level commas and a valid matching closer. A condition written `#{l:1}` selects `x` and `#{l:0}` selects `y`. The output is the selected branch's expansion starting with the current nested depth and state. The rejected branch is not evaluated. Likewise OR and AND leave operands beyond the decisive value untouched. (`format.c:5158–5210`, `format.c:6335–6340`, `format.c:6505–6580`, `format.c:6798–6808`.)
- **Bounded termination.** With total finite primitives, finite snapshot and resource assumptions, every expander entry terminates, even when a lookup returns a format which requests its own expansion. Recursive scan depth is bounded at 100, within one scan cursor steps advance and loop/branch/modifier lists traverse finite inputs. This proves termination of the proposed total model, not unconditional successful return by C or a hard real-time bound. Allocation failures, nonportable time-buffer outputs and possible invalidation of a static loop array are outside that claim. (`format.c:137–143`, `format.c:4829–4855`, `format.c:4938–5048`, `format.c:5255–5278`, `format.c:6717–6887`, `sort.c:478–499`.)

Use core Lean only, with the existing `abbrev Bytes := List UInt8`. Represent input cursors as byte suffixes or bounded offsets into a byte array. Use a value sum such as `missing | text Bytes | time Int` and a resolved-source state if caching is in scope. Pass a `Context → Bytes → LookupRequest → Value` or a record of scope providers that implements the lookup order above. A generic lookup must distinguish present empty from missing and permit disabling the environment source for time requests. Bind constructed iteration entries with the same precedence as ordinary tree entries. Reuse `Parse.escape` and zero-flag `Find.fnmatch` where their build, locale and byte assumptions match the fixture. (`Tmuxspec/Parse/Types.lean:3`, `Tmuxspec/Parse/Print.lean:71`, `Tmuxspec/Find/Fnmatch.lean:417–423`, `format.c:4624–4714`, `format.c:5266–5275`.)

A concrete interface can be `expand : Given → Context → ExpandMode → Bytes → Result`, with `Result = ok Bytes | outside Reason | undefined Reason` and optional separately returned observations. `Given` contains total clock, converter, matcher and snapshot functions as applicable. Missing closer and hard replacement failure should be represented as a local `stop` to the scanner, not as `outside`. Return a state from evaluated subexpressions to preserve mutable time/depth observations, the shared sort record and lookup cache. Local state copies preserve timer origin and isolate calendar/depth changes per the call sites, while sharing timer observations and server-level scratch state. (`format.c:313–324`, `format.c:5008–5039`, `format.c:5380–5416`, `format.c:6043–6052`, `format.c:6601–6624`, `format.c:6690–6703`, `format.c:6717–6887`.)

Implement entry recursion structurally on an explicit upper bound initialized to 100. Pass the scanner a recursive evaluator usable only with one less structural fuel. Within that callback check the exact current depth and sampled timeout, and pass depth changes back to siblings, including the leaked increment on `strftime` failure. Keep structural fuel separate from the state field so malformed calls and repeated siblings can be proved to match the C guard without charging unrelated inputs. Prove scan, skip and modifier scans on decreasing suffix length, scan job parentheses on its remaining suffix, and fold finite loop rows, pattern groups and substitutions. For regex substitution, use remaining input plus a phase for the same-start empty retry, or mediate the given operation with a certified total transducer. A simple lexicographic rank for substitution is `(end+1-start, empty ? 1 : 0)` on its continuing states. Keep byte content independent of C allocation size and manually distinguish finite-width wrap or undefined domains where observable. (`format.c:137–151`, `format.c:4748–4855`, `format.c:4938–5048`, `format.c:5255–5280`, `format.c:6614–6624`, `format.c:6717–6887`, `regsub.c:77–125`.)


## Derived cases

All rows are **DERIVED** from the cited source. The input column contains format bytes, before any command parser or shell quoting. Outputs are quoted to show an empty result or trailing spaces. Inside outputs, `\xHH` is one byte in hex, `\n` is LF, `\\` is one backslash, `\"` is a literal double quote, and `\u0301` is a combining acute accent. A table-pipe escape is Markdown only, not an input byte. The one exponent expression gives byte concatenation of repeated strings. (`format.c:6743–6757`, `format.c:6678–6688`.)

### Fixed fixture

- Plain entry point, no expiration at any sampled check, timer origin 250 ms, wall time `1704067261`, timezone UTC, English C time locale, UTF-8 locale with `界` width 2, `é` width 1, U+0301 width 0, and ordinary POSIX basename/dirname, glob and ERE behavior. Jobs disabled. Status off unless the row says `status`. Rows marked `no context` use the same scalar fixture but no contextual client/session/link/pane. This freezes the relevant runtime inputs. (`format.c:4748–4764`, `format.c:5091–5139`, `format.c:5976–6015`, `format.c:6890–6914`, `utf8.c:556–609`.)
- Outer tree text entries `yes="1"`, `no="0"`, `empty=""`, `word="Ababa"`, `path="/one/two/file.txt"`, `shell="a b#c]"`, `apost="O'Reilly"`, `sigil="#{yes}"`, `subpat="#{l:b}"`, `clockfmt="%Y %%"`, `datefmt="%Y##,%m#"`, `wide="A界éZ"`, `comb="e\u0301x"`, `sty="#[fg=red]AB#[default]C"`, `escsty="##[x]"`, `badsty="A#[bad"`, `hash3="###x"`, plus typed `stamp=1704067200` and string `future="1704067322"`. These entries are absent inside freshly created loop trees. `missing` and the raw names `1`, `00`, `#{l:1}` and `#{l:0}` are missing everywhere. (`format.c:4382–4430`, `format.c:4624–4714`, `format.c:5266–5275`.)
- Contextual client `ann` attaches to `zed`, has terminal capability `cup` and feature `utf8`, and client environment `TERM=xterm-test`. Separate job client `zoe` has sole client environment entry `JOB=origin`. Attached client queue order `zoe,ann`. Sessions in id order are `1=zed, 2=alpha`, with no links needed in `alpha` for these observations. `zed` links `2=main` (active) then `7=alt`. Those windows have direct `@tag` options `A` and `B`. Main pane-list order is `%3,%1` with indices 0 and 1, active `%3`, and z-list order `%1,%3` with `%1` floating. The target pane `%3` has title `sh` and visible base rows `front`, `Alpha  `, `omega`. For the alias cases fix host `box.example`, host-short `box`, and current window flags `*`. (`format.c:221–279`, `format.c:2210–2219`, `format.c:2446–2465`, `format.c:2678–2686`, `format.c:3033–3042`, `format.c:3236–3245`, `format.c:3328–3337`, `format.c:5230–5493`, `format.c:5760–5804`, `window.c:2122–2168`.)
- Server options have `@shadow=server` and `user-keys` array `2→two, 10→ten, aa→letter`. Main has its own `@shadow=window`. The sole direct session option in `zed` is `@local=local`. Global session option `status` is flag true. Session environment in `zed` has removed `FOO`, hidden `SECRET=hidden` and `VISIBLE=visible`. Global environment has `FOO=global` and `WALL=1704067200`. Only fixture entries relevant to the observed keys are needed in other scopes. These are snapshot inputs to the contract, not instructions for initializing a live server. (`format.c:4624–4678`, `format.c:5495–5758`, `options.c:78–99`, `options.c:719–756`.)

- Additional outer string entries `self="pre#{E:self}post"` and `badutf8` with bytes `C2 41 21`. The invalid UTF-8 examples assume signed C `char`. (`format.c:6601–6607`, `format.c:6717–6724`, `utf8.c:711–752`, `utf8.c:964–985`.)

### Scanning and branching

| Format | Expansion | Derivation |
| --- | --- | --- |
| `plain text` | `"plain text"` | DERIVED · `format.c:6747–6757` |
| `trail#` | `"trail"` | DERIVED · `format.c:6756–6757` |
| `##` | `"#"` | DERIVED · `format.c:6833–6845` |
| `###` | `"#"` | DERIVED · `format.c:6756–6757`, `format.c:6833–6845` |
| `#####` | `"##"` | DERIVED · `format.c:6756–6757`, `format.c:6833–6845` |
| `##W/###W` | `"#W/#main"` | DERIVED · `format.c:6833–6845`, `format.c:6856–6877` |
| `#,/#}/#: /#] /#q` | `",/}/#: /#] /#q"` | DERIVED · `format.c:6846–6872` |
| `#D/#F/#H/#I/#P/#S/#T/#W/#h` | `"%3/*/box.example/2/0/zed/sh/main/box"` | DERIVED · `format.c:221–279`, `format.c:6856–6877` |
| `#{missing}.after` | `".after"` | DERIVED · `format.c:6585–6598` |
| `#{}.after` | `".after"` | DERIVED · `format.c:6798–6808`, `format.c:6585–6598` |
| `#{sigil}` | `"#{yes}"` | DERIVED · `format.c:6585–6612`, `format.c:6678–6688` |
| `x#{#{yes}}y` | `"x1y"` | DERIVED · `format.c:6585–6598` |
| `#{##{yes}}` | `"#{yes}"` | DERIVED · `format.c:4837–4855`, `format.c:6585–6588`, `format.c:6833–6845` |
| `#{:yes}` | `"1"` | DERIVED · `format.c:4957–4959`, `format.c:5041–5047` |
| `#{;l:ok}` | `"ok"` | DERIVED · `format.c:4957–4972`, `format.c:6335–6340` |
| `#{l;;:yes}!` | `"!"` | DERIVED · `format.c:4957–5047`, `format.c:6585–6598` |
| `#{junk:#{yes}}` | `"junk:1"` | DERIVED · `format.c:5041–5047`, `format.c:6585–6598` |
| `p#{yes` | `"p"` | DERIVED · `format.c:6798–6808`, `format.c:6879–6887` |
| `p#{yes#}q` | `"p"` | DERIVED · `format.c:4837–4855`, `format.c:6798–6808` |
| `p#(a(b)c)q` | `"pq"` | DERIVED · `format.c:6761–6797` |
| `p#(a(b)q` | `"p"` | DERIVED · `format.c:6761–6771`, `format.c:6879–6887` |
| `p##(q)r` | `"p#(q)r"` | DERIVED · `format.c:6833–6845` |
| `p#(')')q` | `"p')q"` | DERIVED · `format.c:6761–6797` |
| `#[fg=#W]#W` | `"#[fg=#W]main"` | DERIVED · `format.c:6809–6832`, `format.c:6856–6877` |
| `##[fg=#W]#W` | `"##[fg=#W]main"` | DERIVED · `format.c:6809–6832`, `format.c:6856–6877` |
| `###[fg=#{l:red}]x` | `"###[fg=red]x"` | DERIVED · `format.c:6335–6340`, `format.c:6798–6832` |
| `#[unterminated:#W` | `"#[unterminated:main"` | DERIVED · `format.c:6809–6832`, `format.c:6856–6877` |
| `#[x#(ignored)y]` | `"#[xy]"` | DERIVED · `format.c:6761–6797`, `format.c:6809–6832` |
| `#[fg=#{l:x]y}]#W` | `"#[fg=x]y]main"` | DERIVED · `format.c:4829–4855`, `format.c:6335–6340`, `format.c:6798–6877` |
| `#{l:a##b#,c#}d#:e}` | `"a#b,c}d:e"` | DERIVED · `format.c:4766–4796`, `format.c:6335–6340` |
| `#{l:#{yes}}` | `"#{yes}"` | DERIVED · `format.c:4766–4796`, `format.c:6335–6340` |
| `#{l:x##}` | `"x#"` | DERIVED · `format.c:4766–4796`, `format.c:6335–6340` |
| `#{?yes,Y,N}` | `"Y"` | DERIVED · `format.c:6505–6580` |
| `#{?no,Y,N}` | `"N"` | DERIVED · `format.c:6505–6580` |
| `#{?empty,Y,N}` | `"N"` | DERIVED · `format.c:4891–4898`, `format.c:6505–6580` |
| `#{?1,Y,N}` | `"N"` | DERIVED · `format.c:6523–6547` |
| `#{?00,Y,N}` | `"N"` | DERIVED · `format.c:6523–6547` |
| `#{?#{l:1},Y,N}` | `"Y"` | DERIVED · `format.c:6335–6340`, `format.c:6523–6559` |
| `#{?#{l:0},Y,N}` | `"N"` | DERIVED · `format.c:6335–6340`, `format.c:6523–6580` |
| `#{?no,A,yes,B,missing,C,D}` | `"B"` | DERIVED · `format.c:6505–6580` |
| `#{?no,A,missing,B,D}` | `"D"` | DERIVED · `format.c:6505–6580` |
| `x#{?no,A}y` | `"xy"` | DERIVED · `format.c:6563–6577` |
| `#{?yes,A}` | `"A"` | DERIVED · `format.c:6548–6562` |
| `#{?fallback}` | `"fallback"` | DERIVED · `format.c:6512–6521` |
| `#{?yes,a{b#},z}` | `"a{b}"` | DERIVED · `format.c:4837–4855`, `format.c:6505–6562`, `format.c:6846–6855` |
| `#{?yes,x#{l:#,}y,z}` | `"x,y"` | DERIVED · `format.c:4766–4796`, `format.c:6505–6562` |
| `#{?yes,a#,b,z}` | `"a,b"` | DERIVED · `format.c:4837–4855`, `format.c:6505–6562`, `format.c:6846–6855` |
| `#{?no,A,#{?yes,B,C}}` | `"B"` | DERIVED · `format.c:6505–6580` |
| `#{?yes,#[fg=red,bg=blue]x,else}` | `"#[fg=red"` | DERIVED · `format.c:4837–4855`, `format.c:6548–6559`, `format.c:6809–6832` |


### Comparison, match, search and substitution

| Format | Expansion | Derivation |
| --- | --- | --- |
| `#{==:a#,b,a#,b}` | `"1"` | DERIVED · `format.c:4865–4889`, `format.c:6460–6474` |
| `#{==:x,x,y}` | `"0"` | DERIVED · `format.c:4865–4889`, `format.c:6460–6474` |
| `#{==:,}` | `"1"` | DERIVED · `format.c:4865–4889`, `format.c:6460–6474` |
| `x#{==:nosplit}y` | `"x"` | DERIVED · `format.c:6460–6466`, `format.c:6696–6703` |
| `#{!=:a,A}` | `"1"` | DERIVED · `format.c:6475–6479` |
| `#{<:10,2}` | `"1"` | DERIVED · `format.c:6480–6484` |
| `#{>:10,2}` | `"0"` | DERIVED · `format.c:6485–6489` |
| `#{<=:10,10}` | `"1"` | DERIVED · `format.c:6490–6494` |
| `#{>=:b,aa}` | `"1"` | DERIVED · `format.c:6495–6499` |
| `#{!:#{no}}` | `"1"` | DERIVED · `format.c:4891–4898`, `format.c:5158–5172` |
| `#{!:no}` | `"0"` | DERIVED · `format.c:4891–4898`, `format.c:5158–5172` |
| `#{!!:00}` | `"1"` | DERIVED · `format.c:4891–4898`, `format.c:5158–5172` |
| `#{!!:}` | `"0"` | DERIVED · `format.c:4891–4898`, `format.c:5158–5172` |
| `#{\|\|:0,,00,#{R:bad}}` | `"1"` | DERIVED · `format.c:5174–5210` |
| `#{&&:1,2,00}` | `"1"` | DERIVED · `format.c:5174–5210` |
| `#{&&:1,0,#{R:bad}}` | `"0"` | DERIVED · `format.c:5174–5210` |
| `#{&&:1,}` | `"0"` | DERIVED · `format.c:5174–5210` |
| `#{\|\|:x}` | `"1"` | DERIVED · `format.c:5174–5210` |
| `#{m:A*a,#{word}}` | `"1"` | DERIVED · `format.c:5091–5123`, `format.c:6500–6501` |
| `#{m:a*a,#{word}}` | `"0"` | DERIVED · `format.c:5091–5123` |
| `#{mi:a*a,#{word}}` | `"1"` | DERIVED · `format.c:5091–5123` |
| `#{mr:b+,#{word}}` | `"1"` | DERIVED · `format.c:5091–5123` |
| `#{mri:^aba,#{word}}` | `"1"` | DERIVED · `format.c:5091–5123` |
| `#{mr:[,#{word}}` | `"0"` | DERIVED · `format.c:5091–5123` |
| `#{mz:bb,#{word}}` | `"1"` | DERIVED · `format.c:5050–5104`, `fuzzy.c:301–352` |
| `#{mp:bb,#{word}}` | `"1,3"` | DERIVED · `format.c:5050–5104`, `fuzzy.c:301–352` |
| `#{mp:A,#{word}}` | `"0"` | DERIVED · `format.c:5050–5104`, `fuzzy.c:551–570` |
| `#{mp:absent,#{word}}` | `""` | DERIVED · `format.c:5050–5104`, `fuzzy.c:301–323` |
| `#{mz:,#{word}}` | `"1"` | DERIVED · `format.c:5050–5104`, `fuzzy.c:551–561` |
| `#{C:alp}` | `"0"` | DERIVED · `format.c:5141–5156`, `window.c:2122–2168` |
| `#{Ci:aLP}` | `"2"` | DERIVED · `format.c:5141–5156`, `window.c:2122–2168` |
| `#{Cr:^Alpha$}` | `"2"` | DERIVED · `format.c:5141–5156`, `window.c:2122–2168` |
| `#{Cr:[}` | `"0"` | DERIVED · `format.c:5141–5156`, `window.c:2137–2142` |
| `#{C:}` | `"1"` | DERIVED · `format.c:5141–5156`, `window.c:2122–2168` |
| `#{C:Alpha}` (no context) | `"0"` | DERIVED · `format.c:6416–6426` |
| `#{s/b/X:word}` | `"AXaXa"` | DERIVED · `format.c:5125–5139`, `format.c:6614–6624` |
| `#{s/(b)/<\1>/i:word}` | `"A<b>a<b>a"` | DERIVED · `format.c:5125–5139`, `regsub.c:38–58` |
| `#{s/a/X/i;s/X/Y/:word}` | `"YbYbY"` | DERIVED · `format.c:5125–5139`, `format.c:6614–6624` |
| `#{s/[/Q/:word}` | `"Ababa"` | DERIVED · `format.c:5125–5139`, `regsub.c:70–75` |
| `#{s/a:word}` | `"Ababa"` | DERIVED · `format.c:6074–6079` |
| `#{s//X/:word}` | `"Ababa"` | DERIVED · `format.c:5019–5039`, `regsub.c:70–75` |
| `#{s/#{subpat}/X/:word}` | `"AXaXa"` | DERIVED · `format.c:5008–5039`, `format.c:6614–6624` |
| `#{s/^/X/:word}` | `"XAbaba"` | DERIVED · `regsub.c:81–100` |
| `#{s/$/X/:word}` | `"AbabaX"` | DERIVED · `regsub.c:77–125` |
| `#{s/b*/X/:word}` | `"AXaXaX"` | DERIVED · `regsub.c:77–125` |


### Arithmetic, dates and other scalar operations

| Format | Expansion | Derivation |
| --- | --- | --- |
| `#{e/+/f/2:1.25,2.5}` | `"3.75"` | DERIVED · `format.c:5828–5872`, `format.c:5879–5937` |
| `#{e/-/:2.9,5.2}` | `"-3"` | DERIVED · `format.c:5828–5937` |
| `#{e/*/:3,4}` | `"12"` | DERIVED · `format.c:5828–5937` |
| `#{e@/@:7,2}` | `"3"` | DERIVED · `format.c:5019–5039`, `format.c:5828–5937` |
| `#{e/%/:7,2}` | `"1"` | DERIVED · `format.c:5828–5937` |
| `#{e/m/:7,2}` | `"1"` | DERIVED · `format.c:5828–5937` |
| `#{e/==/f:1,1.0000000001}` | `"1.00"` | DERIVED · `format.c:5857–5861`, `format.c:5914–5937` |
| `#{e/>/:10,2}` | `"1"` | DERIVED · `format.c:5843–5850`, `format.c:5920–5937` |
| `#{e/+/:,2}` | `"2"` | DERIVED · `format.c:5874–5901`, `format.c:5933–5937` |
| `#{e/+/:1,2 }X` | `"X"` | DERIVED · `format.c:5879–5889`, `format.c:6581–6585` |
| `#{e/x/:1,2}X` | `"X"` | DERIVED · `format.c:5828–5855`, `format.c:6581–6585` |
| `#{e/+/f/101:1,2}X` | `"X"` | DERIVED · `format.c:5863–5872`, `format.c:6581–6585` |
| `#{e/+//2:1,2}` | `"3.00"` | DERIVED · `format.c:5019–5039`, `format.c:5857–5872`, `format.c:5933–5937` |
| `#{e/+/f/-1:1,2}` | `"3.000000"` | DERIVED · `format.c:5863–5872`, `format.c:5933–5937` |
| `#{e:yes}` | `"1"` | DERIVED · `format.c:6110–6114`, `format.c:6581–6598` |
| `#{e/+/f/2/extra:yes}` | `"1"` | DERIVED · `format.c:6110–6114`, `format.c:6581–6598` |
| `#{b:path}/#{d:path}` | `"file.txt//one/two"` | DERIVED · `format.c:4715–4724` |
| `#{d;b:path}` | `"."` | DERIVED · `format.c:4715–4724` |
| `#{b;l:/a/b}` | `"/a/b"` | DERIVED · `format.c:6335–6340` |
| `#{q:shell}` | `"a\\ b\\#c]"` | DERIVED · `format.c:4456–4471` |
| `#{qs:apost}` | `"'O'\\''Reilly'"` | DERIVED · `format.c:4473–4494` |
| `#{qs:empty}` | `"''"` | DERIVED · `format.c:4473–4494` |
| `#{qe:sigil}` | `"##{yes}"` | DERIVED · `format.c:4496–4511` |
| `#{qh:shell}` | `"a b##c]"` | DERIVED · `format.c:4496–4511` |
| `#{qa:shell}` | `"\"a b#c]\""` | DERIVED · `arguments.c:604–649` |
| `#{qz:shell}` | `"a b#c]"` | DERIVED · `format.c:6166–6176`, `format.c:6585–6598` |
| `#{E:sigil}` | `"1"` | DERIVED · `format.c:6601–6607` |
| `#{E;l:#{yes}}` | `"1"` | DERIVED · `format.c:6335–6340`, `format.c:6601–6607` |
| `#{E;l:pre#{==:bad}after}tail` | `"pretail"` | DERIVED · `format.c:6335–6340`, `format.c:6460–6466`, `format.c:6601–6607`, `format.c:6798–6808` |
| `#{E:self}` | `"pre"^99 ++ "post"^99` | DERIVED · `format.c:6601–6607`, `format.c:6717–6724`, `format.c:6747–6757` |
| `#{T:clockfmt}` | `"2024 %"` | DERIVED · `format.c:6607–6612`, `format.c:6728–6741` |
| `#{T;E:clockfmt}` | `"%Y %%"` | DERIVED · `format.c:6601–6612`, `format.c:6728–6741` |
| `%Y:%S:#{yes}` (time entry) | `"2024:01:1"` | DERIVED · `format.c:6728–6741`, `format.c:6890–6901` |
| `#{stamp}` | `"1704067200"` | DERIVED · `format.c:4651–4656`, `format.c:4711–4714` |
| `#{t:stamp}` | `"Mon Jan\x20\x201 00:00:00 2024"` | DERIVED · `format.c:4696–4708` |
| `#{tp:stamp}` | `"00:00"` | DERIVED · `format.c:4513–4536`, `format.c:4694–4695` |
| `#{tr:stamp}` | `"1m1s"` | DERIVED · `format.c:4557–4595`, `format.c:4690–4691` |
| `#{td:future}` | `"-61"` | DERIVED · `format.c:4597–4606`, `format.c:4692–4693` |
| `#{tr:future}x` | `"x"` | DERIVED · `format.c:4559–4569`, `format.c:4681–4708`, `format.c:6589–6598` |
| `#{td;tr;tp:stamp}` | `"1m1s"` | DERIVED · `format.c:4681–4695`, `format.c:6149–6165` |
| `#{t/f/%H#:%M/:stamp}` | `"00:00"` | DERIVED · `format.c:4798–4825`, `format.c:5008–5039`, `format.c:4696–4708` |
| `#{t/f/#{datefmt}/:stamp}` | `"2024,01"` | DERIVED · `format.c:4798–4825`, `format.c:6149–6165`, `format.c:4696–4708` |
| `#{t:WALL}` | `""` | DERIVED · `format.c:4666–4689` |
| `#{a:65}` | `"A"` | DERIVED · `format.c:6342–6352` |
| `#{a:31}x` | `"x"` | DERIVED · `format.c:6342–6352` |
| `#{a:#{l:126}}` | `"~"` | DERIVED · `format.c:6342–6352` |
| `#{c:red}/#{c:brightred}` | `"800000/ff0000"` | DERIVED · `format.c:6354–6381`, `colour.c:429–472` |
| `#{c:default}x` | `"x"` | DERIVED · `format.c:6354–6381`, `colour.c:187–200` |
| `#{cf:colour42}` | `"\x1b[38;5;42m"` | DERIVED · `format.c:6354–6381`, `colour.c:295–343` |
| `#{cbf:none}` | `"\x1b[0m"` | DERIVED · `format.c:6354–6381` |
| `#{cbf:blue}` | `"\x1b[44m"` | DERIVED · `format.c:6354–6381`, `colour.c:295–343` |
| `#{R:ha,3}` | `"hahaha"` | DERIVED · `format.c:6427–6449` |
| `#{R:a#,b,2}` | `"a,ba,b"` | DERIVED · `format.c:4865–4889`, `format.c:6427–6449` |
| `a#{R:ha,10001}z` | `"az"` | DERIVED · `format.c:6427–6449` |
| `a#{R:ha}z` | `"a"` | DERIVED · `format.c:6427–6432`, `format.c:6696–6703` |
| `a#{R:1234567,10000}z` | `"az"` | DERIVED · `format.c:6427–6449` |
| `#{A:one,two,three}` | `""` | DERIVED · `format.c:5976–5989` |
| `#{A:one,two,three}` (status) | `"three"` | DERIVED · `format.c:5992–6015` |
| `#{A2:one,#{l:x},three}` (status) | `"#{l:x}"` | DERIVED · `format.c:5992–6015`, `format.c:6098–6106` |
| `#{A2:one,has#,comma,three}` (status) | `"has#"` | DERIVED · `format.c:5992–6015`, `format.c:6098–6106` |


### Widths, padding and truncation

| Format | Expansion | Derivation |
| --- | --- | --- |
| `#{n:wide}/#{w:wide}/#{w;n:wide}` | `"7/5/1"` | DERIVED · `format.c:6664–6676`, `format-draw.c:1098–1131` |
| `#{n:sty}/#{w:sty}` | `"22/3"` | DERIVED · `format.c:6664–6676`, `format-draw.c:1098–1131` |
| `#{w:escsty}/#{w:badsty}` | `"4/0"` | DERIVED · `format-draw.c:646–674`, `format-draw.c:1098–1131` |
| `#{=2:wide}` | `"A"` | DERIVED · `format.c:6626–6637`, `format-draw.c:1139–1196` |
| `#{=3:wide}` | `"A界"` | DERIVED · `format.c:6626–6637`, `format-draw.c:1139–1196` |
| `#{=-3:wide}` | `"éZ"` | DERIVED · `format.c:6638–6649`, `format-draw.c:1198–1266` |
| `#{=-4:wide}` | `"界éZ"` | DERIVED · `format.c:6638–6649`, `format-draw.c:1198–1266` |
| `#{=/2/+/:wide}` | `"A+"` | DERIVED · `format.c:6626–6637`, `format-draw.c:1139–1196` |
| `#{=/-3/+/:wide}` | `"+éZ"` | DERIVED · `format.c:6638–6649`, `format-draw.c:1198–1266` |
| `#{=10001:wide}` | `"A界éZ"` | DERIVED · `format.c:6080–6089` |
| `#{=bogus:word}` | `"Ababa"` | DERIVED · `format.c:6080–6089` |
| `#{=1:sty}` | `"#[fg=red]A"` | DERIVED · `format-draw.c:1139–1196` |
| `#{=-1:sty}` | `"#[fg=red]#[default]C"` | DERIVED · `format-draw.c:1198–1266` |
| `#{=/2/!/:badsty}` | `"A!"` | DERIVED · `format.c:6626–6637`, `format-draw.c:1139–1196` |
| `#{=-1:badsty}` | `"A#[bad"` | DERIVED · `format-draw.c:1098–1131`, `format-draw.c:1209–1211` |
| `#{=/9/!/:hash3}` | `"####x!"` | DERIVED · `format.c:6626–6637`, `format-draw.c:1139–1196` |
| `#{=1:hash3}` | `"##"` | DERIVED · `format-draw.c:1139–1196` |
| `#{=1:comb}` | `"e"` | DERIVED · `format-draw.c:1139–1196` |
| `#{=-1:comb}` | `"\u0301x"` | DERIVED · `format-draw.c:1198–1266` |
| `#{w:badutf8}` | `"1"` | DERIVED · `format-draw.c:1098–1131`, `utf8.c:711–752` |
| `#{=1:badutf8}` | `"A"` | DERIVED · `format-draw.c:1139–1196`, `utf8.c:711–752` |
| `#{=-1:badutf8}` | `"\xc2A!"` | DERIVED · `format-draw.c:1098–1131`, `format-draw.c:1209–1211` |
| `#{p6:wide}` | `"A界éZ\x20"` | DERIVED · `format.c:6651–6656`, `utf8.c:962–1007` |
| `#{p-6:wide}` | `"\x20A界éZ"` | DERIVED · `format.c:6657–6662`, `utf8.c:1009–1028` |
| `#{p5:sty}` | `"#[fg=red]AB#[default]C"` | DERIVED · `format.c:6651–6656`, `utf8.c:962–1007` |
| `#{p5;=2:word}` | `"Ab\x20\x20\x20"` | DERIVED · `format.c:6626–6662` |
| `#{p5;=2;n:word}` | `"5"` | DERIVED · `format.c:6626–6676` |
| `#{=/2/!;=3:word}` | `"Aba!"` | DERIVED · `format.c:6080–6089`, `format.c:6626–6637` |
| `#{p4;s/b/xx/;=2:word}` | `"Ax\x20\x20"` | DERIVED · `format.c:6614–6662` |


### Name resolution, client and loops

| Format | Expansion | Derivation |
| --- | --- | --- |
| `#{@shadow}` | `"server"` | DERIVED · `format.c:4624–4639` |
| `#{status}` | `"1"` | DERIVED · `format.c:4624–4639`, `options.c:187–222` |
| `#{user-keys}` | `"two ten letter"` | DERIVED · `format.c:4624–4639`, `options.c:78–99`, `options.c:719–756` |
| `#{user-keys[002]}/#{user-keys[aa]}` | `"two/letter"` | DERIVED · `format.c:4624–4639`, `options.c:40–75`, `options.c:746–753` |
| `#{user-keys[3]}/#{status[x]}` | `"/1"` | DERIVED · `format.c:4624–4639`, `options.c:746–755` |
| `#{FOO}/#{SECRET}/#{WALL}` | `"/hidden/1704067200"` | DERIVED · `format.c:4666–4678` |
| `#{Ic:cup}/#{Ic:absent}/#{If:utf8}` | `"1/0/1"` | DERIVED · `format.c:6296–6317`, `tty-term.c:801–818`, `tty-features.c:488–509` |
| `#{Iecf:TERM}` | `"xterm-test"` | DERIVED · `format.c:6139–6148`, `format.c:6296–6326` |
| `#{I:yes}` | `"1"` | DERIVED · `format.c:6139–6148`, `format.c:6585–6598` |
| `x#{Ie:TERM}y` (no context) | `"xy"` | DERIVED · `format.c:6296–6305` |
| `#{N:main}/#{Nw:zed}/#{Ns:alpha}` | `"1/0/1"` | DERIVED · `format.c:6183–6189`, `format.c:5212–5228`, `format.c:5293–5315` |
| `x#{N:main}y` (no context) | `"x"` | DERIVED · `format.c:5293–5304`, `format.c:6408–6411` |
| `#{S:<#S>,[#S]}` | `"[zed]<alpha>"` | DERIVED · `format.c:5230–5291`, `format.c:6190–6209` |
| `#{Sn:<#S>,[#S]}` | `"<alpha>[zed]"` | DERIVED · `format.c:5230–5291`, `format.c:6190–6209`, `sort.c:152–203` |
| `#{Snr:#{loop_index}:#S,#{loop_index}:#S!}` | `"0:zed!1:alpha"` | DERIVED · `format.c:5230–5291`, `format.c:6190–6209` |
| `#{S:(#{yes})}` | `"()()"` | DERIVED · `format.c:5266–5278`, `format.c:6585–6598` |
| `#{W:<#I>,[#I]}` | `"[2]<7>"` | DERIVED · `format.c:5350–5428`, `format.c:6210–6229` |
| `#{Wn:#{window_before_active}/#{window_after_active}/#{next_window_index}/#{prev_window_index}.}` | `"1/0/2/.0/1//7."` | DERIVED · `format.c:5317–5346`, `format.c:5380–5416` |
| `#{W:#{next_@tag}/#{prev_@tag}.}` | `"B/./A."` | DERIVED · `format.c:5317–5346`, `format.c:5380–5416` |
| `x#{W:#W}y` (no context) | `"x"` | DERIVED · `format.c:5366–5369`, `format.c:6388–6391` |
| `#{P:<#D>,[#D]}` | `"<%1>[%3]"` | DERIVED · `format.c:5430–5493`, `format.c:6230–6247`, `sort.c:205–249` |
| `#{Pi:#D.}` | `"%3.%1."` | DERIVED · `format.c:5430–5493`, `format.c:6230–6247`, `window.c:1275–1290` |
| `#{Pzr:#D.}` | `"%3.%1."` | DERIVED · `format.c:5430–5493`, `format.c:6230–6247`, `window.c:1292–1310` |
| `x#{P:#D}y` (no context) | `"x"` | DERIVED · `format.c:5446–5449`, `format.c:6392–6395` |
| `#{L:#{client_name},}` | `"zoe,ann,"` | DERIVED · `format.c:5760–5804`, `format.c:6258–6277`, `sort.c:450–476` |
| `#{Ln:#{client_name}:#{loop_last_flag};}` | `"ann:0;zoe:1;"` | DERIVED · `format.c:5760–5804`, `format.c:6258–6277`, `sort.c:105–150` |
| `#{O:#{option_name}=#{option_value}:#{loop_last_flag}}` | `"@local=local:1"` | DERIVED · `format.c:5495–5542`, `format.c:5601–5682` |
| `#{Ogp:#{option_name}}` | `""` | DERIVED · `format.c:5601–5642` |
| `#{Ov:#{?#{==:#{option_name},user-keys},#{option_array_key}/#{option_array_count}.,}}` | `"2/3.10/3.aa/3."` | DERIVED · `format.c:5557–5589`, `format.c:5648–5674`, `format.c:6505–6580` |
| `#{V:#{environ_name}:#{environ_value}:#{environ_hidden}#{environ_removed};}` | `"FOO::01;SECRET:hidden:10;VISIBLE:visible:00;"` | DERIVED · `format.c:5684–5758` |
| `#{Vc:#{environ_name}=#{environ_value}}` | `"JOB=origin"` | DERIVED · `format.c:5700–5708`, `format.c:5721–5725` |
| `#{Vsg:#{environ_name}}` | `""` | DERIVED · `format.c:5700–5710` |
