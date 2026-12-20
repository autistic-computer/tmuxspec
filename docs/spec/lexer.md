# tmux 3.8 command lexer specification

This specifies one call to the lexer and how to drive successive calls. The reference is tmux commit 7f2a35ad3321f9ba57a1062ca73b1f3ff26aca53 in the sibling read-only checkout. Token sequences describe calls to the lexer, including text on which the yacc grammar would reject or stop asking for tokens. The parser invokes the lexer through `yyparse` and owns grammar decisions. All example traces are source-derived. `NOTICE.md:7`, `cmd-parse.y:33–38`, `cmd-parse.y:103–134`, `cmd-parse.y:684–706`.

## Input, session state and byte reader

- File and buffer setup both zero the entire parse state, retain the supplied `input`, and set the file stream or the buffer pointer and explicit byte count, respectively. Buffer `off` starts at zero. For the public entry points a null input pointer supplies a zeroed `cmd_parse_input`, including line 0 and no diagnostic filename. A supplied input keeps its line. The config loader sets the initial line to 1 and the diagnostic file to the path, for files and buffers. `cmd-parse.y:710–730`, `cmd-parse.y:941–954`, `cmd-parse.y:967–982`, `cmd-parse.y:1034–1053`, `cfg.c:108–124`, `cfg.c:169–176`.
- A string entry calls the buffer entry with `strlen(s)` and sets `CMD_PARSE_ONEGROUP`. The first NUL in a string therefore bounds the input. An explicit buffer can contain NUL. The public buffer entry returns an empty command list without calling the lexer when length is zero, including an empty string passed through that entry. The file entry runs the parser even for an empty stream. `cmd-parse.y:941–954`, `cmd-parse.y:967–982`, `cmd-parse.y:1034–1053`.
- The lexer holds `f` or `buf,len,off`, `condition`, `eol`, `eof`, `escapes`, `input` and the first `error`. `input->line` is a mutable `u_int`. `input->file` is the optional name for diagnostics, independent of `f`. `commands`, `scope` and `stack` in the same state are parser bookkeeping. There is no `eat_newlines` field or separate lexer unget buffer. `cmd-parse.y:71–90`, `cmd-parse.y:136–154`, `cmd-parse.y:268–315`, `cmd-parse.y:1140–1155`, `cmd-parse.y:1185–1241`, `tmux.h:2021–2035`.
- Raw read (`yylex_getc1`) calls `getc(f)` in file mode. File input uses the stream's byte, EOF and pushback behavior. A `getc` I/O failure reported as EOF follows the EOF branches as well. Buffer mode gives EOF at `off == len`. Otherwise it returns `buf[off++]`, with the C promotion of plain `char` to `int`. On a signed 8-bit `char` build with `EOF == -1`, raw buffer byte `FF` thus reads as EOF **after consuming a byte**. Other negative values still represent their original bytes when cast back to `char` or `u_char`. A file `getc` returns bytes as unsigned values. `cmd-parse.y:74–76`, `cmd-parse.y:1159–1166`, `cmd-parse.y:1178–1199`.
- Raw putback (`yylex_ungetc(ch)`) calls `ungetc(ch, f)` in file mode, ignoring its return value. On success the pushed byte is available to the next raw read, and a set stream EOF indicator is cleared. For buffers, if `off > 0` and `ch != EOF`, decrement `off`. This rewinds one **raw source position**, regardless of the value of `ch`. EOF putback leaves the buffer position alone and `ungetc(EOF, f)` fails. The operation never rolls back `escapes` or `line`. For a transformed lookahead byte, file pushback and buffer rewind can therefore give different tokens. `cmd-parse.y:1201–1210`, `cmd-parse.y:1218–1239`, `cmd-parse.y:1564–1571`.
- Every scanner, including comments, single-quoted words, percent words and formats, uses logical read (`yylex_getc`). If `escapes > 0` on entry, decrement it and immediately return a backslash. Otherwise loop on raw reads in the following order. A raw backslash increments `escapes` and keeps scanning. A raw LF with an odd `escapes` increments `line` immediately, decrements `escapes` once, and keeps scanning. This deletes the last backslash of the odd run and the LF, then continues counting, possibly across several deleted LFs. On any remaining byte or EOF, if `escapes > 0`, raw-putback the byte, decrement `escapes` and return a backslash. Otherwise return the byte or EOF. A run before any non-LF is thus exposed one backslash at a time ahead of that byte. An even run before LF exposes the entire run and the LF. CR is a non-LF to this reader. `cmd-parse.y:1212–1241`, `cmd-parse.y:1244–1255`, `cmd-parse.y:1323–1341`, `cmd-parse.y:1403–1429`, `cmd-parse.y:1686–1718`, `cmd-parse.y:1750–1753`.

## One call to the lexer

The payload kinds are `TOKEN`, `EQUALS` and `FORMAT`, stored in `yylval.token`. At entry increment `input->line` if `eol` is set, then clear `eol`. Copy `condition` to a call-local flag, then clear the stored flag. The local flag lasts for this whole call, including retries in the dispatch loop. In order, get one logical character and apply the first matching branch below, with the CR substitution in step 3. `cmd-parse.y:103–123`, `cmd-parse.y:1262–1277`.

1. **EOF.** On first top-level observation of EOF, set `eof` and return a synthetic `'\n'` immediately, leaving `eol` clear. On a later top-level observation of EOF, return 0 (end of tokens). The synthetic LF happens once even after a real trailing LF, and even for empty file input. EOF observed inside a helper does not set `eof` or synthesize a byte. The top-level test is on the result of the read, so even after `eof` is set the code still reads on the next call. `cmd-parse.y:1269–1289`, `cmd-parse.y:1398–1400`, `cmd-parse.y:1648–1656`.
2. **Space or tab.** Discard and restart dispatch. `cmd-parse.y:1291–1296`.
3. **CR, then LF.** For CR, read one logical byte. If it is LF use that LF, otherwise raw-putback the lookahead and restore CR as the current byte. For LF, set `eol = 1` and return `'\n'` on the current line. Its line advance occurs on entry to the next call. A remaining CR proceeds through dispatch to the word scanner. `cmd-parse.y:1269–1271`, `cmd-parse.y:1298–1314`.
4. **Punctuation.** A current `;`, `{` or `}` returns that literal token. `cmd-parse.y:1316–1321`.
5. **Hash.** Read one logical byte as lookahead. With the call-local condition flag set and lookahead `{`, call the format scanner with the opening `#{` consumed. Assign its result to `yylval.token` and return `FORMAT` for a non-null result or `ERROR` for null. Otherwise read through LF or EOF, starting with that lookahead. On LF increment the line **before** returning `'\n'`, leaving `eol` clear. On EOF restart dispatch, which normally reaches the synthetic LF rule. Only this dispatch branch starts an ordinary comment. A `#` already inside a word is ordinary except in the quoted-newline rule below or in a helper that consumes it. `cmd-parse.y:1273–1289`, `cmd-parse.y:1323–1342`, `cmd-parse.y:1682–1701`, `cmd-parse.y:1744–1751`.
6. **Percent.** Scan the percent word into `yylval.token` and classify it as below, returning `TOKEN`, a directive, or `ERROR`. `cmd-parse.y:1344–1379`.
7. **Word.** Call the ordinary word scanner with the current byte. On failure return `ERROR`. On success assign its buffer to `yylval.token` and classify it as `EQUALS` or `TOKEN` as below. These branches and 0 exhaust the possible return kinds. `cmd-parse.y:1381–1400`.

Line numbers in this memo are values of `input->line` at the lexer return or at the call to `yyerror`. Besides the two newline-token paths, logical continuations and actual LFs handled inside a quote update the line immediately. A LF consumed as a failed helper argument need not update it at all. A synthesized LF, a LF produced by an escape, and a LF copied from an expansion add no line tick on their own. `cmd-parse.y:1147–1155`, `cmd-parse.y:1223–1231`, `cmd-parse.y:1269–1289`, `cmd-parse.y:1308–1314`, `cmd-parse.y:1335–1341`, `cmd-parse.y:1455–1468`, `cmd-parse.y:1495–1512`, `cmd-parse.y:1514–1518`, `cmd-parse.y:1564–1589`, `cmd-parse.y:1632–1634`, `cmd-parse.y:1664–1670`.

## Percent words and formats

- A percent word begins with `%` and extends up to logical EOF, space, tab, LF or NUL. The end byte is put back. In particular, CR, quotes, backslashes, `;`, braces and `#` are data in this scan. There is no beginning-of-line test, special escape decoding, or scanning of the rest of the line as part of the directive. Logical backslash-LF processing applies through the common reader. `cmd-parse.y:1212–1241`, `cmd-parse.y:1243–1259`, `cmd-parse.y:1344–1349`.
- If every byte of the percent word is `%` or passes `isdigit((u_char)b)`, return `TOKEN` with the entire word, including mixed sequences like `%1%2`. Otherwise set stored `condition = 1`, then compare the entire C string case-sensitively in this order. `%hidden` → `HIDDEN`, `%if` → `IF`, `%else` → `ELSE`, `%elif` → `ELIF`, `%endif` → `ENDIF`. Free the scanned text for these kinds and for an unmatched word, which returns `ERROR`. All five directives and an unknown percent word therefore arm the very next lexer call. Spaces and tabs skipped inside that call preserve its local flag, while returning any token, including punctuation or newline, spends it. `cmd-parse.y:1273–1296`, `cmd-parse.y:1316–1334`, `cmd-parse.y:1344–1379`.
- Start `FORMAT` scanning by appending `#{` and setting depth to 1. Repeatedly read a logical byte. EOF or LF fails. For `#`, read one further logical byte, again failing on EOF or LF. Increment depth if that further byte is `{`, then append both bytes. The paired second byte is consumed in this branch, so `#}` keeps its `}` from decrementing depth, and `##{` keeps its `{` from incrementing depth. For an unpaired `}` decrement the depth, append `}`, and finish if the depth became zero. Append every other byte unchanged, including a bare `{`, CR, NUL, quotes and backslashes. The failing LF is consumed without setting `eol` or ticking the line. Success includes the closing brace, and the scanner makes no further read. Format evaluation is a grammar action on `FORMAT` or `TOKEN`, using `format_expand`. `cmd-parse.y:188–219`, `cmd-parse.y:1328–1334`, `cmd-parse.y:1402–1440`.

## Ordinary words

Use current quote state `none`, `single` or `double`, initially `none`. Set `last` to a distinct `start` sentinel. Maintain an initially empty counted byte buffer. Process the current byte in the following order. Each read and putback below uses the shared reader and raw putback defined above. `cmd-parse.y:1637–1651`.

1. On EOF, finish regardless of quote state. In `none`, first handle CR with the same logical lookahead substitution as top-level dispatch, then finish on LF, space, tab, `;` or `}`. Raw-putback the final delimiter on success (EOF putback has no effect). An opening `{` inside a word survives as data, whereas top-level `{` is punctuation. Consequently `a;b` yields `TOKEN("a"), ';', TOKEN("b")` and `a;` yields `TOKEN("a"), ';'` before the newline. Quoted `;` and `\;` outside single quotes become payload bytes. The later `}` error test in this function is unreachable because the earlier unquoted delimiter test already handles it. Grammar rules handle unmatched braces. `cmd-parse.y:580–596`, `cmd-parse.y:1316–1321`, `cmd-parse.y:1511–1512`, `cmd-parse.y:1651–1679`, `cmd-parse.y:1703–1720`, `cmd-parse.y:1744–1757`.
2. In either quote state, a logical LF increments the line and appends one LF. Consume subsequent spaces and tabs. If the next byte is anything other than `#`, process it as the current byte, including EOF. For `#`, consume one lookahead byte. If `strchr(",#{}:", lookahead)` succeeds (including NUL), raw-putback the lookahead and reprocess `#` as ordinary word content. Otherwise discard the lookahead and read **afresh** until LF or EOF, then process that LF or EOF as the current byte. In particular, if the byte directly after `#` was LF, that LF is lost without a line tick and the discard loop consumes the next line through its LF or EOF. This whole branch leaves `last` alone until an ordinary step changes it. Indentation stripping applies to both quote kinds. CR is literal in quotes, and only LF triggers this rule. `cmd-parse.y:1657–1670`, `cmd-parse.y:1682–1701`, `cmd-parse.y:1744–1751`.
3. Outside single quotes try backslash, then tilde, then dollar. Backslash always invokes escape decoding. Tilde invokes its helper only when `last != state`. Dollar always invokes its helper. Any helper failure frees the word and yields `ERROR`. A successful helper sets `last = state` even if it appended zero bytes. Continue with a fresh logical read. `cmd-parse.y:1703–1718`, `cmd-parse.y:1747–1761`.
4. A single quote in `none` opens `single`, and in `single` closes it to `none`. A double quote in `none` opens `double`, and in `double` closes it to `none`. Consume these quote delimiters and get a fresh logical byte without changing `last`. The other quote mark inside either quote kind is ordinary data. Otherwise append the current byte, set `last = state` and get a fresh logical byte. Adjacent quoted and unquoted segments form one word. Empty quotes give an empty token. EOF accepts an unclosed quote as it stands, subject to errors from a preceding helper. `cmd-parse.y:1643–1656`, `cmd-parse.y:1722–1757`.

Already-split argv enters via `cmd_parse_from_arguments`, bypassing this scanner. Its special handling of semicolons at the end of an already-split argument belongs to that entry point. `cmd-parse.y:1064–1107`, `cmd-parse.y:1122–1136`.

Append operations record a byte count, copy the supplied bytes and reserve one extra byte for the final NUL. `yylex_append1` converts its argument to C `char`. The emitted payload buffer is terminated on success. C-string users, including assignment classification, see the prefix before the first NUL, which can arrive from raw bytes, octal `\000` or `wctomb` for U+0000. The scanner still processes the rest of the input and may fail after appending a NUL. `cmd-parse.y:1168–1182`, `cmd-parse.y:1384–1397`, `cmd-parse.y:1433–1435`, `cmd-parse.y:1455–1464`, `cmd-parse.y:1532–1538`, `cmd-parse.y:1753–1761`.

### Backslash decoding

Read one logical byte after the backslash. An initial `4`–`7` fails immediately with `invalid octal escape`. An initial `0`–`3` requires two more logical bytes in `0`–`7`. Read the third only if the second is valid. Append the byte `64*d1 + 8*d2 + d3` on success, otherwise emit the same error. An octal escape can produce any byte 0–255. A consumed invalid byte is not put back. EOF in this initial read fails silently, which differs from EOF in a required octal digit. `cmd-parse.y:1442–1473`.

| Input after backslash | Appended byte | Source |
| --- | --- | --- |
| `a` | BEL `07` | `cmd-parse.y:1474–1476` |
| `b` | BS `08` | `cmd-parse.y:1477–1479` |
| `e` | ESC `1B` | `cmd-parse.y:1480–1482` |
| `f` | FF `0C` | `cmd-parse.y:1483–1485` |
| `s` | Space `20` | `cmd-parse.y:1486–1488` |
| `v` | VT `0B` | `cmd-parse.y:1489–1491` |
| `r` | CR `0D` | `cmd-parse.y:1492–1494` |
| `n` | LF `0A` | `cmd-parse.y:1495–1497` |
| `t` | HT `09` | `cmd-parse.y:1498–1500` |
| Any byte outside octal, the rows above, and Unicode | That byte as-is. This includes `8`, `9`, `c`, `x`, `E`, space, backslash, a quote, `#`, `$`, `~`, `;` or a brace. The decoded byte is payload. | `cmd-parse.y:1451–1473`, `cmd-parse.y:1501–1512`, `cmd-parse.y:1703–1707`, `cmd-parse.y:1747–1751` |

For `u` read exactly four, and for `U` exactly eight, logical hex digits. EOF or LF while reading those digits fails silently and is consumed at that point. A non-hex byte under `isxdigit((u_char)ch)` fails with `invalid \u argument` or `invalid \U argument`, respectively. After filling the digits, parse them with `sscanf` (`%4x` or `%8x` into `u_int`), then call `wctomb` with that value converted to its wide-character argument type. Failure of the scan, or a `wctomb` returned length outside `1..MB_LEN_MAX`, produces the same case-specific message. Otherwise append exactly the bytes returned by `wctomb`. The C conversion and active locale define acceptance and encoding. `cmd-parse.y:1445–1447`, `cmd-parse.y:1501–1508`, `cmd-parse.y:1514–1538`.

### Dollar expansion

The variable-byte predicate rejects `=` and, when called for a first byte, a byte satisfying `isdigit`. Apart from those exclusions it accepts `isalnum` or `_`, using unsigned-byte classification. Thus with ASCII classifications, unbraced names begin with `A–Z`, `a–z` or `_` and continue with those bytes or digits. Braced names use the continuation predicate from their first byte onward. `cmd-parse.y:1158–1166`, `cmd-parse.y:1550–1582`.

- Read one logical byte after `$`. EOF fails silently. If it is `{`, enter braced scanning with an empty name. If it is a valid first byte, append it to an unbraced name. Otherwise append literal `$`, put the lookahead back, and succeed. `cmd-parse.y:1542–1562`.
- Read one logical byte at a time. In braces, `}` consumes the closer and finishes, including an empty name in `${}`. For both forms an EOF or failing continuation byte ends the scan attempt. Unbraced, raw-putback that delimiter and finish successfully. Braced, consume it and fail with `invalid environment variable`. For each otherwise acceptable name byte, fail with `environment variable is too long` if 1022 bytes are already present. The 1023rd valid byte is consumed before the error. `cmd-parse.y:1564–1582`.
- Do one case-sensitive lookup in tmux's `global_environ`. Append the C-string value if the entry exists and its value is non-null, including hidden values. Absent, cleared and empty values all append zero bytes. The global table is the only lookup for `$`. The result is appended literally and remains in the same word, with no splitting, escape decoding or recursive expansion. `cmd-parse.y:1584–1590`, `cmd-parse.y:1714–1718`, `cmd-parse.y:1747–1751`, `environ.c:36–40`, `environ.c:100–108`, `environ.c:133–148`.

### Tilde expansion

Tilde is eligible when the current state is `none` or `double` and differs from `last`. This covers word start and some quote transitions. Since a delimiter never changes `last`, `a""~` keeps its tilde, `""~` expands it from `start`, and `'a'~` expands it after leaving `single`. A prior empty expansion still sets `last` and can prevent a following tilde from expanding in the same quote state. `cmd-parse.y:1643–1646`, `cmd-parse.y:1709–1718`, `cmd-parse.y:1722–1751`.

- Read the username through logical bytes up to EOF, `/`, space, tab, LF, either quote mark, or NUL. Put that terminator back. Every other byte is part of the name, including `;`, braces, `$`, CR and backslash. The 1023rd name byte fails with `user name is too long`. `cmd-parse.y:1593–1615`.
- For an empty name, first try tmux's global `HOME`, requiring a present, non-null, nonempty value. Otherwise take `pw_dir` from `getpwuid(getuid())`, if found. For a nonempty name use `getpwnam(name)`'s `pw_dir`, if found. A null home fails silently. A non-null home, even an empty passwd directory string, succeeds and appends those bytes literally. A following slash is read again by the word processor. `cmd-parse.y:1603–1607`, `cmd-parse.y:1617–1634`, `cmd-parse.y:1709–1713`, `cmd-parse.y:1747–1751`.

### Assignment classification

Use the completed ordinary word's C-string prefix. Return `EQUALS(payload)` if there is a first `=`, byte zero passes the first-byte variable predicate, and every intervening byte passes the continuation predicate. Equivalently under ASCII classification the prefix before the first `=` matches `[A-Za-z_][A-Za-z_0-9]*`. The value can be empty and can contain more `=` bytes, spaces, or escaped data. Everything else is `TOKEN(payload)`. Classification happens after dequoting and expansion, so quote delimiters, an escaped `=`, or bytes contributed by a variable do not disqualify an assignment. There is no command-position or parse flag test here. The percent-token branch returns directly without this classification. `cmd-parse.y:1158–1166`, `cmd-parse.y:1344–1357`, `cmd-parse.y:1381–1397`, `cmd-parse.y:1703–1757`.

## Diagnostics and parser interaction

`yyerror` writes the first diagnostic only, using `input->line` at the time of the call. With a null `input->file` it stores just the message. Otherwise it renders `file:line: message` with an unsigned decimal line, even if the filename is the empty string. A lexer helper that calls `yyerror` then fails gives an `ERROR` token with that diagnostic already stored. Line here means the mutable counter, including continuations and quoted-newline handling already performed, even if the token began earlier. `cmd-parse.y:600–609`, `cmd-parse.y:1140–1155`, `cmd-parse.y:1384–1387`, `cmd-parse.y:1703–1718`, `cmd-parse.y:1759–1761`.

| Lexer event | Exact stored message or diagnostic status | Line and consumption |
| --- | --- | --- |
| Bad octal | `invalid octal escape` | Current line after the first digit `4`–`7`, or after reading the first bad required digit including LF or EOF. This code adds no line tick for the consumed LF. `cmd-parse.y:1449–1468` |
| Bad Unicode argument besides short LF/EOF | `invalid \u argument` or `invalid \U argument` | Current line at non-hex byte or at failed `sscanf`/`wctomb` after the full digit run. `cmd-parse.y:1501–1508`, `cmd-parse.y:1514–1538` |
| Malformed braced variable | `invalid environment variable` | Current line after consuming the first disallowed byte or EOF, with no added tick for a failing LF. Applies only after consuming the opening `{`. `cmd-parse.y:1550–1559`, `cmd-parse.y:1564–1575` |
| Variable name overflow | `environment variable is too long` | Current line on reading valid name byte 1023. `cmd-parse.y:1564–1582` |
| Tilde name overflow | `user name is too long` | Current line on reading nonterminator name byte 1023. `cmd-parse.y:1603–1615` |
| EOF after a word backslash or dollar | `ERROR` with no new `yyerror` | Current line after helper reads EOF, with no extra tick for EOF. `cmd-parse.y:1471–1473`, `cmd-parse.y:1550–1552`, `cmd-parse.y:1703–1718` |
| LF or EOF before all Unicode digits | `ERROR` with no new `yyerror` | Current line with no tick for the consumed LF or EOF. `cmd-parse.y:1514–1518`, `cmd-parse.y:1703–1707` |
| No home in tilde lookup | `ERROR` with no new `yyerror` | Current line after the name scan, with the terminator put back. `cmd-parse.y:1603–1607`, `cmd-parse.y:1617–1634`, `cmd-parse.y:1709–1713` |
| Unterminated format | `ERROR` with no new `yyerror` | Current line after consuming LF or EOF, including immediately after `#`. No added tick for the consumed LF. `cmd-parse.y:1328–1333`, `cmd-parse.y:1412–1439` |
| Unknown percent word | `ERROR` with no new `yyerror` | Current line with the delimiter put back and `condition = 1`. `cmd-parse.y:1243–1257`, `cmd-parse.y:1344–1378` |

`ERROR` is a grammar token, distinct from a call to `yyerror` or the parser's internal error symbol. The grammar declares it and supplies no production for it. The generated parser's generic diagnostic on rejection is normally `syntax error`, passed to `yyerror`, which preserves any specific lexer message already set. The exact generic string belongs to the yacc generator, selected at build time. Its reporting line is the current counter when the parser calls `yyerror`. EOF inside an ordinary unclosed quote succeeds lexically. Unbalanced command braces are handled by the grammar. `cmd-parse.y:33–35`, `cmd-parse.y:117–134`, `cmd-parse.y:136–598`, `cmd-parse.y:684–702`, `cmd-parse.y:1140–1155`, `cmd-parse.y:1651–1656`, `configure.ac:51`, `Makefile.am:124`.

The append overflow path is fatal, with message `buffer is too big` from `fatalx` (log prefix `fatal: `, exit status 1, no parser filename or line). This occurs if `addlen > SIZE_MAX-1` or `len > SIZE_MAX-1-addlen` before allocating `len+1+addlen`. Allocation failures in the lexer and diagnostic wrappers are also fatal. The reported text is `xmalloc: allocating 1 bytes` for initial token storage, `xreallocarray: allocating N bytes` for an append allocation of size N, `xvasprintf` for formatting failure or `xstrdup` for copying a diagnostic without a filename. `fatal` adds the prefix `fatal: <strerror(errno)>: ` and exits with status 1. `cmd-parse.y:600–609`, `cmd-parse.y:1150–1155`, `cmd-parse.y:1168–1175`, `cmd-parse.y:1249–1250`, `cmd-parse.y:1409–1410`, `cmd-parse.y:1648–1649`, `xmalloc.c:26–36`, `xmalloc.c:54–70`, `xmalloc.c:86–94`, `xmalloc.c:118–138`, `log.c:138–165`.

The grammar also has a distinct `environment variable is too long` error when a reduced assignment or hidden assignment has C-string length greater than 16384 bytes, including its name and `=`. It calls `yyerror` at reduction time and aborts, independent of whether it would apply the assignment. A reduction of an ordinary or hidden assignment updates `global_environ` when `CMD_PARSE_PARSEONLY` is clear and the current and enclosing scope flags permit it. An `EQUALS` reduced as an argument remains a string. `environ_put` splits at the first `=`, and `environ_set` replaces or inserts the value. Consequently an integrated parser must let reductions update the environment before subsequent lexer calls, respecting lookahead already fetched. An eager pass with a fixed environment gives the standalone lexer trace only. `cmd-parse.y:40`, `cmd-parse.y:221–266`, `cmd-parse.y:436–474`, `cmd-parse.y:568–579`, `environ.c:110–131`, `environ.c:151–168`.

## Pure inputs

| Input | Required meaning and source |
| --- | --- |
| Byte source and mode | Bytes, starting stream position or buffer slice, string-vs-length behavior, and target C byte promotion. For a full file model, parameterize the stream's `getc` and `ungetc` results, including any read errors or failed pushbacks. Ordinary file traces can use a finite byte stream with successful pushback where allowed. `cmd-parse.y:710–730`, `cmd-parse.y:967–982`, `cmd-parse.y:1034–1053`, `cmd-parse.y:1184–1210` |
| Initial line and optional diagnostic name | Start the counter at the supplied unsigned line, with C unsigned increment semantics. Omitted parse input supplies zero and null. `tmux.h:2021–2035`, `cmd-parse.y:605–608`, `cmd-parse.y:941–954`, `cmd-parse.y:1147–1155`, `cmd-parse.y:1228–1231`, `cmd-parse.y:1269–1271` |
| Current tmux global environment | Case-sensitive name to nullable value, including hidden entries. The process environment is copied into this table at tmux startup, then `PWD` is replaced if `find_cwd()` succeeds. At lexing time supply the resulting current table, including subsequent mutations. Raw process `getenv` and the session environment are absent from the variable and tilde lookup paths. `tmux.c:418–423`, `cmd-parse.y:1584–1590`, `cmd-parse.y:1617–1634`, `cmd-set-environment.c:74–113`, `environ.c:36–40` |
| Home resolution | Optional directory of the real UID and named-user-to-directory lookups, reflecting the passwd database as seen by `getpwuid(getuid())` and `getpwnam`. A global nonempty `HOME` precedes the real-UID lookup for bare tilde. `cmd-parse.y:1617–1634` |
| C character classification and conversion | Byte predicates for `isdigit`, `isalnum` and `isxdigit`, hex scan, wide argument conversion, `wctomb` with its conversion state if relevant, and `MB_LEN_MAX`. For a fixed platform, instantiate these using the target C library and locale. tmux tries `en_US.UTF-8`, then `C.UTF-8`, then the environment locale and verifies a UTF-8 codeset in that fallback. `tmux.c:403–410`, `cmd-parse.y:1158–1166`, `cmd-parse.y:1349–1355`, `cmd-parse.y:1445–1447`, `cmd-parse.y:1514–1538` |
| Parse flags and context for an integrated driver | The lexer and its diagnostic helper read only `file` and `line` from `cmd_parse_input`. `QUIET` affects config opening, `PARSEONLY` controls grammar assignment effects, `NOALIAS` controls alias building, `VERBOSE` command printing, and `ONEGROUP` command grouping. `item`, `c` and `fs` feed parser format expansion and can indirectly affect later lexical lookups through assignment scope. Raw lexing needs none of those flags in its dispatch. `tmux.h:2021–2035`, `cfg.c:108–124`, `cmd-parse.y:197–219`, `cmd-parse.y:224–315`, `cmd-parse.y:613–628`, `cmd-parse.y:769–777`, `cmd-parse.y:880–907`, `cmd-parse.y:1140–1155`, `cmd-parse.y:1212–1762` |
| C bounds if modeling fatal behavior | Supply target widths for unsigned line and escape counters, `SIZE_MAX` for counted allocation overflow, and `int` range for the format nesting counter. An ordinary pure lexer assumes allocations succeed and signed C arithmetic is defined. `cmd-parse.y:78–84`, `cmd-parse.y:1168–1176`, `cmd-parse.y:1218–1237`, `cmd-parse.y:1403–1425`, `tmux.h:2029–2030` |

## Derived lexer traces

Each row is an independent finite byte input with initial line 1, diagnostic filename `test.conf`, ASCII byte classes, and a conversion fixture returning standard UTF-8 for Unicode scalar values and failing for every other value. Buffers use signed 8-bit `char` and `EOF == -1`. Unless stated otherwise, rows drive raw `yylex` over a length-delimited buffer with a fixed global environment. The fixture has `A=v`, `AB=w`, `1=one`, hidden `H=sh`, empty `E`, cleared `C`, `W="a;b $A\n"`, `K="X=1"` and `HOME=/g`. Other global names are absent. The current UID's passwd directory is `/real`, and the only named home is `u` → `/u`. Diagnostic messages after `ERR` are the lexer messages, rendered by prefixing `test.conf:<line>: `. Continuing calls after `ERR` in the table describes the lexer interface. `cmd-parse.y:600–609`, `cmd-parse.y:1140–1155`, `cmd-parse.y:1184–1210`, `cmd-parse.y:1514–1538`, `cmd-parse.y:1584–1590`, `cmd-parse.y:1617–1634`.

Double-quoted byte literals use escapes `\\`, `\"`, `\t`, `\n`, `\r`, `\v`, `\f` and `\xNN` (exactly two hex digits). `+` joins byte strings and `repeat("a", n)` repeats a byte. `T` is `TOKEN`, `E` is `EQUALS`, `F` is `FORMAT`, and `S`, `L`, `R` stand for `';'`, `'{'`, `'}'`. `N` is a normal newline token, `Nc` a newline from consuming a comment, `Ns` the synthetic newline, and `Z` the final return 0. The three newline labels all denote the same token. Each `/n` gives the line at return. `ERR` without a message means the lexer returned `ERROR` without setting a new diagnostic. A payload is shown as its C-string view, with a separate `raw` annotation when bytes after or including an embedded NUL matter. The anchors in the last column identify each row's distinguishing branch. Normal line and EOF transitions are at `cmd-parse.y:1269–1289`, `cmd-parse.y:1298–1321`, `cmd-parse.y:1335–1341`, `cmd-parse.y:1398–1400`. Payload handling is at `cmd-parse.y:1173–1182`, `cmd-parse.y:1349–1355`, `cmd-parse.y:1384–1397`, `cmd-parse.y:1433–1435`, `cmd-parse.y:1753–1757`.

| Status | Input bytes / override | Successive returns | Sources |
| --- | --- | --- | --- |
| DERIVED | `""`, file | `Ns/1, Z/1` | `cmd-parse.y:941–954`, `cmd-parse.y:1279–1289` |
| DERIVED | `""`, public buffer or string entry | `[]` | `cmd-parse.y:981–982`, `cmd-parse.y:1047–1053` |
| DERIVED | `"x\n"` | `T("x")/1, N/1, Ns/2, Z/2` | `cmd-parse.y:1269–1289`, `cmd-parse.y:1308–1314`, `cmd-parse.y:1664–1667` |
| DERIVED | `"x\r\ny"` | `T("x")/1, N/1, T("y")/2, Ns/2, Z/2` | `cmd-parse.y:1657–1669` |
| DERIVED | `"x\ry"` | `T("x\ry")/1, Ns/1, Z/1` | `cmd-parse.y:1657–1663` |
| DERIVED | `"\r"` | `T("\r")/1, Ns/1, Z/1` | `cmd-parse.y:1298–1307`, `cmd-parse.y:1651–1663` |
| DERIVED | `"a\v\f"` | `T("a\v\f")/1, Ns/1, Z/1` | `cmd-parse.y:1672–1679`, `cmd-parse.y:1744–1751` |
| DERIVED | `"a;b;"` | `T("a")/1, S/1, T("b")/1, S/1, Ns/1, Z/1` | `cmd-parse.y:1316–1321`, `cmd-parse.y:1677–1679`, `cmd-parse.y:1753` |
| DERIVED | `"a\\;b;\\;"` | `T("a;b")/1, S/1, T(";")/1, Ns/1, Z/1` | `cmd-parse.y:1511–1512`, `cmd-parse.y:1677–1679`, `cmd-parse.y:1703–1707` |
| DERIVED | `"a\\\\;b"` | `T("a\\")/1, S/1, T("b")/1, Ns/1, Z/1` | `cmd-parse.y:1218–1239`, `cmd-parse.y:1511–1512`, `cmd-parse.y:1677–1679` |
| DERIVED | `"';' \";\""` | `T(";")/1, T(";")/1, Ns/1, Z/1` | `cmd-parse.y:1677–1679`, `cmd-parse.y:1722–1748` |
| DERIVED | `"{a{b}c}"` | `L/1, T("a{b")/1, R/1, T("c")/1, R/1, Ns/1, Z/1` | `cmd-parse.y:1316–1321`, `cmd-parse.y:1677–1679`, `cmd-parse.y:1744–1753` |
| DERIVED | `"a {b}c"` | `T("a")/1, L/1, T("b")/1, R/1, T("c")/1, Ns/1, Z/1` | `cmd-parse.y:1316–1321`, `cmd-parse.y:1672–1679` |
| DERIVED | `"\\{a\\}"` | `T("{a}")/1, Ns/1, Z/1` | `cmd-parse.y:1511–1512`, `cmd-parse.y:1703–1707` |
| DERIVED | `"x#y #z\n"` | `T("x#y")/1, Nc/2, Ns/2, Z/2` | `cmd-parse.y:1323–1342`, `cmd-parse.y:1744–1753` |
| DERIVED | `"x;#z"` | `T("x")/1, S/1, Ns/1, Z/1` | `cmd-parse.y:1316–1342`, `cmd-parse.y:1677–1679` |
| DERIVED | `"#{x}\ny"` | `Nc/2, T("y")/2, Ns/2, Z/2` | `cmd-parse.y:1273–1274`, `cmd-parse.y:1323–1342` |
| DERIVED | `"x \"#y\" \\#z"` | `T("x")/1, T("#y")/1, T("#z")/1, Ns/1, Z/1` | `cmd-parse.y:1511–1512`, `cmd-parse.y:1703–1707`, `cmd-parse.y:1733–1751` |
| DERIVED | `"'' \"\""` | `T("")/1, T("")/1, Ns/1, Z/1` | `cmd-parse.y:1722–1757` |
| DERIVED | `"a\"b'c\"'d\"e'f"` | `T("ab'cd\"ef")/1, Ns/1, Z/1` | `cmd-parse.y:1722–1751` |
| DERIVED | `"'a"` | `T("a")/1, Ns/1, Z/1` | `cmd-parse.y:1651–1656`, `cmd-parse.y:1722–1731` |
| DERIVED | `"\"a\n  b"` | `T("a\nb")/2, Ns/2, Z/2` | `cmd-parse.y:1651–1670`, `cmd-parse.y:1686–1701` |
| DERIVED | `"\"x\r\n y\""` | `T("x\r\ny")/2, Ns/2, Z/2` | `cmd-parse.y:1657–1670`, `cmd-parse.y:1686–1701` |
| DERIVED | `"\"x\n  # comment\n\ty\""` | `T("x\n\ny")/3, Ns/3, Z/3` | `cmd-parse.y:1664–1670`, `cmd-parse.y:1686–1701` |
| DERIVED | `"'x\n  #\nDROP\n  y'"` | `T("x\n\ny")/3, Ns/3, Z/3` | `cmd-parse.y:1664–1670`, `cmd-parse.y:1686–1701` |
| DERIVED | `"\"x\n #{x} #tail\""` | `T("x\n#{x} #tail")/2, Ns/2, Z/2` | `cmd-parse.y:1686–1701`, `cmd-parse.y:1744–1751` |
| DERIVED | `"\"x\n #!ignored\""` | `T("x\n")/2, Ns/2, Z/2` | `cmd-parse.y:1651–1656`, `cmd-parse.y:1686–1701` |
| DERIVED | `"a\\\nb"` | `T("ab")/2, Ns/2, Z/2` | `cmd-parse.y:1222–1239` |
| DERIVED | `"'a\\\nb'"` | `T("ab")/2, Ns/2, Z/2` | `cmd-parse.y:1222–1239`, `cmd-parse.y:1722–1751` |
| DERIVED | `"a" + repeat("\\", 2) + "\nb"` | `T("a\\")/1, N/1, T("b")/2, Ns/2, Z/2` | `cmd-parse.y:1218–1239`, `cmd-parse.y:1511–1512`, `cmd-parse.y:1664–1669` |
| DERIVED | `"a" + repeat("\\", 3) + "\nb"` | `T("a\\b")/2, Ns/2, Z/2` | `cmd-parse.y:1218–1239`, `cmd-parse.y:1511–1512` |
| DERIVED | `"a\\\n\\\nb"` | `T("ab")/3, Ns/3, Z/3` | `cmd-parse.y:1222–1239` |
| DERIVED | `"a\\\r\nb"` | `T("a\r")/1, N/1, T("b")/2, Ns/2, Z/2` | `cmd-parse.y:1222–1239`, `cmd-parse.y:1511–1512`, `cmd-parse.y:1664–1669` |
| DERIVED | `"#x\\\ny\nz"` | `Nc/3, T("z")/3, Ns/3, Z/3` | `cmd-parse.y:1228–1231`, `cmd-parse.y:1323–1342` |
| DERIVED | `"a\\"` | `ERR/1, Ns/1, Z/1` | `cmd-parse.y:1234–1239`, `cmd-parse.y:1471–1473` |
| DERIVED | `"'a\\"` | `T("a\\")/1, Ns/1, Z/1` | `cmd-parse.y:1471–1473`, `cmd-parse.y:1703–1707`, `cmd-parse.y:1722–1757` |
| DERIVED | `"\"a\\"` | `ERR/1, Ns/1, Z/1` | `cmd-parse.y:1471–1473`, `cmd-parse.y:1703–1707` |
| DERIVED | `"a\\\\"` | `T("a\\")/1, Ns/1, Z/1` | `cmd-parse.y:1218–1239`, `cmd-parse.y:1511–1512` |
| DERIVED | `"a\\\n"` | `T("a")/2, Ns/2, Z/2` | `cmd-parse.y:1228–1231`, `cmd-parse.y:1651–1656` |
| DERIVED | `"\\\n"` | `Ns/2, Z/2` | `cmd-parse.y:1228–1231`, `cmd-parse.y:1279–1289` |
| DERIVED | `repeat("\\", 3)` | `ERR/1, Ns/1, Z/1` | `cmd-parse.y:1218–1239`, `cmd-parse.y:1471–1473`, `cmd-parse.y:1511–1512` |
| DERIVED | `"\\a\\b\\e\\f\\s\\v\\r\\n\\t\\q\\8\\9\\cA\\x41"` | `T("\x07\x08\x1b\f \v\r\n\tq89cAx41")/1, Ns/1, Z/1` | `cmd-parse.y:1451–1512` |
| DERIVED | `"x\\101\\377\\000z"` | `T("xA\xff")/1, Ns/1, Z/1`, raw `"xA\xff\x00z"` | `cmd-parse.y:1455–1464`, `cmd-parse.y:1753–1757` |
| DERIVED | `"\\400x"` | `ERR("invalid octal escape")/1, T("00x")/1, Ns/1, Z/1` | `cmd-parse.y:1451–1454` |
| DERIVED | `"\\12"` | `ERR("invalid octal escape")/1, Ns/1, Z/1` | `cmd-parse.y:1455–1468` |
| DERIVED | `"\\1xQ"` | `ERR("invalid octal escape")/1, T("Q")/1, Ns/1, Z/1` | `cmd-parse.y:1455–1468` |
| DERIVED | `"\\0\nnext"` | `ERR("invalid octal escape")/1, T("next")/1, Ns/1, Z/1` | `cmd-parse.y:1455–1468` |
| DERIVED | `"\\u0041\\U0001F600"` | `T("A\xf0\x9f\x98\x80")/1, Ns/1, Z/1` | `cmd-parse.y:1501–1538` |
| DERIVED | `"\\u0000x \\uD800"` | `T("")/1, ERR("invalid \\u argument")/1, Ns/1, Z/1`, first raw `"\x00x"` | `cmd-parse.y:1514–1538` |
| DERIVED | `"\\u00"` | `ERR/1, Ns/1, Z/1` | `cmd-parse.y:1514–1518` |
| DERIVED | `"\\u00\nx"` | `ERR/1, T("x")/1, Ns/1, Z/1` | `cmd-parse.y:1514–1518` |
| DERIVED | `"\\u00G0"` | `ERR("invalid \\u argument")/1, T("0")/1, Ns/1, Z/1` | `cmd-parse.y:1514–1522` |
| DERIVED | `"\\U00110000"` | `ERR("invalid \\U argument")/1, Ns/1, Z/1` | `cmd-parse.y:1505–1508`, `cmd-parse.y:1527–1538` |
| DERIVED | `"\\u00\\\n41"` | `T("A")/2, Ns/2, Z/2` | `cmd-parse.y:1228–1231`, `cmd-parse.y:1514–1538` |
| DERIVED | `"$AB-${A}B-$1-${1}"` | `T("w-vB-$1-one")/1, Ns/1, Z/1` | `cmd-parse.y:1159–1166`, `cmd-parse.y:1550–1590` |
| DERIVED | `"$M $C $E ${}"` | `T("")/1, T("")/1, T("")/1, T("")/1, Ns/1, Z/1` | `cmd-parse.y:1564–1590` |
| DERIVED | `"$A$H $W"` | `T("vsh")/1, T("a;b $A\n")/1, Ns/1, Z/1` | `cmd-parse.y:1564–1590`, `cmd-parse.y:1714–1718` |
| DERIVED | `"'$A' \"${A}\" \\$AB"` | `T("$A")/1, T("v")/1, T("$AB")/1, Ns/1, Z/1` | `cmd-parse.y:1511–1512`, `cmd-parse.y:1703–1718`, `cmd-parse.y:1722–1751` |
| DERIVED | `"$"` | `ERR/1, Ns/1, Z/1` | `cmd-parse.y:1550–1552` |
| DERIVED | `"$\n"` | `T("$")/1, N/1, Ns/2, Z/2` | `cmd-parse.y:1555–1562`, `cmd-parse.y:1664–1669` |
| DERIVED | `"${A"` | `ERR("invalid environment variable")/1, Ns/1, Z/1` | `cmd-parse.y:1564–1575` |
| DERIVED | `"${A-Z} tail"` | `ERR("invalid environment variable")/1, T("Z")/1, R/1, T("tail")/1, Ns/1, Z/1` | `cmd-parse.y:1564–1575`, `cmd-parse.y:1677–1679` |
| DERIVED | `"${A\nx"` | `ERR("invalid environment variable")/1, T("x")/1, Ns/1, Z/1` | `cmd-parse.y:1564–1575` |
| DERIVED | `"$" + repeat("a", 1022)` | `T("")/1, Ns/1, Z/1` | `cmd-parse.y:1564–1590` |
| DERIVED | `"$" + repeat("a", 1024)` | `ERR("environment variable is too long")/1, T("a")/1, Ns/1, Z/1` | `cmd-parse.y:1564–1582` |
| DERIVED | `"$A" + repeat("\\", 3) + "\nq"`, buffer | `T("v\nq")/2, Ns/2, Z/2` | `cmd-parse.y:1202–1241`, `cmd-parse.y:1511–1512`, `cmd-parse.y:1564–1571` |
| DERIVED | `"$A" + repeat("\\", 3) + "\nq"`, file | `T("v\\q")/2, Ns/2, Z/2` | `cmd-parse.y:1202–1241`, `cmd-parse.y:1511–1512`, `cmd-parse.y:1564–1571` |
| DERIVED | `"~ ~/x ~u/x ~bad/x"` | `T("/g")/1, T("/g/x")/1, T("/u/x")/1, ERR/1, T("/x")/1, Ns/1, Z/1` | `cmd-parse.y:1603–1634` |
| DERIVED | `"~u;x "` | `ERR/1, Ns/1, Z/1` | `cmd-parse.y:1603–1630` |
| DERIVED | `"~"`, global `HOME=""` | `T("/real")/1, Ns/1, Z/1` | `cmd-parse.y:1617–1634` |
| DERIVED | `"~"`, global `HOME` absent, real UID lookup fails | `ERR/1, Ns/1, Z/1` | `cmd-parse.y:1617–1630` |
| DERIVED | `"a\"~\" 'a'~ a\"\"~ \"\"~ $M~"` | `T("a/g")/1, T("a/g")/1, T("a~")/1, T("/g")/1, T("~")/1, Ns/1, Z/1` | `cmd-parse.y:1584–1590`, `cmd-parse.y:1709–1751` |
| DERIVED | `"\"\n  ~\""` | `T("\n/g")/2, Ns/2, Z/2` | `cmd-parse.y:1686–1701`, `cmd-parse.y:1709–1713` |
| DERIVED | `"~" + repeat("a", 1023)` | `ERR("user name is too long")/1, Ns/1, Z/1` | `cmd-parse.y:1603–1615` |
| DERIVED | `"A= A==x 1A=x =x A-B=x _9=x"` | `E("A=")/1, E("A==x")/1, T("1A=x")/1, T("=x")/1, T("A-B=x")/1, E("_9=x")/1, Ns/1, Z/1` | `cmd-parse.y:1159–1166`, `cmd-parse.y:1389–1397` |
| DERIVED | `"\"A=B\" A\\=x $K A\" =\"x"` | `E("A=B")/1, E("A=x")/1, E("X=1")/1, T("A =x")/1, Ns/1, Z/1` | `cmd-parse.y:1389–1397`, `cmd-parse.y:1511–1512`, `cmd-parse.y:1584–1590`, `cmd-parse.y:1733–1751` |
| DERIVED | `"A\x00=B"` | `T("A")/1, Ns/1, Z/1`, raw `"A\x00=B"` | `cmd-parse.y:1389–1397`, `cmd-parse.y:1744–1757` |
| DERIVED | `"A\x00=B"`, public string entry | `T("A")/1, Ns/1, Z/1`, raw `"A"` | `cmd-parse.y:981–982`, `cmd-parse.y:1651–1656` |
| DERIVED | `"a\xffb"`, buffer | `T("a")/1, T("b")/1, Ns/1, Z/1` | `cmd-parse.y:1190–1209`, `cmd-parse.y:1651–1656` |
| DERIVED | `"a\xffb"`, file | `T("a\xffb")/1, Ns/1, Z/1` | `cmd-parse.y:1190–1198`, `cmd-parse.y:1744–1757` |
| DERIVED | `"\xffx\xffy"`, buffer | `Ns/1, T("x")/1, T("y")/1, Z/1` | `cmd-parse.y:1190–1198`, `cmd-parse.y:1279–1289`, `cmd-parse.y:1651–1656` |
| DERIVED | `"% %1%2 9% z%if"` | `T("%")/1, T("%1%2")/1, T("9%")/1, T("z%if")/1, Ns/1, Z/1` | `cmd-parse.y:1344–1357`, `cmd-parse.y:1744–1751` |
| DERIVED | `"x %hidden Y=v %else #{x} %endif"` | `T("x")/1, HIDDEN/1, E("Y=v")/1, ELSE/1, F("#{x}")/1, ENDIF/1, Ns/1, Z/1` | `cmd-parse.y:1273–1274`, `cmd-parse.y:1323–1334`, `cmd-parse.y:1344–1397` |
| DERIVED | `"%if  #{a#{b}c} %elif #{#}x}"` | `IF/1, F("#{a#{b}c}")/1, ELIF/1, F("#{#}x}")/1, Ns/1, Z/1` | `cmd-parse.y:1356–1372`, `cmd-parse.y:1412–1429` |
| DERIVED | `"%if #{a{b}c}"` | `IF/1, F("#{a{b}")/1, T("c")/1, R/1, Ns/1, Z/1` | `cmd-parse.y:1412–1429`, `cmd-parse.y:1677–1679` |
| DERIVED | `"%if #{##{x}}"` | `IF/1, F("#{##{x}")/1, R/1, Ns/1, Z/1` | `cmd-parse.y:1412–1429` |
| DERIVED | `"%if #{a\\}tail"` | `IF/1, F("#{a\\}")/1, T("tail")/1, Ns/1, Z/1` | `cmd-parse.y:1218–1239`, `cmd-parse.y:1412–1429` |
| DERIVED | `"%if\n#{x}\n"` | `IF/1, N/1, Nc/3, Ns/3, Z/3` | `cmd-parse.y:1269–1274`, `cmd-parse.y:1308–1342` |
| DERIVED | `"%if ; #{x}\n"` | `IF/1, S/1, Nc/2, Ns/2, Z/2` | `cmd-parse.y:1273–1274`, `cmd-parse.y:1316–1342` |
| DERIVED | `"%hidden #{H}"` | `HIDDEN/1, F("#{H}")/1, Ns/1, Z/1` | `cmd-parse.y:1328–1334`, `cmd-parse.y:1356–1360` |
| DERIVED | `"%if #{unfinished\nx"` | `IF/1, ERR/1, T("x")/1, Ns/1, Z/1` | `cmd-parse.y:1328–1334`, `cmd-parse.y:1412–1415` |
| DERIVED | `"%if #{abc#"` | `IF/1, ERR/1, Ns/1, Z/1` | `cmd-parse.y:1328–1334`, `cmd-parse.y:1412–1418` |
| DERIVED | `"%if; x"` | `ERR/1, T("x")/1, Ns/1, Z/1` | `cmd-parse.y:1243–1257`, `cmd-parse.y:1344–1378` |
| DERIVED | `"%if\r\nx"` | `ERR/1, N/1, T("x")/2, Ns/2, Z/2` | `cmd-parse.y:1243–1257`, `cmd-parse.y:1344–1378` |
| DERIVED | `"%bogus\t#{x}"` | `ERR/1, F("#{x}")/1, Ns/1, Z/1` | `cmd-parse.y:1273–1296`, `cmd-parse.y:1328–1334`, `cmd-parse.y:1356–1378` |
| DERIVED | `"%i\\\nf #{x}"` | `IF/2, F("#{x}")/2, Ns/2, Z/2` | `cmd-parse.y:1228–1231`, `cmd-parse.y:1243–1257`, `cmd-parse.y:1328–1334` |
| DERIVED | `"%if\x00a"` | `IF/1, T("")/1, Ns/1, Z/1`, token raw `"\x00a"` | `cmd-parse.y:1243–1257`, `cmd-parse.y:1361–1364`, `cmd-parse.y:1744–1757` |
| DERIVED | `"%if #{x\\\ny}"` | `IF/1, F("#{xy}")/2, Ns/2, Z/2` | `cmd-parse.y:1228–1231`, `cmd-parse.y:1412–1429` |
| DERIVED | `"%if #{\x00}"` | `IF/1, F("#{")/1, Ns/1, Z/1`, format raw `"#{\x00}"` | `cmd-parse.y:1412–1435` |
| DERIVED | `"\"x\n\\\n  #comment\n y\\"` | `ERR/4, Ns/4, Z/4` | `cmd-parse.y:1228–1231`, `cmd-parse.y:1471–1473`, `cmd-parse.y:1664–1707` |
| DERIVED | `"\n\\8\\\n\\477"` | `N/1, ERR("invalid octal escape")/3, T("77")/3, Ns/3, Z/3` | `cmd-parse.y:1228–1231`, `cmd-parse.y:1451–1454`, `cmd-parse.y:1511–1512` |
| DERIVED | `"\\400 \\u00G0"` | `ERR("invalid octal escape")/1, T("00")/1, ERR/1, T("0")/1, Ns/1, Z/1` | `cmd-parse.y:1147–1155`, `cmd-parse.y:1451–1454`, `cmd-parse.y:1514–1522` |
| DERIVED | `"x\r\\\ny"` | `T("x\ry")/2, Ns/2, Z/2` | `cmd-parse.y:1228–1231`, `cmd-parse.y:1657–1663` |

## Proposed Lean 4 interface

Use bytes at the reader and payload boundaries. A `List Char` cannot represent all the C byte and EOF cases. Carry the counted bytes in a payload, with a C-string view computed by taking the prefix up to the first zero byte. Keep EOF distinct from byte zero and from the `ERROR` token. Carry newline origin and line at return for trace tests. The actual grammar token for every newline origin is identical. `cmd-parse.y:103–123`, `cmd-parse.y:1168–1182`, `cmd-parse.y:1184–1210`, `cmd-parse.y:1269–1342`, `cmd-parse.y:1384–1400`, `cmd-parse.y:1753–1757`.

```lean
inductive Source where
  | file (bytes : ByteArray) (pushbackCapacity : Nat)
  | buffer (bytes : ByteArray) (signedChar : Bool)
  | cString (bytes : ByteArray) (signedChar : Bool)

inductive NewlineOrigin where
  | physical | comment | synthetic

inductive Token where
  | newline (origin : NewlineOrigin)
  | semicolon | lbrace | rbrace
  | word (raw : ByteArray)
  | equals (raw : ByteArray)
  | format (raw : ByteArray)
  | hidden | ifDirective | elif | elseDirective | endif
  | error | eof

structure Diagnostic where
  file : Option ByteArray
  line : UInt32
  message : ByteArray

abbrev GlobalEnv := ByteArray → Option ByteArray

structure CBehavior where
  isDigit : UInt8 → Bool
  isAlnum : UInt8 → Bool
  isHexDigit : UInt8 → Bool
  scanHex : ByteArray → Option UInt32
  wideToBytes : Nat → UInt32 → Nat × Option ByteArray
  mbLenMax : Nat
  sizeMax : Nat
  intMax : Nat

structure Inputs where
  source : Source
  initialLine : UInt32
  diagnosticFile : Option ByteArray
  realUidHome : Option ByteArray
  namedHome : ByteArray → Option ByteArray
  c : CBehavior
  initialEncodingState : Nat

structure LexerState where
  offset : Nat
  filePushback : List UInt8
  line : UInt32
  eol : Bool
  eof : Bool
  condition : Bool
  escapes : UInt32
  encodingState : Nat
  firstError : Option Diagnostic

structure Lexed where
  token : Token
  lineAtReturn : UInt32

structure LexStepResult where
  lexed : Lexed
  state : LexerState
  fuelLeft : Nat

inductive LexStop where
  | bufferTooBig
  | cNestingOverflow
  | fuelExhausted

abbrev LexStep :=
  Nat → Inputs → GlobalEnv → LexerState →
    Except LexStop LexStepResult

abbrev LexAll :=
  Nat → Inputs → GlobalEnv →
    Except LexStop (List Lexed × LexerState)
```

- This sketch fixes the usual 8-bit byte and 32-bit unsigned counter ABI. Encode file pushback in the cursor, truncating at the first NUL only for `cString`. A capacity-limited file cursor suffices for the finite in-memory source model, and a deterministic stream action transcript can replace it for file I/O error or libc-specific pushback traces. With `wideToBytes`, the first argument and first result are conversion states. Its numeric argument is the scanned unsigned value, and its implementation includes conversion to the target `wchar_t` representation. The caller checks the returned length and applies the append size guard. The environment function may identify missing and cleared because their lexical observations coincide. Hidden values still appear in it. Strings supplied by the environment and home fixtures are C-string bytes. `cmd-parse.y:74–84`, `cmd-parse.y:967–982`, `cmd-parse.y:1184–1241`, `cmd-parse.y:1514–1538`, `cmd-parse.y:1582–1590`, `cmd-parse.y:1617–1634`.
- `LexStep` emits `.error` normally, preserves the first diagnostic in state and accepts the current `GlobalEnv` as an argument to each call. The parser driver can therefore apply reductions and own its generic `yyerror` before calling again. `LexAll` can drive independent traces with a fixed environment and stop after including the first `.eof`. A separate public-buffer/string wrapper handles the zero-length bypass. Initialize lexer state as described above and keep the current quote state and `last` as word-local machine state. `cmd-parse.y:224–266`, `cmd-parse.y:710–730`, `cmd-parse.y:1047–1053`, `cmd-parse.y:1140–1155`, `cmd-parse.y:1269–1289`, `cmd-parse.y:1381–1400`, `cmd-parse.y:1643–1649`.
- The leading `Nat` is an explicit transition budget. Recurse structurally on it in a single small-step driver and report `.fuelExhausted` separately from C token kinds. Thread the remaining budget across calls in `LexAll`. In the finite source model a bound can be justified by counting unread raw bytes (including file pushback) plus pending backslashes. A logical read that returns a byte spends at least one unit, and a following putback refunds at most one. Charge putback lookaheads to their enclosing step, which consumed the initiating CR, marker byte or word content. Account separately for bounded control transitions around a read, EOF observations inside helpers, one synthetic newline, and final EOF. Use this to prove the bound for the chosen machine or retain explicit sufficient fuel for replay. Name scan storage is capped, and expansions append finite byte arrays without scanning them again. `.cNestingOverflow` denotes the edge of defined signed C arithmetic and `.bufferTooBig` represents the explicit fatal append guard. `cmd-parse.y:1168–1175`, `cmd-parse.y:1184–1241`, `cmd-parse.y:1276–1289`, `cmd-parse.y:1403–1429`, `cmd-parse.y:1564–1590`, `cmd-parse.y:1603–1634`, `cmd-parse.y:1648–1753`.
