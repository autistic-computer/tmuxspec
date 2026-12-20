import argparse
import ast
import json
import re
from pathlib import Path


C_STRING = r'"(?:\\.|[^"\\\n])*"'
IDENTIFIER = r'[a-zA-Z_]\w*'
ENTRY = re.compile(r'^const struct cmd_entry (\w+) = \{\n(.*?)^\};', re.M | re.S)
CALLBACK = re.compile(
    r'^static enum args_parse_type\s*\n(\w+)\([^;]*?\)\s*\{\n(.*?)^\}',
    re.M | re.S,
)
RETURN = r'return\s*\(\s*(ARGS_PARSE_\w+)\s*\)\s*;'
IF_RETURN = re.compile(r'if\s*\((.*?)\)\s*' + RETURN, re.S)
RETURN_TYPES = {
    "ARGS_PARSE_STRING": ".string",
    "ARGS_PARSE_COMMANDS_OR_STRING": ".either",
    "ARGS_PARSE_COMMANDS": ".commands",
}
MENU_BODY = """
u_int i = 0;
enum args_parse_type type = ARGS_PARSE_STRING;
for (;;) {
    type = ARGS_PARSE_STRING;
    if (i == idx)
        break;
    if (*args_string(args, i++) == '\\0')
        continue;
    type = ARGS_PARSE_STRING;
    if (i++ == idx)
        break;
    type = ARGS_PARSE_COMMANDS_OR_STRING;
    if (i++ == idx)
        break;
}
return (type);
"""


def strip_comments(text):
    pattern = C_STRING + r"|'(?:\\.|[^'\\\n])*'|/\*.*?\*/|//[^\n]*"
    return re.sub(
        pattern,
        lambda match: re.sub(r'[^\n]', ' ', match[0])
        if match[0].startswith('/') else match[0],
        text,
        flags=re.S,
    )


def read_source(path):
    return strip_comments(path.read_text(encoding="utf-8"))


def field(entry, name, pattern):
    match = re.search(rf'^[ \t]*\.{name}\s*=\s*({pattern})\s*,', entry[2], re.M)
    if match is None:
        raise ValueError(f"{entry[1]}: unsupported .{name}")
    return match[1]


def usage_string(expression, macros):
    tokens = re.findall(C_STRING + '|' + IDENTIFIER, expression)
    return ''.join(ast.literal_eval(token) if token[0] == '"' else macros[token]
                   for token in tokens)


def parse_callback(symbol, definition):
    body = definition[2]
    if symbol == "cmd_display_menu_args_parse":
        if body.split() != MENU_BODY.split():
            raise ValueError(f"{symbol}: display-menu callback changed")
        return ".menuItems"

    rules = []
    remainder = body.strip()
    while match := IF_RETURN.match(remainder):
        condition, result = match.groups()
        if flag := re.fullmatch(r"args_has\(args, '([0-9A-Za-z])'\)", condition):
            test = f".flagPresent {ord(flag[1])}"
        elif re.fullmatch(r'idx == \d+(?:\s*\|\|\s*idx == \d+)*', condition):
            indices = ', '.join(re.findall(r'\d+', condition))
            test = f".indexIn [{indices}]"
        else:
            raise ValueError(f"{symbol}: unsupported callback test {condition!r}")
        if result not in RETURN_TYPES:
            raise ValueError(f"{symbol}: unsupported callback result {result}")
        rules.append(f"({test}, {RETURN_TYPES[result]})")
        remainder = remainder[match.end():].strip()

    default = re.fullmatch(RETURN, remainder)
    if default is None or default[1] not in RETURN_TYPES:
        raise ValueError(f"{symbol}: unsupported callback body")
    return f".rules [{', '.join(rules)}] {RETURN_TYPES[default[1]]}"


def extract(root):
    cmd_path = root / "cmd.c"
    cmd_source = read_source(cmd_path)
    table = re.search(r'^const struct cmd_entry \*cmd_table\[\] = \{(.*?)^\};',
                      cmd_source, re.M | re.S)
    table_pattern = r'(?:\s*&\w+\s*,)+\s*NULL\s*'
    if table is None or not re.fullmatch(table_pattern, table[1]):
        raise ValueError("unsupported cmd_table initializer")
    header = read_source(root / "tmux.h")
    macros = {name: ast.literal_eval(value) for name, value in re.findall(
        rf'^#define\s+(CMD_\w+_USAGE)\s+({C_STRING})\s*$', header, re.M
    )}
    entries = {}
    callbacks = {}
    for path in sorted(root.glob("cmd-*.c")):
        source = read_source(path)
        for entry in ENTRY.finditer(source):
            if entry[1] in entries:
                raise ValueError(f"duplicate definition of {entry[1]}")
            entries[entry[1]] = entry
        for definition in CALLBACK.finditer(source):
            if definition[1] in callbacks:
                raise ValueError(f"duplicate callback {definition[1]}")
            callbacks[definition[1]] = definition

    args_pattern = rf'\{{\s*({C_STRING})\s*,\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*({IDENTIFIER})\s*\}}'
    usage_pattern = rf'(?:\s*(?:{C_STRING}|{IDENTIFIER}))+'
    seen = set()
    result = []
    for ref in re.finditer(r'&(\w+)', table[1]):
        symbol = ref[1]
        if symbol in seen:
            raise ValueError(f"duplicate cmd_table entry {symbol}")
        seen.add(symbol)
        entry = entries[symbol]
        name = field(entry, "name", C_STRING)
        alias = field(entry, "alias", C_STRING + "|NULL")
        args = field(entry, "args", args_pattern)
        usage = field(entry, "usage", usage_pattern)
        template, lower, upper, callback = re.fullmatch(args_pattern, args).groups()
        lower, upper = int(lower), int(upper)
        if lower < -1 or upper < -1:
            raise ValueError(f"{symbol}: unsupported argument bounds")
        alias_field = "none" if alias == "NULL" else f"some ({lean_bytes(ast.literal_eval(alias))})"
        upper_field = "none" if upper == -1 else f"some {upper}"
        policy = "none" if callback == "NULL" else f"some ({parse_callback(callback, callbacks[callback])})"
        result.append((
            ast.literal_eval(name),
            f"  {{ name := {lean_bytes(ast.literal_eval(name))}, alias := {alias_field},\n"
            f"    template := {lean_bytes(ast.literal_eval(template))}, "
            f"lower := {max(0, lower)}, upper := {upper_field},\n"
            f"    usage := {lean_bytes(usage_string(usage, macros))},\n"
            f"    policy := {policy} }}",
        ))
    if entries.keys() != seen or len({name for name, _ in result}) != len(result):
        raise ValueError("cmd_table and command definitions disagree")
    return [row for _, row in result]


def lean_bytes(value):
    if all(32 <= ord(char) < 127 for char in value):
        return f"bytes {json.dumps(value)}"
    return "[" + ", ".join(str(byte) for byte in value.encode("utf-8")) + "]"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    arguments = parser.parse_args()
    rows = extract(arguments.source.resolve())
    print("import Tmuxspec.Parse.Types\n\nnamespace Tmuxspec.Parse\n")
    print("def table : Array Entry := #[")
    print(",\n".join(rows))
    print("]\n\nend Tmuxspec.Parse")


if __name__ == "__main__":
    main()
