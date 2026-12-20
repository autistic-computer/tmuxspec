import argparse
import json
import shlex
import subprocess
import tempfile
from pathlib import Path
from textwrap import indent


SOURCES = {
    "options": "options-table.c",
    "colours": "colour.c",
    "keys": "key-string.c",
}
NAME_FIELDS = {
    "colours": ("colours", "name", "c"),
    "keys": ("key_string_table", "string", "key"),
}
OPT_TYPES = ("string", "number", "key", "colour", "flag", "choice", "command")

PRINT_BYTES = r"""
static void
print_bytes(const char *value)
{
    const unsigned char *byte = (const unsigned char *)value;

    if (byte == NULL) {
        fputs("null", stdout);
        return;
    }
    putchar('"');
    for (; *byte != 0; byte++)
        printf("%02x", (unsigned int)*byte);
    putchar('"');
}
"""

PRINT_OPTIONS = r"""
static void
print_list(const char *const *values)
{
    if (values == NULL) {
        fputs("null", stdout);
        return;
    }
    putchar('[');
    for (; *values != NULL; values++) {
        print_bytes(*values);
        if (values[1] != NULL)
            putchar(',');
    }
    putchar(']');
}

int
main(void)
{
    const struct options_table_entry *row;
    const struct options_name_map *rename;

    for (row = options_table; row->name != NULL; row++) {
        putchar('[');
        print_bytes(row->name);
        printf(",%d,%d,%d,%u,%u,", (int)row->type, row->scope, row->flags,
            row->minimum, row->maximum);
        print_list(row->choices);
        putchar(',');
        print_bytes(row->default_str);
        printf(",%lld,", row->default_num);
        print_list(row->default_arr);
        putchar(',');
        print_bytes(row->separator);
        putchar(',');
        print_bytes(row->pattern);
        putchar(',');
        print_bytes(row->unit);
        puts("]");
    }
    for (rename = options_other_names; rename->from != NULL; rename++) {
        putchar('[');
        print_bytes(rename->from);
        putchar(',');
        print_bytes(rename->to);
        puts("]");
    }
    return ferror(stdout) != 0;
}
"""

PRINT_NAMES = r"""
int
main(void)
{
    size_t i;

    for (i = 0; i < nitems(TABLE); i++) {
        putchar('[');
        print_bytes(TABLE[i].NAME);
        printf(",%llu]\n", (unsigned long long)TABLE[i].VALUE);
    }
    return ferror(stdout) != 0;
}
"""


def compiler_command(root, source):
    target = Path(source).with_suffix(".o").name
    dry_run = subprocess.check_output(
        ["make", "--no-print-directory", "-n", "-W", source, target],
        cwd=root,
        text=True,
    )
    for line in dry_run.splitlines():
        if " -c " not in line:
            continue
        recipe = shlex.split(line.removesuffix("\\"))
        if source not in recipe or "-c" not in recipe:
            continue
        command = []
        arguments = iter(recipe)
        for arg in arguments:
            if arg in {"&&", ";"}:
                break
            if arg in {"-o", "-MF", "-MT", "-MQ"}:
                next(arguments)
            elif arg not in {"-c", "-MD", "-MMD", "-MP", source}:
                command.append(arg)
        return command
    raise ValueError(f"no compile recipe for {target}")


def colour_declaration(path):
    source = path.read_text(encoding="utf-8")
    signature = "\ncolour_byname(const char *name)\n{\n"
    _, found, body = source.partition(signature)
    declaration, end, _ = body.partition("\n\t};\n")
    if not found or not end or not declaration.startswith("\tstatic const struct {\n"):
        raise ValueError("colour_byname table declaration changed")
    if "} colours[] = {" not in declaration:
        raise ValueError("colour_byname table name changed")
    return declaration + end


def extract(root, kind):
    source = SOURCES[kind]
    command = compiler_command(root, source)
    program = '#include "tmux.h"\n'
    if kind == "colours":
        program += colour_declaration(root / source)
    else:
        program += f'#include "{source}"\n'
    program += PRINT_BYTES
    if kind == "options":
        program += PRINT_OPTIONS
    else:
        table, name, value = NAME_FIELDS[kind]
        program += (
            PRINT_NAMES.replace("TABLE", table).replace("NAME", name).replace("VALUE", value)
        )
    with tempfile.TemporaryDirectory(prefix="tmuxspec-options-") as temp:
        driver = Path(temp) / "print.c"
        executable = Path(temp) / "print"
        driver.write_text(program, encoding="utf-8")
        subprocess.run(
            [*command, "-ffunction-sections", "-Wl,--gc-sections",
             "-o", str(executable), str(driver)],
            cwd=root,
            check=True,
        )
        output = subprocess.check_output([executable], cwd=root, text=True)
    return [json.loads(line) for line in output.splitlines()]


def lean_bytes(encoded):
    value = bytes.fromhex(encoded)
    if value and b"search_count_" not in value and all(32 <= byte < 127 for byte in value):
        return f"bytes {json.dumps(value.decode('ascii'))}"
    return "[" + ", ".join(map(str, value)) + "]"


def lean_list(values):
    return "[" + ", ".join(lean_bytes(value) for value in values) + "]"


def lean_optional_bytes(value):
    if value is None:
        return "none"
    if not value:
        return "some []"
    return f"some ({lean_bytes(value)})"


def lean_bits(mask, names):
    if mask >> len(names):
        raise ValueError(f"unknown bits in mask {mask}")
    return ", ".join(
        f"{name} := {'true' if mask & (1 << index) else 'false'}"
        for index, name in enumerate(names)
    )


def lean_row(row):
    (name, kind, scope, flags, minimum, maximum, choices, default_str,
     default_num, default_arr, separator, pattern, unit) = row
    scope_fields = lean_bits(scope, ("server", "session", "window", "pane"))
    flag_fields = lean_bits(flags, ("isArray", "isHook", "isStyle", "isColour"))
    array_field = "none" if default_arr is None else f"some {lean_list(default_arr)}"
    return (
        f"  {{ name := {lean_bytes(name)}, type := .{OPT_TYPES[kind]},\n"
        f"    {scope_fields},\n"
        f"    {flag_fields},\n"
        f"    minimum := {minimum}, maximum := {maximum}, choices := {lean_list(choices or [])},\n"
        f"    defaultStr := {lean_optional_bytes(default_str)}, defaultNum := {default_num},\n"
        f"    defaultArr := {array_field}, separator := {lean_optional_bytes(separator)},\n"
        f"    pattern := {lean_optional_bytes(pattern)}, unit := {lean_optional_bytes(unit)} }}"
    )


def lean_catalog(records):
    rows = [lean_row(record) for record in records if len(record) != 2]
    renames = [record for record in records if len(record) == 2]
    pairs = [f"  ({lean_bytes(old)}, {lean_bytes(new)})" for old, new in renames]
    return (
        "def catalog : Catalog where\n"
        "  rows := #[\n" + indent(",\n".join(rows), "  ") + "\n  ]\n"
        "  renames := [\n" + indent(",\n".join(pairs), "  ") + "\n  ]"
    )


def lean_name_list(declaration, entries):
    return f"{declaration} : List (Bytes × Nat) := [\n" + ",\n".join(entries) + "\n]"


def lean_names(kind, records):
    if kind == "colours":
        entries = [f"  ({lean_bytes(key)}, 0x{value:06x})" for key, value in records]
        return lean_name_list("def colourNames", entries)
    entries = [f"  ({lean_bytes(key)}, {value})" for key, value in records]
    chunk_size = 400
    chunks = []
    names = []
    for offset in range(0, len(entries), chunk_size):
        name = f"keyNames{len(names) + 1}"
        names.append(name)
        chunks.append(lean_name_list(f"private def {name}", entries[offset:offset + chunk_size]))
    combined = " ++ ".join(names) if names else "[]"
    return "\n\n".join([*chunks, f"def keyNames : List (Bytes × Nat) :=\n  {combined}"])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("table", choices=SOURCES)
    arguments = parser.parse_args()
    kind = arguments.table
    records = extract(arguments.source.resolve(), kind)
    definition = lean_catalog(records) if kind == "options" else lean_names(kind, records)
    print("import Tmuxspec.Options.Types\n\nnamespace Tmuxspec.Options\n")
    print("open Tmuxspec.Parse (bytes)\n")
    print(definition)
    print("\nend Tmuxspec.Options")


if __name__ == "__main__":
    main()
