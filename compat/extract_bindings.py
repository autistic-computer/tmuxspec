import argparse
import subprocess
import tempfile
from pathlib import Path

from extract_options import compiler_command, lean_bytes


PRINT_BINDINGS = r"""
int
main(void)
{
    for (size_t i = 0; i < nitems(defaults); i++) {
        const unsigned char *byte = (const unsigned char *)defaults[i];
        for (; *byte != 0; byte++)
            printf("%02x", (unsigned int)*byte);
        putchar('\n');
    }
    return ferror(stdout) != 0;
}
"""


def extract(root):
    source = "key-bindings.c"
    text = (root / source).read_text(encoding="utf-8")
    _, macro_start, tail = text.partition("#define DEFAULT_SESSION_MENU")
    macros, macro_end, _ = tail.partition("\nstatic int key_bindings_cmp")
    _, signature, body = text.partition("\nkey_bindings_init(void)\n{\n")
    declaration, array_end, _ = body.partition("\n\t};\n")
    if not (macro_start and macro_end and signature and array_end
            and declaration.startswith("\tstatic const char *const defaults[] = {\n")):
        raise ValueError("default binding declarations changed")
    program = ('#include "tmux.h"\n#include <stdio.h>\n'
               + macro_start + macros + "\n" + declaration + "\n};\n" + PRINT_BINDINGS)
    command = compiler_command(root, source)
    with tempfile.TemporaryDirectory(prefix="tmuxspec-bindings-") as temp:
        driver = Path(temp) / "print.c"
        executable = Path(temp) / "print"
        driver.write_text(program, encoding="utf-8")
        subprocess.run([*command, "-o", str(executable), str(driver)], cwd=root, check=True)
        return subprocess.check_output([executable], cwd=root, text=True).splitlines()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    bindings = extract(args.source.resolve())
    print("import Tmuxspec.Parse.Types\n\nnamespace Tmuxspec.Server.Keys\n")
    print("open Tmuxspec.Parse (Bytes bytes)\n")
    print("def defaultBindings : List Bytes := [")
    print(",\n".join(f"  {lean_bytes(binding)}" for binding in bindings))
    print("]\n\nend Tmuxspec.Server.Keys")


if __name__ == "__main__":
    main()
