import argparse
import subprocess
import tempfile
from pathlib import Path

from extract_options import compiler_command


PRINT_WIDTHS = r"""
#include "utf8.c"
#include <locale.h>

void
log_debug(const char *format, ...)
{
    (void)format;
}

int
main(void)
{
    if (setlocale(LC_CTYPE, "en_US.UTF-8") == NULL &&
        setlocale(LC_CTYPE, "C.UTF-8") == NULL) {
        fputs("no tmux UTF-8 locale available\n", stderr);
        return 1;
    }

    for (size_t i = 0; i < nitems(utf8_default_width_cache); i++)
        RB_INSERT(utf8_width_cache, &utf8_width_cache, &utf8_default_width_cache[i]);

    for (wchar_t point = 0x80; point <= 0x13ffff; point++) {
        struct utf8_data unit;
        if (point >= 0xd800 && point <= 0xdfff)
            continue;
        if (utf8_fromwc(point, &unit) != UTF8_DONE || unit.width > 2) {
            fprintf(stderr, "unexpected width for code point %lx\n", (unsigned long)point);
            return 1;
        }
        if (unit.width != 1)
            printf("%lx %u\n", (unsigned long)point, (unsigned int)unit.width);
    }
    return ferror(stdout) != 0;
}
"""


def extract(source):
    command = compiler_command(source, "utf8.c")
    with tempfile.TemporaryDirectory(prefix="tmuxspec-widths-") as temp:
        driver = Path(temp) / "print.c"
        executable = Path(temp) / "print"
        driver.write_text(PRINT_WIDTHS, encoding="utf-8")
        subprocess.run(
            [*command, "-ffunction-sections", "-Wl,--gc-sections",
             "-o", str(executable), str(driver)],
            cwd=source,
            check=True,
        )
        return subprocess.check_output([executable], cwd=source, text=True)


def ranges(widths):
    result = []
    for line in widths.splitlines():
        codepoint, columns = line.split()
        point = int(codepoint, 16)
        wide = int(columns) == 2
        if result and result[-1][1] + 1 == point and result[-1][2] == wide:
            result[-1][1] = point
        else:
            result.append([point, point, wide])
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    rows = ranges(extract(args.source.resolve()))
    print("import Tmuxspec.Format.Display\n\nnamespace Tmuxspec.Format\n")
    print("private def widthRanges : Array (Nat × Nat × Bool) := #[")
    print(",\n".join(f"  (0x{first:x}, 0x{last:x}, {str(wide).lower()})" for first, last, wide in rows))
    print("""
]

def referenceWidth (point : Nat) : Nat :=
  match widthRanges.binSearch (point, point, false) (fun a b => a.2.1 < b.1) with
  | some (_, _, wide) => if wide then 2 else 0
  | none => 1

def referenceWidths : Widths := some ∘ referenceWidth

end Tmuxspec.Format""")


if __name__ == "__main__":
    main()
