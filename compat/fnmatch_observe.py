#!/usr/bin/env python3
import ctypes
import locale
import sys


def init_libc():
    libc = ctypes.CDLL(None)
    libc.setlocale.argtypes = [ctypes.c_int, ctypes.c_char_p]
    libc.setlocale.restype = ctypes.c_char_p
    libc.nl_langinfo.argtypes = [ctypes.c_int]
    libc.nl_langinfo.restype = ctypes.c_char_p
    libc.fnmatch.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_int]
    libc.fnmatch.restype = ctypes.c_int
    if (
        libc.setlocale(locale.LC_CTYPE, b"en_US.UTF-8") is None
        and libc.setlocale(locale.LC_CTYPE, b"C.UTF-8") is None
    ):
        if libc.setlocale(locale.LC_CTYPE, b"") is None:
            sys.exit("invalid LC_ALL, LC_CTYPE or LANG")
        codeset = libc.nl_langinfo(locale.CODESET)
        if codeset is None or codeset.decode("ascii", "replace").upper() not in (
            "UTF-8",
            "UTF8",
        ):
            sys.exit(f"need UTF-8 locale (LC_CTYPE) but have {codeset!r}")
    libc.setlocale(locale.LC_TIME, b"")
    return libc


def decode_hex(field):
    if field == "-":
        return b""
    raw = bytes.fromhex(field)
    if b"\x00" in raw:
        raise ValueError("NUL byte not allowed")
    return raw


def main():
    libc = init_libc()
    out = sys.stdout.write
    for line in sys.stdin:
        parts = line.split()
        if len(parts) != 2:
            raise ValueError(f"expected two fields, got {len(parts)}")
        pattern = decode_hex(parts[0])
        name = decode_hex(parts[1])
        out(f"{libc.fnmatch(pattern, name, 0)}\n")


if __name__ == "__main__":
    main()
