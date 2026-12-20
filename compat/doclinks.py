#!/usr/bin/env python3
import os
import re
import sys

LINK = re.compile(r'\[([^\]]*)\]\(([^)\s]*\.lean)#L(\d+)(?:-L(\d+))?\)')
NAME = re.compile(r"`([A-Za-z_][\w.'!?]*)`")
DECL = re.compile(
    r'\s*(?:@\[[^\]]*\]\s*)*'
    r'(?:(?:private|protected|noncomputable|partial|nonrec|local|scoped)\s+)*'
    r'(theorem|def|lemma|abbrev|structure|inductive|instance|class|example|opaque|macro|elab|syntax|notation)'
    r"(?!\S)\s*([^\s:({\[]*)"
)
FIELD = re.compile(r"  ([A-Za-z_][\w']*)\s*:(?!:)")


def declarations(lines):
    scope, found, owner = [], {}, None
    for n, line in enumerate(lines, 1):
        words = line.split()
        if line[:1].isalpha() and words[0] in ('namespace', 'section', 'mutual'):
            scope.append(words[1] if words[0] == 'namespace' else '')
        elif words[:1] == ['end'] and line[0] == 'e' and scope:
            scope.pop()
        m, field = DECL.match(line), FIELD.match(line)
        if m:
            found[n] = '.'.join([s for s in scope if s] + [m.group(2)])
            owner = found[n] if m.group(1) in ('structure', 'class') else None
        elif owner and field:
            found[n] = owner + '.' + field.group(1)
        elif line[:1].strip():
            owner = None
    return found


def names(full, name):
    return full == name or full.endswith('.' + name)


def check(md, text, target, first, last, cache):
    path = os.path.normpath(os.path.join(os.path.dirname(md), target))
    if path not in cache:
        if not os.path.isfile(path):
            cache[path] = None
        else:
            with open(path, encoding='utf-8') as f:
                lines = f.read().split('\n')
            cache[path] = (lines, declarations(lines))
    if cache[path] is None:
        return 'no such file'
    lines, decls = cache[path]
    for n in (first, last):
        if n is not None and not 1 <= n <= len(lines):
            return f'file has {len(lines)} lines'
    here = lines[first - 1].strip()[:70]
    m = NAME.fullmatch(text.strip())
    if m:
        if first in decls and names(decls[first], m.group(1)):
            return None
        at = [n for n, full in decls.items() if names(full, m.group(1))]
        where = f"declared at L{', L'.join(map(str, at))}" if at else 'not declared in this file'
        return f'{where}; line {first} is: {here}'
    if first in decls:
        return None
    return f'line {first} starts no declaration: {here}'


def main():
    cache, total, bad = {}, 0, []
    for root, dirs, files in os.walk('.'):
        dirs[:] = sorted(d for d in dirs if d not in ('.git', '.lake'))
        for name in sorted(files):
            if not name.endswith('.md') or os.path.islink(os.path.join(root, name)):
                continue
            md = os.path.normpath(os.path.join(root, name))
            with open(md, encoding='utf-8') as f:
                content = f.read()
            for m in LINK.finditer(content):
                total += 1
                text, target = m.group(1), m.group(2)
                first, last = int(m.group(3)), m.group(4) and int(m.group(4))
                problem = check(md, text, target, first, last, cache)
                if problem:
                    anchor = f'#L{first}' + (f'-L{last}' if last else '')
                    bad.append(f'{md}: [{text}] {target}{anchor}: {problem}')
    for line in bad:
        print(line)
    if bad:
        sys.exit(1)
    print(f'{total} line links into Lean files, all at their declarations')


main()
