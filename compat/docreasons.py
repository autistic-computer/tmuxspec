#!/usr/bin/env python3
import os
import re
import sys

SERVER = 'Tmuxspec/Server'
FORMAT_REASONS = 'Tmuxspec/Format/Types.lean'
COVERAGE = 'Tmuxspec/Server/Coverage.lean'
EXCLUSIONS = 'Tmuxspec/Server/ExecCoverageExclusionsBase.lean'
HARNESS = 'compat/servertest.py'
DOC = 'docs/differences.md'
TESTS = re.compile(r'Thm|Cases|Example|Replay|Counterexamples|Fixture|Witness|^ExecCoverage|(?<!Exec)Exe\.lean$')
SKIP = re.compile(r'^(?:private |protected )?(?:theorem|lemma|example|def (?:runArguments|runCommands))\b.*?(?=\n\S|\Z)',
                  re.M | re.S)
QUEUE = re.compile(r'^(Queue|ExecQueue|OptionEffects|AlertsQueue)')
COMMAND_ERRORS = {'too many arguments', 'monitor hook name must start with @', 'invalid subscription: <>',
                  'invalid option: <>', 'Bad file descriptor'}
KEYWORDS = {'then', 'else', 'with', 'do', 'fun', 'let', 'if', 'match', 'return', 'throw', 'by', 'at', 'in'}
LIT = re.compile(r'"((?:[^"\\\n]|\\.)*)"')
HOLE = re.compile(r'"#(\d+)"')
COMPARED = re.compile(r'(?:==|!=|≠|(?<![:<>=!])=(?!>)|\+\+)\s*(?:(?:Parse\.)?bytes\s+)?$')
SINK = re.compile(r'(?<![\w\'])(?:(?:outside|beyond|unsupported|formatFailure)\b|mapError fun \w+ =>)')
ARG = re.compile(r'\s*(?:(?P<hole>"#\d+")|(?P<open>\()|(?P<name>[A-Za-z_][\w.\']*))')
BARE = re.compile(r'(?:\bsome|\bthrow|\.error)\s+"#(\d+)"')
RAISE = re.compile(r'(?:throw|\.error|Except\.error)\s*\((?:Parse\.)?bytes\s+"#(\d+)"')
DEF = re.compile(r'^(?:private |protected )?def ([\w.]+).*?(?::=|\n  \|)(.*?)(?=\n\S|\Z)', re.M | re.S)
CONSTANT = re.compile(r'^def (\w+(?:Failure|Reason)) : (?:String|Bytes) := (?:bytes )?"#(\d+)"$', re.M)
MESSAGE = re.compile(r'Reason\.(\w+)\.message')


def norm(reason):
    return re.sub(r'<[^>]*>', '<>', reason)


def mask(text):
    lits = []

    def hole(m):
        lits.append(m.group(1).replace('\\"', '"'))
        return f'"#{len(lits) - 1}"'
    return LIT.sub(hole, text), lits


def holes(code, start, end, lits):
    out = []
    for m in HOLE.finditer(code, start, end):
        if COMPARED.search(code[max(start, m.start() - 24):m.start()]):
            continue
        out.append(lits[int(m.group(1))] + ('<>' if code[m.end():].lstrip().startswith('++') else ''))
    return out


def closing(code, i):
    depth = 0
    for j in range(i, len(code)):
        depth += {'(': 1, ')': -1}.get(code[j], 0)
        if depth == 0:
            return j + 1
    return len(code)


def arguments(code, pos, lits):
    for _ in range(6):
        m = ARG.match(code, pos)
        if not m or m.group('name') in KEYWORDS:
            return []
        if m.group('hole'):
            return holes(code, m.start('hole'), m.end(), lits)
        pos = closing(code, m.start('open')) if m.group('open') else m.end()
        if m.group('open') and (found := holes(code, m.start('open'), pos, lits)):
            return found
    return []


def arms(path, definition):
    with open(path, encoding='utf-8') as f:
        body = f.read().split(definition)[1].split('\n\n')[0]
    return dict(re.findall(r'\| \.(\w+) => "([^"]*)"', body))


def model():
    reasons, constants, messages = {}, {}, set()
    for root, dirs, files in os.walk(SERVER):
        dirs[:] = sorted(d for d in dirs if not TESTS.search(d))
        for name in sorted(files):
            if not name.endswith('.lean') or TESTS.search(name):
                continue
            path = os.path.join(root, name)
            with open(path, encoding='utf-8') as f:
                code, lits = mask(f.read())
            code = SKIP.sub(lambda m: '\n' * m.group(0).count('\n'), code)
            found = [(m.start(), r) for m in SINK.finditer(code) for r in arguments(code, m.end(), lits)]
            found += [(m.start(), lits[int(m.group(1))]) for m in BARE.finditer(code)]
            found += [(m.start(), r) for m in DEF.finditer(code)
                      if 'Reason' in m.group(1) or m.group(1) == 'InvariantCheck.message'
                      for r in holes(code, m.start(2), m.end(2), lits)]
            for m in CONSTANT.finditer(code):
                constants[m.group(1)] = lits[int(m.group(2))]
                found.append((m.start(), constants[m.group(1)]))
            if QUEUE.match(name):
                found += [(m.start(), r) for m in RAISE.finditer(code)
                          for r in holes(code, m.start(1) - 2, m.end(), lits) if r not in COMMAND_ERRORS]
            messages.update(MESSAGE.findall(code))
            for pos, reason in found:
                reasons.setdefault(reason, f'{path}:{code.count(chr(10), 0, pos) + 1}')
    texts = arms(FORMAT_REASONS, 'def Reason.message')
    for ctor in sorted(messages):
        reasons.setdefault(texts[ctor], FORMAT_REASONS)
    with open(HARNESS, encoding='utf-8') as f:
        for reason in re.findall(r'return \{"outside": True, "reason": "([^"]+)"', f.read()):
            reasons.setdefault(reason, HARNESS)
    return reasons, constants


def table():
    with open(DOC, encoding='utf-8') as f:
        lines = f.read().split('\n')
    rows, inside = [], None
    for n, line in enumerate(lines, 1):
        if line.startswith('| Category | Reported reason'):
            inside = 'category'
        elif line.startswith('| Measure |'):
            inside = 'measure'
        elif not line.startswith('|'):
            inside = None
        elif inside and not line.startswith('| ---'):
            cells = [c.strip() for c in line.strip('|').split('|')]
            if inside == 'category':
                rows += [(n, item, True) for item in re.findall(r'`([^`]+)`', cells[1])]
            elif re.fullmatch(r'`[^`]+`', cells[0]):
                rows.append((n, cells[0][1:-1], False))
    return rows


def coverage(constants):
    texts = arms(COVERAGE, 'def OutsideReason.text')
    with open(EXCLUSIONS, encoding='utf-8') as f:
        body = f.read().split('def exclusionReason')[1].split('\n\n')[0]
    mapped, pending = [], []
    for m in re.finditer(r'\|\s*(_|"[^"]*")\s*,\s*(_|"[^"]*")|=>\s*(?:"([^"]*)"|([\w.]+))', body):
        if m.group(1):
            pending.append((m.group(1).strip('"'), m.group(2).strip('"')))
            continue
        target = m.group(3) if m.group(3) is not None else constants.get(m.group(4).split('.')[-1], m.group(4))
        mapped += [(name, form, target) for name, form in pending]
        pending = []
    with open(COVERAGE, encoding='utf-8') as f:
        rows = re.findall(r'\("([\w-]+)", \.(partly \[.*?\]|outside \.\w+|modelled)\)', f.read(), re.S)
    for name, kind in rows:
        if kind.startswith('outside'):
            yield name, kind, texts[kind.split('.')[1]]
        elif kind.startswith('partly'):
            for form in LIT.findall(kind):
                yield name, form, next((t for n, f, t in mapped if n in ('_', name) and f in ('_', form) and t), None)


def main():
    reasons, constants = model()
    answered = {norm(r) for r in reasons}
    rows = table()
    listed = {norm(item) for _, item, category in rows if category}
    forms = list(coverage(constants))
    bad = [f'{DOC}:{n}: `{item}` is not a reason the model answers'
           for n, item, _ in rows if norm(item) not in answered]
    bad += [f'{where}: `{reason}` is missing from the reason table in {DOC}'
            for reason, where in sorted(reasons.items(), key=lambda kv: kv[1]) if norm(reason) not in listed]
    bad += [f'{COVERAGE}: {name} `{form}` has no reason in {EXCLUSIONS}'
            for name, form, reason in forms if reason is None]
    bad += [f'{COVERAGE}: {name} `{form}` names `{reason}`, which the model does not answer'
            for name, form, reason in forms if reason is not None and norm(reason) not in answered]
    for line in bad:
        print(line)
    if bad:
        sys.exit(1)
    print(f'{len(reasons)} reasons the model answers, all in the {DOC} reason table; '
          f'its {len(rows)} entries and {len(forms)} Coverage.lean forms name answered reasons')


main()
