#!/usr/bin/env python3
"""Check local routes and named Lean APIs in docs/constructions.md from the repo root."""
import argparse
from functools import cache
import os
import subprocess
from pathlib import Path
import re
import sys

INDEX = Path('docs/constructions.md')
RULES = 'maintenance-and-review'
GUIDES = {
    Path('README.md'): {''},
    Path('AGENTS.md'): {'', RULES},
    Path('docs/agents/completion.md'): {RULES},
}
LINK = re.compile(r'\[([^\]]+)\]\(([^)]*)\)')


@cache
def headings(path):
    titles = re.findall(r'^#{1,6} +(.+)$', path.read_text(), re.M)
    return {re.sub(r'[^\w -]', '', title.strip().lower()).replace(' ', '-') for title in titles}


# This is a source spelling check for conventional single-line declaration heads.
# Ignore nested block comments, line comments and ordinary string literals.
def source_lines(text):
    depth = 0
    quoted = False
    for line in text.splitlines():
        code = []
        i = 0
        while i < len(line):
            if quoted:
                if line[i] == '\\':
                    i += 2
                    continue
                if line[i] == '"':
                    quoted = False
            elif line.startswith('/-', i):
                depth += 1
                code.append(' ')
                i += 2
                continue
            elif depth:
                if line.startswith('-/', i):
                    depth -= 1
                    i += 2
                    continue
            elif line.startswith('--', i):
                break
            elif line[i] == '"':
                quoted = True
            else:
                code.append(line[i])
            i += 1
        yield ''.join(code).strip()


@cache
def declarations(path):
    scopes = []
    names = set()
    for line in source_lines(path.read_text()):
        line = re.sub(r'^(?:@\[[^\]]*\]\s*|(?:noncomputable|protected|partial)\s+)+', '', line)
        match = re.match(r"(namespace|section|end|def|theorem|lemma|abbrev|structure|class|inductive)\b(?:\s+([\w?!']+(?:\.[\w?!']+)*))?", line)
        if not match:
            continue
        kind, name = match.groups()
        if kind == 'end':
            if scopes:
                scopes.pop()
        elif kind in ('namespace', 'section'):
            scopes.append(name if kind == 'namespace' else None)
        elif name:
            names.add('.'.join(part for part in [*scopes, name] if part))
    return names


def lean_labels(cell):
    return [label for label, url in LINK.findall(cell)
            if url.endswith('.lean') and not url.startswith(('http://', 'https://'))]


def problems(source):
    missing = GUIDES.get(source, set()).copy()
    rows = 0
    for number, line in enumerate(source.read_text().splitlines(), 1):
        location = f'{source}:{number}:'
        if source == INDEX and line.startswith('| ') and not line.startswith('| Task |'):
            rows += 1
            cells = line.split('|')
            if len(cells) != 5:
                yield f'{location} expected a three-column construction row'
            else:
                api = lean_labels(cells[2])
                if not api or not all(re.search(r'`[^`]+`', label) for label in api):
                    yield f'{location} link each Lean API with its declaration in backticks'
                if not lean_labels(cells[3]):
                    yield f'{location} link a checked Lean client'
        if source == INDEX and '](' in LINK.sub('', line):
            yield f'{location} malformed inline link'
        for label, url in LINK.findall(line):
            if url.startswith(('https://', 'http://')):
                continue
            name, _, anchor = url.partition('#')
            if source != INDEX:
                if ('constructions.md' not in name and anchor != RULES
                        and label != 'reusable constructions index'):
                    continue
            target = (source.parent / name if name else source).resolve()
            if not target.is_relative_to(Path.cwd()) or not url or not target.exists():
                yield f'{location} missing or invalid target {url}'
                continue
            if target.suffix == '.lean':
                for symbol in re.findall(r'`([^`]+)`', label):
                    matches = [n for n in declarations(target)
                               if n == symbol or n.endswith('.' + symbol)]
                    if len(matches) > 1:
                        yield f'{location} ambiguous declaration {symbol} in {name}'
                    elif not matches:
                        yield f'{location} missing declaration {symbol} in {name}'
            if source != INDEX:
                if target != INDEX.resolve():
                    yield f'{location} expected a link to {INDEX}, got {url}'
                else:
                    missing.discard(anchor)
            if anchor and (not target.is_file() or anchor not in headings(target)):
                yield f'{location} missing section {url}'
    if source == INDEX and not rows:
        yield f'{source}:1: no construction rows'
    for anchor in sorted(missing):
        fragment = '#' + anchor if anchor else ''
        yield f'{source}:1: missing link to {INDEX}{fragment}'


def review_hints(base):
    """Report paths for human review, independent of the spelling checks."""
    def git(*args):
        return subprocess.check_output(['git', *args])

    commit = git('rev-parse', '--verify', '--end-of-options', base + '^{commit}').strip()
    changes = git('diff', '--name-status', '--no-renames', '-z', commit, '--', '*.lean')
    fields = iter(os.fsdecode(changes).split('\0')[:-1])
    changed = {Path(name): status for status, name in zip(fields, fields)}
    for name in git('ls-files', '--others', '--exclude-standard', '-z', '--', '*.lean').split(b'\0'):
        if name:
            changed.setdefault(Path(os.fsdecode(name)), 'A')

    print(f'Construction review hints since {base} (current index and working tree)')
    for number, line in enumerate(INDEX.read_text().splitlines(), 1):
        for label, url in LINK.findall(line):
            if url.endswith('.lean') and not url.startswith(('https://', 'http://')):
                path = Path(os.path.normpath(INDEX.parent / url))
                if path in changed:
                    print(f'{INDEX}:{number}: review {label} in {path}')
    for path in sorted(changed):
        if changed[path] == 'A':
            print(f'New Lean source: {path}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--since', metavar='REV', help='also report changed routes and new Lean files')
    args = parser.parse_args()
    errors = []
    for source in [INDEX, *GUIDES]:
        try:
            errors.extend(problems(source))
        except (OSError, UnicodeError, RuntimeError) as error:
            errors.append(f'{source}:1: {error}')
    for error in errors:
        print(error, file=sys.stderr)
    if args.since is not None:
        try:
            review_hints(args.since)
        except (OSError, subprocess.CalledProcessError) as error:
            sys.exit(f'Cannot compare constructions with {args.since}: {error}')
    sys.exit(bool(errors))
