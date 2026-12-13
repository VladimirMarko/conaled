#!/usr/bin/env python3
"""Save merged command output in a private directory and print a compact JSON report."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time


def summarize(log):
    warnings = Path(__file__).with_name('summarize-warnings.py')
    counts = json.loads(subprocess.check_output([sys.executable, warnings, log]))
    data = log.read_bytes()
    lines = data.splitlines(keepends=True)
    selected = set(range(max(0, len(lines) - 4), len(lines)))
    found = False
    rebuilds = mismatches = 0
    first_rebuild = first_mismatch = None
    for i, line in enumerate(lines):
        plain = re.sub(rb'\x1b\[[0-9;]*m', b'', line)
        if b'Integrity guard: rebuilding ' in plain:
            rebuilds += 1
            first_rebuild = first_rebuild or i + 1
            if b'output mismatch' in plain:
                mismatches += 1
                first_mismatch = first_mismatch or i + 1
        if len(selected) < 20 and re.search(rb'(?:^|\s)(?:error|fatal):|^FAIL', plain):
            found = True
            selected.update(range(i, min(i + 4, len(lines))))
    for number in (first_rebuild, first_mismatch):
        if number:
            selected.add(number - 1)
    order = sorted(selected)
    preview = [lines[i].rstrip(b'\r\n').decode(errors='replace') for i in order]
    return dict(rebuilds=rebuilds, mismatches=mismatches,
                first_rebuild=first_rebuild, first_mismatch=first_mismatch,
                warnings=counts['by_category'], lines=len(lines), bytes=len(data),
                no_diagnostic=not found, sha256=hashlib.sha256(data).hexdigest(),
                abbreviated=len(selected) < len(lines) or any(len(x) > 400 for x in preview),
                line_numbers=[i + 1 for i in order], preview=[x[:400] for x in preview])


def capture(command, stream, timeout):
    # Defer cancellation during spawn until we know which group to stop.
    interrupted = None

    def cancel(signum, frame):
        nonlocal interrupted
        interrupted = signum

    previous = {sig: signal.signal(sig, cancel) for sig in (signal.SIGINT, signal.SIGTERM)}
    deadline = time.monotonic() + timeout if timeout is not None else None
    try:
        with subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=stream,
                              stderr=subprocess.STDOUT, start_new_session=True) as process:
            while not interrupted:
                remaining = deadline - time.monotonic() if deadline is not None else .1
                if remaining <= 0:
                    break
                try:
                    code = process.wait(timeout=min(.1, remaining))
                except subprocess.TimeoutExpired:
                    continue
                if interrupted:
                    return 128 + interrupted, False
                return (code if code >= 0 else 128 - code), False
            # Leave the leader unreaped during grace so the group ID remains
            # reserved even if the leader exits before a resistant writer.
            timed_out = interrupted is None
            status = 124 if timed_out else 128 + interrupted
            try:
                os.killpg(process.pid, interrupted or signal.SIGTERM)
                time.sleep(.5)
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            return status, timed_out
    finally:
        for sig, handler in previous.items():
            signal.signal(sig, handler)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest='action', required=True)
    run = actions.add_parser('run', help='follow options with -- COMMAND [ARG ...]')
    run.add_argument('root', type=Path)
    run.add_argument('--candidate', required=True)
    run.add_argument('--timeout', type=float)
    read = actions.add_parser('read')
    read.add_argument('log', type=Path)
    read.add_argument('--lines', help='inclusive FIRST:LAST')
    argv = sys.argv[1:]
    if argv[:1] == ['run']:
        if '--' not in argv or argv.index('--') == len(argv) - 1:
            parser.error('expected -- COMMAND')
        split = argv.index('--')
        argv, command = argv[:split], argv[split + 1:]
    args = parser.parse_args(argv)
    if args.action == 'read':
        data = args.log.read_bytes()
        report = json.loads(args.log.with_suffix('.json').read_bytes())
        if report['sha256'] != hashlib.sha256(data).hexdigest():
            parser.error('incomplete or modified log')
        if args.lines:
            first, last = map(int, args.lines.split(':'))
            if not 1 <= first <= last:
                parser.error('invalid line range')
            data = b''.join(data.splitlines(keepends=True)[first - 1:last])
        sys.stdout.buffer.write(data)
        return 0

    if args.timeout is not None and (not math.isfinite(args.timeout) or args.timeout <= 0):
        parser.error('timeout must be positive and finite')
    args.root.mkdir(parents=True, exist_ok=True)
    log = Path(tempfile.mkdtemp(dir=args.root.resolve())) / 'output.log'
    print(f'Log {log}', file=sys.stderr, flush=True)
    start = time.monotonic()
    with log.open('xb') as stream:
        status, timed_out = capture(command, stream, args.timeout)
    report = dict(log=str(log), candidate=args.candidate, seconds=time.monotonic() - start,
                  status=status, timed_out=timed_out, **summarize(log))
    log.with_suffix('.json').write_text(json.dumps(report))
    print(json.dumps(report))
    return status


if __name__ == '__main__':
    sys.exit(main())
