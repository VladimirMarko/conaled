"""One measured workload from the repository root with prebuilt providers."""
import json
import os
from pathlib import Path
from subprocess import run, Popen, PIPE
import sys
from tempfile import TemporaryDirectory
from time import clock_gettime, CLOCK_BOOTTIME, monotonic


HERE = Path(__file__).resolve().parent
source = Path(sys.argv[1]).resolve() / "Draw.forms"
work = [["shared", "-", "1", "01"], ["twice", "-", "1", "01"],
        ["twice"], ["shared", "-", "1", "10"]]


def command(*args, ok=True):
    p = run(["python3", "scripts/forms-project.py", args[0], source, *args[1:]],
            text=True, capture_output=True)
    if p.returncode != (0 if ok else 1):
        sys.exit(p.stdout+p.stderr)
    return ["ok", p.stdout.rstrip("\n")] if ok else ["error", p.stderr.rstrip("\n")]


def elapsed(t):
    return round(monotonic()-t, 4)


def retained(root):
    files = [p for p in root.rglob("*") if p.is_file()]
    return len(files), sum(p.stat().st_size for p in files)


def independent():
    answers = []
    times = []
    start = monotonic()
    for r in work:
        stamp = monotonic()
        command("inspect", source.with_name(r[0]+".expected"))
        answers.append(command("run", *r, ok=len(r) == 4))
        times.append(elapsed(stamp))
    print("independent", times, elapsed(start), answers, flush=True)
    return answers


def session(opts, ref):
    with TemporaryDirectory() as d:
        cmd = ["python3", HERE/"session.py", source, "shared", "twice", *opts]
        stamp = start = monotonic()
        times = []
        with Popen(cmd, stdin=PIPE, stdout=PIPE, text=True,
                   env={**os.environ, "TMPDIR":d}) as p:
            try:
                for args, expected in zip(work, ref, strict=True):
                    print(json.dumps(args), file=p.stdin, flush=True)
                    reply = json.loads(p.stdout.readline())
                    times.append(elapsed(stamp))
                    if reply != expected:
                        raise ValueError((args, reply, expected))
                    stamp = monotonic()
                size = retained(Path(d))
            finally:
                p.stdin.close()
            if p.wait() or p.stdout.read():
                raise ValueError("unclean exit")
        print(opts or ["resident"], times, elapsed(start), "temporary", size,
              "after", retained(Path(d)), flush=True)


def offset():
    return clock_gettime(CLOCK_BOOTTIME) - monotonic()


before = offset()
reference = independent()
session(["--reload"], reference)
session([], reference)
if abs(offset()-before) > 0.5:
    sys.exit("suspend detected, discard measurements")
