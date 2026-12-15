"""Cross-check an unchanged session, ordinary Lean and the original CLI."""
from ast import literal_eval
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def growth(n):
    k = 2 ** (n // 2)
    return (3*k - 2, 4*k - 3) if n % 2 else (2*(k-1), 3*(k-1))


def check(out, name, direct, formula, source_dir=HERE):
    entry = name.lower()
    source = source_dir / (name + ".forms")
    requests = [[str(n)] for n in (0, 1, 2, 3, 6, 17, 65)]
    requests.extend([[], ["-1"], ["oops"], ["1", "2"], ["4"]])
    data = "".join(json.dumps([entry, *args]) + "\n" for args in requests)
    session = subprocess.run(
        [sys.executable, HERE.parent / "session/session.py", "--translation", out / name,
         source, entry], text=True, input=data, stdout=subprocess.PIPE, check=True)
    replies = session.stdout.splitlines()
    for args, reply in zip(requests, replies, strict=True):
        run = subprocess.run(["lean", "-j1", "-EhasSorry", "--run", out / direct, *args],
                             text=True, capture_output=True)
        if len(args) == 1 and args[0].isdigit():
            expected = [formula(i) for i in range(int(args[0]))]
            if run.returncode or run.stderr or literal_eval(run.stdout) != expected:
                raise ValueError((name, args, run))
            answer = ["ok", run.stdout.removesuffix("\n")]
        else:
            reason = "expected a natural number" if len(args) == 1 else "expected one argument"
            if run.returncode != 1 or run.stdout or run.stderr != reason + "\n":
                raise ValueError((name, args, run))
            answer = ["error", reason]
        if json.loads(reply) != answer:
            raise ValueError((name, args, reply, answer))
    original = subprocess.check_output(
        [sys.executable, "scripts/forms-project.py", "run", source, entry, "17"], text=True)
    if literal_eval(original) != [formula(i) for i in range(17)]:
        raise ValueError((name, original))
    print(name, len(requests), "matching replies and ordinary CLI passed")


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    check(directory, "Twin", "Direct.lean", lambda n: (n // 2, (n + 1) // 2))
    check(directory, "Growth", "Growing.lean", growth)
