"""Exercise the public file boundary and independently compiled intent pins."""
from pathlib import Path
import hashlib
import subprocess
import sys


def command(ok, *args):
    proc = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if proc.returncode != ok:
        raise AssertionError((args, proc.returncode, proc.stdout))
    return proc.stdout


def emit(name, data, status=0, *extra):
    path = Path(name + ".packet")
    path.write_text(data)
    out = Path(name + ".lean")
    log = command(status, sys.executable, "-B", "packet.py", path, out, *extra)
    print(name, log.strip())
    assert out.exists() == (status != 1)
    return log


def compile_module(name, reject=False):
    log = command(int(reject), "lean", "-j1", "-EhasSorry", "-o", name + ".olean", name + ".lean")
    print(name, log.strip())
    return log


text = Path("example.packet").read_text()
digest = hashlib.sha256(text.encode()).hexdigest()
partial = text.split("(solve")[0]
log = emit("Pending", partial, 2)
assert "missing proof for field" in log and "review second blue" in log
assert "(.successor (.double (.var m)))" in log
compile_module("Pending")
assert "stale revision" in emit("Stale", partial, 1, "--revision", digest)
assert "ordered telescope" in emit("Order", text.replace(
    "(x N) (p (B (succ x)))", "(p (B (succ x))) (x N)"), 1)
assert "expected an index" in emit("Capture", text.replace("double n", "double value"), 1)
assert "duplicate" in emit("Duplicate", text.replace("use blue", "use red"), 1)
assert "unknown" in emit("Missing", text.replace("review blue", "review green"), 1)
emit("BadGoal", text.replace("native (succ x)", "native (double x)"))
assert "mismatch" in compile_module("BadGoal", True).lower()

emit("Named", text, 0, "--revision", digest)
compile_module("Named")
compile_module("Example")
oracle = Path("Control.lean").read_text()
for name in ["Named", "Example"]:
    test = name + "Check"
    Path(test + ".lean").write_text(oracle.replace("import Named", "import " + name))
    assert '[("red", some (5, 1)), ("blue", some (3, 1))]' in compile_module(test)

# Both calls now have the very same expanded judgment.
same = text.replace("(double n)", "n")
for name, data in [("Twin", same), ("Swapped", same.replace("review blue", "review red"))]:
    emit(name, data)
    compile_module(name)
    test = name + "Check"
    Path(test + ".lean").write_text(oracle.replace("import Named", "import " + name).replace(
        ".double (.var m)", ".var m"))
    log = compile_module(test, name == "Swapped")
    assert '[("red", some (3, 1)), ("blue", some (3, 1))]' in log
    if name == "Swapped":
        assert "rfl" in log and "selected" in log
