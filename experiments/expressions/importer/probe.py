"""Observe only the simple top-level, nonsplit modules produced by this trial."""
from meter import compare, measure, sample, snapshot
import time
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
NAMES = ("Ink", "Linen", "Paper", "Desk")
TEXT = """(library (Desk) (draw) call)
(library (Init) (String) Text)
(library (Examples ProjectEntry) (AuthorProject parseOne) parse)
(library (Examples ProjectEntry) (AuthorProject showOne) display)
(use Equal same Truth)
(def selected ((x Text)) Text (call x))
(def expected ((x Text) (y Text)) Truth (Equal Text y (selected x)))
(prove checked ((x Text)) (expected x (selected x)) (same Text (selected x)))
(entry echo selected expected checked parse display)
"""


def invoke(*cmd, env, cwd=None):
    result = subprocess.run(cmd, env=env, cwd=cwd, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError((cmd, result.stdout, result.stderr))
    return result.stdout.strip()


def build(folder, env, name, source):
    (folder / (name + ".lean")).write_text(source)
    invoke("lean", "-j1", "-EhasSorry", "-o", name + ".olean", name + ".lean",
           cwd=folder, env=env)


def fixture(root):
    base, shadow = root / "base", root / "shadow"
    for path in (base, shadow):
        path.mkdir()
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(shadow), str(base), env["LEAN_PATH"]])
    build(base, env, "Ink", """class Ink where
  shade : String
def draw [Ink] (s : String) := Ink.shade ++ ":" ++ s
""")
    build(base, env, "Linen", 'import Ink\ninstance light : Ink := ⟨"soft"⟩\n')
    build(base, env, "Paper", 'import Ink\ninstance dark : Ink := ⟨"loud"⟩\n')
    build(base, env, "Desk", 'import Linen\nimport Paper\n')
    (root / "Use.forms").write_text(TEXT)
    return base, shadow, env


def execute(root, env):
    return invoke(sys.executable, "scripts/forms-project.py", "run", root / "Use.forms",
                  "echo", "x", env=env)


def capture(base, shadow, env):
    data = json.loads(invoke("lean", "--run", HERE / "Headers.lean", shadow, base, env=env))
    table, (trace, order) = data
    seen, probes = [], []

    def visit(i):
        if i in seen:
            return
        early, imports = table[i]
        probes.append(i)
        if not early:
            probes.append(i + 4)
        for j in imports:
            if j >= i:
                raise ValueError("unsupported dependency rank")
            visit(j)
        seen.append(i)

    visit(3)
    if (seen, probes) != (order, trace):
        raise ValueError("import traversal disagreement")
    print("headers", table, trace, order, flush=True)
    return table, trace, order


def service(root, env, expected):
    out = root / "generated"
    invoke(sys.executable, "scripts/forms-project.py", "emit", root / "Use.forms", out, env=env)
    invoke("lean", "-j1", "-EhasSorry", "-o", "AuthorFile_Use.olean", "AuthorFile_Use.lean",
           cwd=out, env=env)
    runtime = dict(env, LEAN_PATH=str(out) + os.pathsep + env["LEAN_PATH"])
    (out / "Runtime.lean").write_text("""import AuthorFile_Use
def main (args : List String) : IO UInt32 := do
  let [p] := args | return 2
  AuthorProject.run Projects.P_Use.entry_echo [← IO.FS.readFile p]
""")
    for s in ("x", "y"):
        (root / "service").write_text(s)
        got = invoke("lean", "-j1", "--run", out / "Runtime.lean", root / "service", env=runtime)
        if got != expected + ":" + s:
            raise ValueError(got)
        print("service", got, flush=True)


def trial(root):
    base, shadow, env = fixture(root)

    def observe(label, expected, order):
        start = time.perf_counter_ns()
        actual = execute(root, env)
        ran = time.perf_counter_ns()
        if actual != expected:
            raise ValueError(actual)
        print(label, "baseline", actual, "ns", ran - start)
        before = time.perf_counter_ns()
        table, trace, result = capture(base, shadow, env)
        print(label, "extract and cross-check ns", time.perf_counter_ns() - before)
        if result != order:
            raise ValueError(result)
        data = snapshot(base, shadow, NAMES, table)
        receipt = measure(label, data, trace)
        sample(base, shadow, NAMES, data)
        if not compare(receipt, data)[0]:
            raise ValueError("repeat")
        return data, receipt

    clean, first = observe("initial", "loud:x", [0, 1, 2, 3])
    service(root, env, "loud")
    build(base, env, "Desk", "import Paper\nimport Linen\n")
    swapped, second = observe("reverse", "soft:x", [0, 2, 1, 3])
    # Deliberate mixed installation, never issue a clean build certificate.
    build(shadow, env, "Linen", 'import Ink\ninstance light : Ink := ⟨"echo"⟩\n')
    mixed, _ = observe("mixed", "echo:x", [0, 2, 1, 3])
    for label, receipt, fresh in [("reverse", first, swapped), ("shadow", second, mixed)]:
        ok, cost = compare(receipt, fresh)
        if ok:
            raise ValueError("false reuse")
        print("reject", label, cost)
    if not compare(first, clean)[0]:
        raise ValueError("lost old reader")
    build(base, env, "Desk", "import Paper\nimport Linen\n")
    lifted, final = observe("rebuild", "echo:x", [0, 2, 1, 3])
    # A changed lower candidate is now unobservable through this resolution.
    build(base, env, "Linen", 'import Ink\ninstance light : Ink := ⟨"muted"⟩\n')
    masked, _ = observe("masked", "echo:x", [0, 2, 1, 3])
    if not compare(final, masked)[0] or masked == lifted:
        raise ValueError("masked change")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        def suspended():
            return time.clock_gettime(time.CLOCK_BOOTTIME) - time.monotonic()
        offset = suspended()
        trial(Path(folder))
        if abs(suspended() - offset) > 0.1:
            print("Suspend detected. Discard all timings.")
