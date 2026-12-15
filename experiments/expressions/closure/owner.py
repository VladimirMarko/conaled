"""Closed fixture under lake env, invoked from the repository root.

Test the bound on reuse of the three imported providers. All the other
inputs of the experiment are fixed. Never use these receipts as a general
Lean import scanner. Deliberately observe rejected combinations in isolation.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

SESSION = Path(sys.argv[1]).resolve()
# Exact transitive lists for these specific sources, including side effects.
READS = {"Tone": (), "Client": ("Tone",), "Facade": ("Tone", "Client")}


def choose(root, name):
    """The shadow directory precedes base. Record negative probes too."""
    for place in ("shadow", "base"):
        path = root / place / (name + ".olean")
        yield path
        if path.is_file():
            return
    raise FileNotFoundError(name)


def edges(root):
    for name, imports in READS.items():
        yield root / "base" / (name + ".lean")
        for dep in imports:
            yield from choose(root, dep)
        # Require the expected producer for each output, even the roots.
        yield from choose(root, name)


def read(paths):
    return [(p, p.read_bytes() if p.is_file() else None) for p in paths]


def measure(records):
    return len(records), sum(len(x) for _, x in records if x is not None)


def trial(root):
    base = root / "base"
    shadow = root / "shadow"
    base.mkdir()
    shadow.mkdir()
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(shadow), str(base), env["LEAN_PATH"]])

    def build(folder, *names):
        for name in names:
            subprocess.run(["lean", "-j1", "-EhasSorry", "-o", name+".olean", name+".lean"],
                           cwd=folder, env=env, check=True)

    def tone(folder, value):
        (folder / "Tone.lean").write_text(f"""class Tone where
  value : String
instance soft : Tone where
  value := "soft"
@[noinline] def current (x : String) : String := if x == "x" then "{value}" else "soft"
@[noinline] def act [Tone] (x : String) : String :=
  if x == "x" && Tone.value == "soft" then "{value}" else Tone.value
""")
        build(folder, "Tone")

    (base / "Client.lean").write_text("import Tone\ndef unused (x : String) := act x\n")
    (base / "Facade.lean").write_text("import Client\n")
    (base / "Other.lean").write_text("import Tone\ndef sibling := true\n")
    (root / "Provider.forms").write_text("""(library (Facade) (act) call)
(library (Init) (String) Text)
(def selected ((x Text)) Text (call x))
""")
    (root / "Main.forms").write_text("""(library (Examples ProjectEntry) (AuthorProject parseOne) parse)
(library (Examples ProjectEntry) (AuthorProject showOne) display)
(library (Init) (String) Text)
(from Provider selected execute)
(use Equal same Truth)
(def expected ((x Text) (y Text)) Truth (Equal Text y (execute x)))
(prove checked ((x Text)) (expected x (execute x)) (same Text (execute x)))
(library (Facade) (current) plainCall)
(def keep ((x Text)) Text (plainCall x))
(def live ((x Text) (y Text)) Truth (Equal Text y (keep x)))
(prove reflexive ((x Text)) (live x (keep x)) (same Text (keep x)))
(entry echo execute expected checked parse display)
(entry plain keep live reflexive parse display)
""")
    (root / "echo.expected").write_text("""Projects.P_Main.entry_echo
Projects.P_Provider.user_selected
Projects.P_Main.user_expected
Projects.P_Main.user_checked
AuthorProject.parseOne
AuthorProject.showOne
""")

    (root / "plain.expected").write_text("""Projects.P_Main.entry_plain
Projects.P_Main.user_keep
Projects.P_Main.user_live
Projects.P_Main.user_reflexive
AuthorProject.parseOne
AuthorProject.showOne
""")

    def direct(expected):
        # Resolution witness for these simple top-level module names.
        src = 'import Tone\n#eval act "x"\n'
        p = subprocess.run(["lean", "-j1", "-EhasSorry", "--stdin"],
                           env=env, input=src, capture_output=True, text=True, check=True)
        if json.loads(p.stdout) != expected:
            sys.exit("unexpected direct provider")
        print("direct", expected, flush=True)

    def observe(expected, current):
        p = subprocess.run(["python3", SESSION, root/"Main.forms", "echo", "plain"],
                           env=env, input='["echo","x"]\n["plain","x"]\n["echo","y"]\n["plain","y"]\n',
                           capture_output=True, text=True)
        if p.returncode:
            sys.exit(p.stdout + p.stderr)
        outputs = list(map(json.loads, p.stdout.splitlines()))
        if outputs != [["ok", expected], ["ok", current], ["ok", "soft"], ["ok", "soft"]]:
            sys.exit(f"unexpected replies {outputs}")
        print("observed", outputs, flush=True)

    tone(base, "first")
    build(base, "Client", "Facade", "Other")
    # The store owner records once immediately after a clean build from
    # the fixed templates. A later rescan cannot mint this evidence.
    def whole():
        return read(sorted([*base.iterdir(), *shadow.iterdir()]))

    def used():
        return read(edges(root))

    def selected():
        return read(dict.fromkeys(edges(root)))

    records = [fn() for fn in (whole, used, selected)]
    print("retained", list(map(measure, records)), flush=True)

    def check(label, want, trusted=True):
        fresh = [fn() for fn in (whole, used, selected)]
        result = ([x == y for x, y in zip(records, fresh, strict=True)]
                  if trusted else ["unknown"] * 3)
        print(label, result, list(map(measure, fresh)), flush=True)
        if result != want:
            sys.exit("wrong decision")

    check("same", [True]*3)
    observe("first", "first")
    (base / "Other.lean").write_text("import Tone\ndef sibling := false\n")
    build(base, "Other")
    check("extra", [False, True, True])
    direct("first")
    observe("first", "first")
    for part in ("lean", "olean"):
        path = base / ("Other." + part)
        path.write_bytes(dict(records[0])[path])
    check("restored", [True]*3)
    tone(shadow, "hidden")
    check("shadow", [False]*3)
    direct("hidden")
    observe("first", "hidden")
    for p in shadow.iterdir():
        p.unlink()
    tone(base, "second")
    check("provider", [False]*3)
    direct("second")
    observe("first", "second")
    build(base, "Client", "Facade", "Other")
    check("rebuilt", [False]*3)
    check("unrecorded", ["unknown"]*3, trusted=False)
    observe("second", "second")


with TemporaryDirectory() as tmp:
    trial(Path(tmp))
