"""Cross the proof of fusion with optional argument reconstruction."""
from pathlib import Path
import re
import subprocess
import sys
from time import perf_counter

from forms import forms, translate

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1])


def read(path, stop=None):
    text = (HERE / path).read_text()
    if stop:
        text = text[:text.index(stop)]
    return [form for _, form in forms(text)]


def show(x):
    return x if isinstance(x, str) else "(" + " ".join(map(show, x)) + ")"


def save(path, entries):
    path.write_text("".join(show(entry) + "\n" for entry in entries))
    return path


def assist(name, draft, ref, expected=None):
    target = OUT / name
    cmd = [sys.executable, OUT / "support/assist.py", draft, target, "--reference", ref]
    result = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(name, result.stdout.rstrip(), flush=True)
    if expected:
        if not result.returncode or expected not in result.stdout:
            raise RuntimeError(f"expected {expected}")
    else:
        result.check_returncode()
        raw = (target / "expanded.forms").read_bytes()
        if translate(raw) != (target / "ordinary/Project.lean").read_bytes():
            raise RuntimeError("ordinary replay drift")


def plain(name, ref):
    root = OUT / name
    root.mkdir()
    (root / "Project.lean").write_bytes(translate(ref.read_bytes()))
    for step, args, cwd in [
        ("build", ["-o", "Project.olean", "Project.lean"], root),
        ("check", ["--run", "Inspect.lean", ref, ref, root], OUT / "support"),
    ]:
        start = perf_counter()
        with (root / (step + ".log")).open("w") as log:
            subprocess.run(["lean", "-j1", "-EhasSorry", *args], cwd=cwd, check=True, stdout=log,
                           stderr=subprocess.STDOUT)
        print(name, step, round(perf_counter() - start, 3), flush=True)


def measure(name, term):
    text = show(term)
    ids = re.findall("[A-Za-z0-9]+", text)
    print(name, len(text), len(ids), ids.count("guess"))


def comparison(route):
    project = (read("../semigroups/laws.forms") + read("../semigroups/clients.forms")
               + read("../finite/finite.forms", "(prove finiteComplete"))
    if route == "generators":
        idx = next(i for i, x in enumerate(project) if x[1] == "fusion")
        project[idx][-1], = read("generators.forms")
        project[idx:idx] = read("unique.forms")
    ref = save(OUT / (route + ".forms"), project)
    plain(route, ref)
    alternatives = dict(read("short.forms"))
    for entry in project:
        name = entry[1]
        key = route if name == "fusion" else name
        if key in alternatives:
            measure(name, entry[-1])
            entry[-1] = alternatives[key]
            measure(name, entry[-1])
    draft = save(OUT / (route + "-draft.forms"), project)
    assist(route + "-short", draft, ref)


def change(route):
    project = read("../semigroups/laws.forms")
    predicate, theorem, (_, direct), (_, first), (_, second) = read("changed.forms")
    if route == "generators":
        project += read("unique.forms")
        theorem[-1] = direct
    project += [predicate, theorem]
    name = route + "-change"
    ref = save(OUT / (name + ".forms"), project)
    plain(name + "-plain", ref)
    measure(name, theorem[-1])
    theorem[-1] = first if route == "induction" else second
    measure(name, theorem[-1])
    draft = save(OUT / (name + "-draft.forms"), project)
    assist(name, draft, ref)


def distinct():
    imports, law, theorem, (_, short) = read("distinct.forms")
    project = [imports, law, theorem]
    ref = save(OUT / "cancel.forms", project)
    plain("cancel-plain", ref)
    measure("cancel", theorem[-1])
    theorem[-1] = short
    measure("cancel", short)
    draft = save(OUT / "cancel-draft.forms", project)
    assist("cancel", draft, ref)


def controls():
    # Duplicate the hypothesis, then redirect only the second use of it.
    original = (OUT / "induction.forms").read_text()
    draft = (OUT / "induction-draft.forms").read_text()
    law = "(keep (Preserves (NonemptyWord X) A (glue X) operation obs))"

    def twin(name, text, choice):
        if text.count(law) != 1 or text.count(" keep q)") != 1:
            raise ValueError("expected one preservation parameter and one use at q")
        text = text.replace(law, law + " " + law.replace("keep", "other"))
        path = OUT / (name + ".forms")
        path.write_text(text.replace(" keep q)", f" {choice} q)"))
        return path

    original_ref = twin("first", original, "keep")
    chosen_ref = twin("second", original, "other")
    swapped = twin("swapped", draft, "other")
    assist("swap", swapped, original_ref, "reference mismatch at recover")
    assist("reselected", swapped, chosen_ref)
    # Compare the original draft against a consistently changed expansion and object.
    requested = twin("requested", draft, "keep")
    cmd = ["lean", "-j1", "-EhasSorry", "--run", "Inspect.lean", requested,
           OUT / "reselected/expanded.forms", OUT / "reselected/ordinary"]
    result = subprocess.run(cmd, cwd=OUT / "support", text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if not result.returncode or "expansion mismatch at recover" not in result.stdout:
        raise RuntimeError(result.stdout)
    print("draft rejects reselection at recover")
    unknown = twin("unknown", draft, "guess")
    assist("unknown", unknown, original_ref, "placeholder")
    head = OUT / "head.forms"
    head.write_text("(use Small Equal)\n(prove bad ((A Small) (x A)) (Equal A x x) (guess A x))")
    assist("head", head, original_ref, "line 2: bad expects guess only in proof arguments")

    # The inferred composition computes the right value with different syntax.
    changed = (OUT / "generators-change-draft.forms").read_text()
    chain = "(chain guess (v (w (forkOf X l m))) guess (g (v (w l)) (v (w m)))"
    if changed.count(chain) != 1:
        raise ValueError("expected a single pinned join")
    more = OUT / "unpinned.forms"
    more.write_text(changed.replace(chain, "(chain guess guess guess guess"))
    assist("unpinned", more, OUT / "generators-change.forms", "reference mismatch at change")


for method in ("induction", "generators"):
    comparison(method)
    change(method)
distinct()
controls()
