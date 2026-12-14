"""Replay a selected declaration under independent semantic and syntax checks."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
FORMS = Path("scripts/forms.py")
LIBRARY = Path("Examples/ExpressionLibrary.lean")
SPEC = Path("Examples/SelectorSource.lean")


def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected one occurrence of {old!r}")
    return text.replace(old, new)


def lean(work, module, failure=None):
    path = work / module
    env = dict(os.environ, LEAN_PATH=str(work) + os.pathsep + os.environ["LEAN_PATH"])
    cmd = ["lean", "-EhasSorry", "-j1", "-R", work, "-o",
           path.with_suffix(".olean"), path.with_suffix(".lean")]
    run = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    output = run.stdout
    path.with_suffix(".log").write_text(output)
    if failure is None:
        if run.returncode:
            raise RuntimeError(output)
    elif run.returncode != 1 or failure not in output:
        raise RuntimeError(f"expected rejection containing {failure!r}\n{output}")
    return output


def trial(root, name, *, side="outer", observation="parity", edit=None,
          reject=None, semantic=True, changed_import=False):
    work = root / name
    work.mkdir()
    source = (HERE / "pick.forms").read_bytes().decode()
    if observation == "value":
        source = replace(source, "(evenOdd (checked x h))", "(checked x h)")
    if side == "inner":
        source = replace(source, "(checked x h)", "(checked y k)")
    path = work / "pick.forms"
    path.write_bytes(source.encode())

    if changed_import:
        (work / "Examples").mkdir()
        # The first Examples directory in LEAN_PATH must also resolve its siblings.
        for item in Path(".lake/build/lib/lean/Examples").iterdir():
            if item.name.split(".")[0] not in (LIBRARY.stem, SPEC.stem):
                (work / "Examples" / item.name).symlink_to(item.resolve())
        (work / LIBRARY).write_text(replace(LIBRARY.read_text(), "x.val % 2", "x.val % 3 % 2"))
        (work / SPEC).write_bytes(SPEC.read_bytes())
        lean(work, LIBRARY.with_suffix(""))
        lean(work, SPEC.with_suffix(""))

    translator = FORMS
    if name == "rebound":
        translator = work / "faulty.py"
        translator.write_text(replace(FORMS.read_text(), "return env[expr]",
                                      'return env[{"x":"y", "h":"k"}.get(expr, expr)]'
                                      ' if "k" in env else env[expr]'))
    emitted = subprocess.check_output([sys.executable, translator, "emit", path]).decode()
    if edit:
        emitted = replace(emitted, *edit)
    target = work / "Pick.lean"
    target.write_text(emitted)
    if name == "rebound":
        with (work / "faulty.log").open("w") as out:
            subprocess.run([sys.executable, translator, "replay", path, target],
                           stdout=out, stderr=subprocess.STDOUT, check=True)
    evidence = lean(work, "Pick")
    if "'AuthorText.user_pick' does not depend on any axioms" not in evidence:
        raise RuntimeError(evidence)
    meaning = (HERE / "Meaning.lean").read_text()
    (work / "Meaning.lean").write_text(replace(meaning, "⟨.outer,.parity⟩",
                                              f"⟨.{side},.{observation}⟩"))
    lean(work, "Meaning", None if semantic else "Tactic `rfl` failed")
    if not semantic:
        (work / "Counterexample.lean").write_bytes((HERE / "Counterexample.lean").read_bytes())
        lean(work, "Counterexample")
    if changed_import:
        (work / "Outside.lean").write_bytes((HERE / "Outside.lean").read_bytes())
        lean(work, "Outside")
    (work / "Inspector.lean").write_bytes((HERE / "Inspector.lean").read_bytes())
    lean(work, "Inspector")
    cmd = ('import Inspector\nimport Pick\n'
           '#eval AuthorText.user_pick 2 (by decide) 3 (by decide)\n'
           'run_cmd SelectionTrial.inspect (include_str "pick.forms") '
           '``AuthorText.sourceHex ``AuthorText.user_pick ')
    if observation == "value":
        (work / "Strict.lean").write_text(cmd + "false\n")
        lean(work, "Strict", "projection unavailable")
    (work / "Inspect.lean").write_text(cmd + ("true" if observation == "value" else "false") + "\n")
    result = lean(work, "Inspect", reject)
    if reject is None and "selector matches" not in result:
        raise RuntimeError(result)
    expected = (3 if side == "inner" else 2) if observation == "value" else (
        1 if side == "inner" or name == "rebound" else 0)
    if str(expected) not in result.splitlines():
        raise RuntimeError(f"expected {expected} at (2, 3)\n{result}")
    print(name, "at (2, 3)", expected, "semantic", semantic, "structural",
          reject or "ok", flush=True)


def run(root):
    trial(root, "outer")
    trial(root, "rebound", reject="parity body mismatch", semantic=False)
    trial(root, "inner", side="inner")
    trial(root, "projection", observation="value")
    trial(root, "projectionInner", side="inner", observation="value")
    trial(root, "proof", edit=("user_x user_h)", "user_x (id user_h))"),
          reject="parity body mismatch")
    trial(root, "signature", edit=("(user_x : _root_.SquareKit.Author.«Number»)", "(user_x : Nat)"),
          reject="statement mismatch")
    trial(root, "source", edit=('sourceHex : String := "', 'sourceHex : String := "00'),
          reject="source mismatch")
    trial(root, "dependency", changed_import=True, semantic=False,
          reject="import changed SquareKit.Author.evenOdd")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as base:
        run(Path(base))
