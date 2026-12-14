"""Test generated selectors against an independently specified witness."""
from pathlib import Path
import subprocess
import sys
import tempfile

from trial import FORMS, LIBRARY, SPEC, HERE as BINDING, lean, replace


HERE = Path(__file__).resolve().parent
COMMON = ("Sharp", "Typed", "Source", "Inspector", "InspectMany")


def build(work):
    for mod in COMMON:
        source = HERE / f"{mod}.lean"
        if mod == "Inspector":
            source = BINDING / "Inspector.lean"
        (work / source.name).write_bytes(source.read_bytes())
        lean(work, mod)


def changed(work):
    (work / "Examples").mkdir()
    for path in Path(".lake/build/lib/lean/Examples").iterdir():
        if path.name.split(".")[0] not in (LIBRARY.stem, SPEC.stem):
            (work / "Examples" / path.name).symlink_to(path.resolve())
    # Agree at both probe values 2 and 3, change 1.
    (work / LIBRARY).write_text(replace(LIBRARY.read_text(), "x.val % 2",
                                       "if x.val = 1 then 0 else x.val % 2"))
    (work / SPEC).write_bytes(SPEC.read_bytes())
    lean(work, LIBRARY.with_suffix(""))
    lean(work, SPEC.with_suffix(""))
    build(work)


def check(work, tag, policy, reject=None):
    cmd = ("import InspectMany\nimport Pick\nimport Expected\n"
           "open SelectionTrial.Many Trial\n"
           "run_cmd inspect names target ``AuthorText.sourceHex ``AuthorText.user_pick ")
    (work / f"{tag}.lean").write_text(cmd + policy + "\n")
    out = lean(work, tag, reject)
    if not reject and "matches selector" not in out:
        raise RuntimeError(out)


def run(root):
    build(root)
    for name in ("original", "alpha", "value", "explicit", "switch", "proof", "insert", "erased",
                 "dependency", "stamp", "spelling"):
        case(root, name)


def case(root, name):
    work = root / name
    work.mkdir()
    if name == "dependency":
        changed(work)
    else:
        for m in COMMON:
            (work / f"{m}.olean").symlink_to((root / f"{m}.olean").resolve())
    text = (HERE / "pick.forms").read_text()
    expected = (HERE / "Expected.lean").read_text()
    if name == "alpha":
        text = text.replace("bb", "middle").replace("hb", "good")
        expected = expected.replace('"bb","hb"', '"middle","good"')
    if name in ("value", "explicit"):
        text = replace(text, "(evenOdd (checked bb hb))", "(checked bb hb)")
        expected = replace(expected, ".parity", ".value")
    src = work / "pick.forms"
    src.write_text(text)
    raw = subprocess.check_output([sys.executable, FORMS, "emit", src]).decode()
    edits = {"switch": "user_cc user_hc", "proof": "user_bb user_hc",
             "insert": "user_bb (id user_hb)"}
    if name in edits:
        raw = replace(raw, "user_bb user_hb)", edits[name] + ")")
    if name == "spelling":
        raw = raw.replace("user_bb", "user_middle")
    if name == "explicit":
        body = "(_root_.SquareKit.Author.«checked» user_bb user_hb)"
        raw = replace(raw, body, f"(Fin.val {body})")
    if name == "stamp":
        raw = replace(raw, text.encode().hex(), "00")
    if name == "erased":
        raw = raw[:raw.index(" (user_cc :")] + raw[raw.index(" : _root_.SquareKit.Author.«Number» :="):]
    (work / "Pick.lean").write_text(raw)
    replay = subprocess.run([sys.executable, FORMS, "replay", src, work / "Pick.lean"],
                            capture_output=True, text=True)
    (work / "replay.log").write_text(replay.stdout + replay.stderr)
    if name in ("original", "alpha", "value", "dependency"):
        replay.check_returncode()
    elif replay.returncode != 1 or "stale translation" not in replay.stderr:
        raise RuntimeError("wrong replay verdict for " + name)
    if name == "proof":
        lean(work, "Pick", "type mismatch")
        print(name, "rejected at elaboration", flush=True)
        return
    lean(work, "Pick")
    (work / "Expected.lean").write_text(expected)
    lean(work, "Expected")
    (work / "Witness.lean").write_bytes((HERE / "Witness.lean").read_bytes())
    bad = name in ("switch", "dependency", "erased")
    lean(work, "Witness", "type mismatch" if bad else None)
    if name == "dependency":
        (work / "Changed.lean").write_bytes((HERE / "Changed.lean").read_bytes())
        lean(work, "Changed")
    if name == "original":
        (work / "Controls.lean").write_bytes((HERE / "Controls.lean").read_bytes())
        lean(work, "Controls")
    reasons = {"switch": "parity mismatch", "dependency": "import changed",
               "insert": "parity mismatch", "erased": "type mismatch",
               "stamp": "source mismatch", "spelling": "binder mismatch",
               "value": "projection disabled", "explicit": "projection disabled"}
    check(work, "Exact", "{}", reasons.get(name))
    policy = {"explicit": "{projection := true}", "value": "{projection := true}", "stamp": "{bytes := false}",
              "spelling": "{binders := false}"}
    if name in policy:
        check(work, "Relaxed", policy[name])
    print(name, "semantic", not bad, "structural", reasons.get(name, "ok"), flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp))
