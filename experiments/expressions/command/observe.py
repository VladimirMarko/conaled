"""Independent byte and exit-code observations of AuthorProject.run."""
from pathlib import Path
import subprocess
import sys

LEAN = ["lean", "-j2", "-EhasSorry"]
WORD_CASES = [[], [""], ["-", "-"], ["", "0"], ["2", "1"], ["0", "1x"],
              ["0", "1", "extra"], ["0", "1"], ["1", "0"], ["-", "10"],
              ["101", "00"], ["0", "0"], ["1", "λ"]]
SENSOR_CASES = [[], [""], ["0"], ["1"], ["2"], ["3"], ["4"], ["00"], ["1", "2"]]


def error(message):
    return 1, b"", (message + "\n").encode()


def expect(kind, args):
    if kind == "sensor":
        if args not in [["0"], ["1"], ["2"], ["3"]]:
            return error("expected one reading from 0 to 3")
        line = "1" if args == ["3"] else "0"
    else:
        if len(args) != 2:
            return error("expected two bit words")
        if any(s != "-" and (not s or set(s) - set("01")) for s in args):
            return error("expected bit words")
        x, y = ("" if s == "-" else s for s in args)
        if kind == "words":
            line = "result " + (x + y + x + x + y or "-") + "\nsaved 11"
        else:
            line = (x + y)[:1] or "-"
    return 0, (line + "\n").encode(), b""


def invoke(args):
    proc = subprocess.run([*LEAN, "--run", "Run.lean", *args], capture_output=True)
    return proc.returncode, proc.stdout, proc.stderr


def launch(root, term):
    Path("Run.lean").write_text(f"import Changes\ndef main := AuthorProject.run ({term})\n")
    subprocess.run([*LEAN, "-o", "Run.olean", "Run.lean"], check=True)
    Path("Verify.lean").write_text(
        "import Run\n"
        f"run_cmd unless WordCommand.links (← Lean.getEnv) `{root} do "
        'throwError "wrong provider"\n')
    check = subprocess.run([*LEAN, "Verify.lean"], capture_output=True)
    if check.returncode:
        assert b"wrong provider" in check.stdout + check.stderr, check
        return False
    return True


def measure(kind, root):
    assert launch(root, root)
    cases = SENSOR_CASES if kind == "sensor" else WORD_CASES
    for args in cases:
        result = invoke(args)
        assert result == expect(kind, args), (kind, args, result, expect(kind, args))
    print(kind, len(cases), "linked and matched")
    if kind == "sensor":
        return
    for name in ["swapped", "stale", "other"]:
        assert not launch(root, f"WordCommand.{name} {root}")
        args = ["0", "1"]
        observed = invoke(args)
        assert observed == expect(kind, ["-", "-"] if name == "stale" else args[::-1])
        assert observed != expect(kind, args)
        print(kind, name, "unlinked and distinguished", observed)
    if kind == "ordinary":
        assert not launch(root, "WordCommand.alternate")
        for args in cases:
            assert invoke(args) == expect(kind, args)
        print(kind, "alternate unlinked, all observations matched")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("requires assertions")
    measure("ordinary", "WordCommand.ordinary")
    measure("words", "Projects.P_Pair.entry_words")
    measure("sensor", "Projects.P_Alarm.entry_sensor")
