"""Run the public translator on each surface and on a changed dependency."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    sys.exit("run with assertions enabled")


def run(path, out, code=0):
    p = subprocess.run([sys.executable, "-B", "surface.py", path, out],
                       capture_output=True, text=True)
    assert p.returncode == code, (path, p.stdout, p.stderr)
    return p.stdout + p.stderr


with tempfile.TemporaryDirectory() as pending:
    tmp = Path(pending)
    for mode in ["slean", "alike"]:
        start = Path("Corpus." + mode)
        text = start.read_text()
        out = tmp / (mode + ".lean")
        assert "again" in run(start, out)
        changed = tmp / start.name
        changed.write_text(text.replace("v p q u)", "v q p u)"))
        refused = tmp / "Wrong.lean"
        assert "expected" in run(changed, refused, 1) and not refused.exists()
        changed.write_text(text.replace("transport B q (transport B p u)", "u"))
        assert "expected" in run(changed, refused, 1)
        # A new implicit point in v is not determined at its old call site.
        changed.write_text(text.replace("{x y z : A}", "{x y z extra : A}", 1))
        assert "determined endpoints" in run(changed, refused, 1)
        changed.write_text(text.replace("jBeta", "renamed"))
        assert "renamed" in run(changed, tmp / ("new" + mode + ".lean"))
    assert (tmp / "slean.lean").read_bytes() == (tmp / "alike.lean").read_bytes()

    for control, reason in [
        ("eta", "multiple matches"),
        ("k", "no fixed-loop K"),
        ("w", "dependent sums"),
    ]:
        changed = tmp / "New.alike"
        changed.write_text(Path("Corpus.alike").read_text() + Path(control + ".part").read_text())
        assert reason in run(changed, refused, 1) and not refused.exists()
