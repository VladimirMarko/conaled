"""Exercise the file interface and the ordinary Lean exit."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    sys.exit("Run with Python assertions enabled")

for args, status in [([], 1), (["--help"], 0), (["start.need", "--detail"], 1)]:
    result = subprocess.run([sys.executable, "-B", "offer.py", *args], capture_output=True)
    assert result.returncode == status, result

start = Path("start.need").read_text()
index = "(choose field (succ (double x)))\n"
supply = "(supply field (t (double x)))\n"


def check(text, code, *options):
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / "draft.need"
        src.write_text(text)
        p = subprocess.run([sys.executable, "-B", "offer.py", src, *options],
                           capture_output=True, text=True)
        log = p.stdout + p.stderr
        assert p.returncode == code and src.read_text() == text, log
        return log


assert "missing field(x)" in check(start, 2)
assert "need B" in check(start + index, 2)
assert "checked blue" in check(start + index + supply, 0)
assert "red at" in check(start + index + supply, 0, "--detail", "red")
assert "cannot supply" in check(start + index + supply.replace("(double x)", "x"), 1)
assert "no declaration" in check(start + "(choose field x)", 1)
assert "expected an index" in check(start + index.replace("double x", "double n"), 1)
assert "duplicate" in check(start.replace("red", "blue"), 1)
assert "unknown" in check(start.replace("review blue", "review x"), 1)
assert "stale" in check(start, 1, "--revision", "old")
assert "checked blue" in check(start + index + "(supply field auto)", 0)
