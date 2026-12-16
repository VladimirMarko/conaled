"""Cross-check both environments via the public reader command."""
from pathlib import Path
import subprocess
import tempfile

if not __debug__:
    raise SystemExit("Replay requires Python assertions")

import assist
import forms


def check(first, second, expected=""):
    process = subprocess.run(["lean", "-j1", "-EhasSorry", "--run", "PairCheck.lean",
                              draft, full, first, second], capture_output=True, text=True)
    log = process.stdout + process.stderr
    assert expected in log and bool(process.returncode) == bool(expected), log
    print(expected or "both exact")


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    src = Path("choose.forms").read_text()
    proposal = src.replace("?late", "h").replace("?early", "q").replace("?saved", "r").encode()
    draft, full, proposal_dir, ordinary_dir, _ = assist.expand(proposal, root, "Expanded")
    check(proposal_dir, ordinary_dir)
    ordinary = full.read_bytes()
    changed = ordinary.replace(b" f q)", b" f p)")
    assert changed != ordinary
    alt = forms.translate(changed)
    other = assist.project(root, "other", alt, "Expanded")
    check(proposal_dir, other, "Expanded expansion mismatch at choose")
    wrong = assist.project(root, "wrong", alt)
    check(wrong, ordinary_dir, "Project expansion mismatch at choose")
    check(ordinary_dir, proposal_dir, "missing")
    full.write_bytes(changed)
    check(proposal_dir, ordinary_dir, "Project expansion mismatch at choose")
