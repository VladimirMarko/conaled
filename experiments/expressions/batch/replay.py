"""Compare edits at the command boundary, including rejected work."""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def revision(path):
    return sha256(path.read_bytes()).hexdigest()


def run(status, tool, *args):
    script = checkout / "scripts/forms.py" if tool == "check" else Path(tool + ".py")
    command = [sys.executable, "-B", script]
    if tool == "check":
        command.append("check")
    log = scratch / "lean"
    log.write_text("")
    result = subprocess.run([*command, *args], cwd=checkout if tool == "check" else Path.cwd(),
                            env=dict(os.environ, PYTHONPATH=str(scratch), CHARGE=str(log)),
                            capture_output=True)
    data = result.stdout + result.stderr
    rows = log.read_text().splitlines()
    print(tool, result.returncode, len(rows), len(data), data.count(b"A : SquareKit.Author.Small"))
    assert result.returncode == status and rows, data.decode()
    return data.decode()


if not __debug__:
    raise RuntimeError("enable assertions")
checkout = Path(sys.argv[1]).resolve()
source = Path("choose.forms")
answer = Path("chosen.forms")
with tempfile.TemporaryDirectory() as tmp:
    scratch = Path(tmp)
    shutil.copy("count.py", scratch / "sitecustomize.py")
    assert "Application type mismatch" in run(1, "check", Path("rejected.forms").resolve())
    run(0, "check", answer.resolve())
    form, out = scratch / "fills", scratch / "out"
    display = run(2, "batch", source, "--template", form)
    assert display.count("additional h : P y") == 1
    assert "matches r s h" in display and "matches p q" in display and "matches r s\n" in display
    template = form.read_text()
    assert template == revision(source) + "\n(late)\n(early)\n(saved)\n"
    edits = template.replace("(late)", "(late h)").replace("(saved)", "(saved r)")
    form.write_text(edits.replace("(early)", "(early r)"))
    for options in [[], ["--diagnose"]]:
        result = run(1, "batch", source, form, out, *options)
        assert "joint check" in result and not out.exists()
        assert ("reopening ?early" in result) == bool(options)
    form.write_text(edits.replace("(early)", "(early q)"))
    assert "guess => (P y)" in run(0, "batch", source, form, out)
    assert out.read_bytes() == answer.read_bytes()
    run(2, "goals", source)
    past = scratch / "late"
    run(2, "goals", source, revision(source), "late", "h", past)
    nxt = scratch / "early"
    run(1, "goals", past, revision(past), "early", "r", nxt)
    assert not nxt.exists()
    run(2, "goals", past, revision(past), "early", "q", nxt)
    end = scratch / "end"
    run(0, "goals", nxt, revision(nxt), "saved", "r", end)
    assert end.read_bytes() == answer.read_bytes()
