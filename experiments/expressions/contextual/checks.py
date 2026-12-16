"""Run the public commands in an isolated output directory."""
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile


def run(status, *args):
    result = subprocess.run([sys.executable, "-B", "goals.py", *args],
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    assert result.returncode == status, args
    return result.stdout


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    source = Path("open.forms")
    text = source.read_text()
    report = run(2, source)
    assert "5:38 ?left" in report and "?right" in report
    assert "P x" in report and "matches u v" in report
    mixed = root / "mixed.forms"
    mixed.write_text(text.replace("?left", "?guess"))
    both = run(2, mixed)
    assert "5:38 ?guess goal P x" in both
    assert [line for line in both.splitlines() if "guess pending" in line] == [
        "5:9 guess pending ordinary expansion"]
    revision = report.splitlines()[0].split()[-1]
    first = root / "one.forms"
    assert "?left" in run(1, source, revision, "left", "e", first)
    assert not first.exists()
    run(2, source, revision, "left", "u", first)
    assert first.read_text() == text.replace("?left", "u")
    last = root / "both.forms"
    assert "stale" in run(1, first, revision, "right", "v", last)
    assert not last.exists()
    current = run(2, first).splitlines()[0].split()[-1]
    pin = root / "review.forms"
    pin.write_text(text.replace("?left", "u").replace("guess", "(P y)"))
    closed = run(0, first, current, "right", "v", last, "--pin", pin)
    assert "guess => (P y)" in closed and "intent matched" in closed
    assert last.read_text() == pin.read_text().replace("?right", "v")
    wrong = root / "wrong.forms"
    wrong.write_text(last.read_text().replace(" e u", " e v"))
    rejected = run(1, wrong, "--pin", pin)
    assert "checked ordinary" in rejected and "intent mismatch" in rejected
    for term in ["u v", "u)(use v", "?fresh", "guess"]:
        run(1, source, revision, "left", term, root / "no")
    for bad in [text.replace("?right", "?left"), text.replace("P y", "P v"),
                text.replace("along A", "oops A")]:
        wrong.write_text(bad)
        run(1, wrong)
    nested = root / "nested.forms"
    nested.write_text("""(use Small Truth)
(prove identity ((A Small) (P (all ((x A)) Truth)))
    (all ((y A) (u (P y))) (P y))
    (fn ((y A) (u (P y))) ?proof))
""")
    assert "matches u" in run(2, nested)
    disturbed = root / "disturbed.forms"
    disturbed.write_text(text.replace("(u (P x)) (v (P x))", "(v (P x)) (u (P x))"))
    assert "stale" in run(1, disturbed, revision, "left", "u", root / "no")
    assert not (root / "no").exists()
    assert "guess pending" in report

    relay = Path("relay.forms")
    report = run(2, relay)
    assert report.count("goal P y") == report.count("matches w") == 3
    expected = Path("expected.forms")
    for name, term, status in [("left", "(along A P x y e v)", 2), ("middle", "w", 2),
                               ("right", "(along A P x y e u)", 0)]:
        rev = next(line.split()[-1] for line in report.splitlines() if line.startswith("revision "))
        target = root / f"{name}.forms"
        report = run(status, relay, rev, name, term, target,
                     *(["--pin", expected] if status == 0 else []))
        relay = target
    assert relay.read_bytes() == expected.read_bytes()
    wrong.write_text(expected.read_text().replace("(along A P x y e v)", "w"))
    result = run(1, wrong, "--pin", expected)
    assert "checked ordinary" in result and "intent mismatch" in result
    run(1)
    assert "written revision " + hashlib.sha256(expected.read_bytes()).hexdigest() in report
    disturbed.write_text(text + "(use same)\n")
    assert "imports first" in run(1, disturbed)
