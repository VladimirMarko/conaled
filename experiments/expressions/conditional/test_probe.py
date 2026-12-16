from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Replay requires Python assertions")


def run(code, *args):
    r = subprocess.run([sys.executable, "-B", "conditional.py", *args],
                       capture_output=True, text=True)
    log = r.stdout + r.stderr
    print(log.strip())
    assert r.returncode == code and "Traceback" not in log, log
    return log


with tempfile.TemporaryDirectory() as tmp:
    src = Path("depends.forms")
    rows = Path(tmp) / "choices"
    head = sha256(src.read_bytes()).hexdigest()
    run(2, src, "--start", rows)
    assert rows.read_text() == head + "\n"
    rows.write_text(head + "\n(prop (P x))\n")
    log = run(2, src, rows)
    assert "conditional" in log and "?proof goal P x" in log and "matches u" in log
    assert "4:21 ?proof" in log
    assert "unknown target" in run(1, src)
    rows.write_text(head + "\n(proof u)\n")
    assert "4:9 ?prop goal Prop" in run(2, src, rows)
    rows.write_text(head + "\n(prop (Both (P x) (P x)))\n")
    assert "Type mismatch" in run(1, src, rows)
    rows.write_text(head + "\n(prop (P x))\n(proof u)\n")
    assert "complete submission" in run(1, src, rows)
    out = Path(tmp) / "out"
    run(0, src, rows, out)
    assert "(pair (P x) (P x) u u)" in out.read_text()

    out.unlink()
    src = Path("exercise.forms")
    head = sha256(src.read_bytes()).hexdigest()
    prop = "(prop (P y))"
    proof = "(proof (along A P x y e v))"
    last = "(last (along A P y z f q))"

    def put(*items):
        rows.write_text("\n".join([head, *items]) + "\n")

    for items, failure in [
        ([proof, proof], "duplicate"),
        (["(new p)"], "unknown"),
        (["(proof guess)"], "explicitTerm"),
    ]:
        put(*items)
        assert failure in run(1, src, rows)
    rows.write_text("old\n" + prop)
    assert "stale" in run(1, src, rows)
    wrong_prop = "(prop (P x))"
    wrong_proof = "(proof u)"
    put(wrong_prop, wrong_proof, last)
    run(1, src, rows, out)
    assert not out.exists()
    put(wrong_prop, last)
    assert "blocked draft" in run(1, src, rows)
    put(wrong_proof, last)
    assert "?prop goal Prop" in run(2, src, rows)
    put(prop, wrong_proof, last)
    run(1, src, rows, out)
    assert not out.exists()
    put(last)
    assert "unknown target" in run(1, src, rows)
    put(proof, last)
    a = run(2, src, rows)
    put(last, proof)
    assert a.split("conditional inspection")[-1] == run(2, src, rows).split("conditional inspection")[-1]
    stale = "(proof (along A P x y e u))"
    put(prop, stale)
    assert "?last goal P z" in run(2, src, rows)
    put(prop, stale, last)
    run(0, src, rows, out)
    assert out.read_bytes() != Path("expected.forms").read_bytes()
    out.unlink()
    assert "intent mismatch" in run(1, src, rows, out, "--pin", "expected.forms")
    assert not out.exists()
    put(last, proof, prop)
    run(0, src, rows, out, "--pin", "expected.forms")
    assert out.read_bytes() == Path("expected.forms").read_bytes()

    previous = Path(tmp) / "previous"
    subprocess.run([sys.executable, "-B", "batch.py", src, rows, previous], check=True)
    assert previous.read_bytes() == out.read_bytes()
