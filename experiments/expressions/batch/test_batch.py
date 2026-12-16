"""Exercise complete proof proposals through CLI observations only."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile


def run(status, *args):
    p = subprocess.run([sys.executable, "-B", "batch.py", *args], capture_output=True, text=True)
    log = p.stdout + p.stderr
    print(log, end="")
    assert p.returncode == status, (p.returncode, args)
    return log


if not __debug__:
    raise RuntimeError("enable assertions")
with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    src, form, out = (root / s for s in ["src", "form", "out"])
    assert "usage:" in run(1, "choose.forms", "--template")
    assert "usage:" in run(0, "--help")
    original = Path("relay.forms").read_bytes()
    src.write_bytes(original)
    report = run(2, src, "--template", form)
    head = sha256(original).hexdigest()
    assert form.read_text() == f"{head}\n(left)\n(middle)\n(right)\n"
    assert report.count("A : SquareKit.Author.Small") == 1
    assert report.count("goal P y") == report.count("matches w") == 3
    left = "(left (along A P x y e v))"
    middle = "(middle w)"
    right = "(right (along A P x y e u))"
    ok = [left, middle, right]

    def put(entries):
        form.write_text(head + "\n" + "\n".join(entries) + "\n")

    def refuse(message, *args):
        assert message in run(1, src, form, out, *args)
        assert not out.exists()

    for entries, error in [([left, right], "missing"), (ok + [left], "duplicate"),
                           (ok + ["(extra w)"], "unknown"), (["(left w v)", middle, right], "line 2"),
                           ([left, "(middle guess)", right], "line 3"),
                           ([left, "(middle ?left)", right], "invalid word")]:
        put(entries)
        refuse(error)
    put(ok)
    src.write_bytes(original + b"\n")
    refuse("stale")
    src.write_bytes(original)
    put([left, "(middle u)", right])
    refuse("reopening ?middle", "--diagnose")
    put(ok[::-1])
    log = run(0, src, form, out, "--pin", "expected.forms")
    assert "guess => (P y)" in log and out.read_bytes() == Path("expected.forms").read_bytes()
    assert run(1, src, form, out)
    assert out.read_bytes() == Path("expected.forms").read_bytes()
    out.unlink()
    put(ok)
    run(0, src, form, out)
    assert out.read_bytes() == Path("expected.forms").read_bytes()
    out.unlink()
    put([left, "(middle (along A P x y e u))", right])
    refuse("intent mismatch", "--pin", "expected.forms")
    wild = root / "wild"
    wild.write_text(Path("expected.forms").read_text().replace("(P z) w (along", "(P z) ?wild (along"))
    assert "unprotected ?wild" in run(0, src, form, out, "--pin", wild)
    assert out.read_bytes() != Path("expected.forms").read_bytes()

    src = Path("under.forms")
    head = sha256(src.read_bytes()).hexdigest()
    log = run(2, src)
    assert log.count("additional v : P x") == 1 and log.count("guess pending") == 1
    assert "matches u v\n4:64 ?guess goal P x\nmatches u\n" in log
    out.unlink()
    put(["(inside v)", "(guess v)"])
    refuse("unknown name v")
    put(["(guess u)", "(inside v)"])
    assert "4:33 guess => (P x)" in run(0, src, form, out)
    out.unlink()

    src = Path("depends.forms")
    head = sha256(src.read_bytes()).hexdigest()
    assert "unknown target" in run(1, src)
    put(["(proof u)", "(prop (P x))"])
    run(0, src, form, out)
    assert "(pair (P x) (P x) u u)" in out.read_text()
    out.unlink()
    put(["(prop (Both (P x) (P x)))", "(proof u)"])
    error = " ".join(run(1, src, form, out).split())
    assert "joint check" in error and not out.exists()
    assert ("user_u has type user_P user_x but is expected to have type "
            "SquareKit.Author.Both (user_P user_x) (user_P user_x)") in error

    src = root / "siblings"
    src.write_text("""(use Small Truth Both pair)
(prove twins ((A Small) (P (all ((a A)) Truth)) (x A) (y A))
  (Both (all ((v (P x))) (P x)) (all ((v (P y))) (P y)))
  (pair (all ((v (P x))) (P x)) (all ((v (P y))) (P y))
    (fn ((v (P x))) ?a) (fn ((v (P y))) ?b)))
""")
    head = sha256(src.read_bytes()).hexdigest()
    log = run(2, src)
    assert "additional v : P x" in log and "additional v : P y" in log
    put(["(a v)", "(b v)"])
    run(0, src, form, out)
    assert out.read_text().count("))) v)") == 2
