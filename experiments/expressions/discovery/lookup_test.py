"""Public query controls."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys


def run(*args, code=2):
    result = subprocess.run([sys.executable, "-B", "lookup.py", *args],
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="")
    assert result.returncode == code
    return result.stdout


with TemporaryDirectory() as tmp:
    trial = Path(tmp) / "enclosure.forms"
    enclosure = Path("enclosure.forms").read_text().split("(prove example")[0]
    enclosure = enclosure.replace("(use Expr", "(use Truth Expr").replace(
        "(b Box)", """(matches (all ((a Rational) (b Rational)) Truth))
    (ignored (all ((t Rational)) (matches (point p t) (point q t))))
    (b Box)""")
    trial.write_text(enclosure.replace("(enclose p b x h)", "?inner"))
    long_context = run(trial, "inner")
    assert "h : SquareKit.Author.Inside b x" in long_context
    assert "\nmatches\nselected " in long_context
    assert "matches h" not in long_context and "(enclose p b x h)" in long_context

out = run("relay.forms", "middle")
assert "Examples.ExpressionLibrary" in out and "?middle goal P y" in out
assert "matches w" in out
for name in ["u", "v"]:
    assert "(along A P x y e " + name + ")" in out
assert "needs Equal A y y" in out


blocked = run("TestChoice.forms", "goal")
assert "needs Equal A x y" in blocked and "(along " not in blocked
hit = run("Option.forms", "left")
assert "(branches A P p s i)" in hit and "(branches A P q s i)" in hit
with TemporaryDirectory() as tmp:
    trial = Path(tmp) / "test.forms"
    original = Path("TestChoice.forms").read_text()
    trial.write_text(original.replace("?goal", "?guess"))
    assert "guess count 1" in run(trial, "guess", "--mode", "inspect")
    trial.write_text(original.replace("A y x", "A x y"))
    repaired = run(trial, "goal")
    assert "(along A P x y e u)" in repaired
    trial.write_text(trial.read_text().replace("pair along", "along pair"))
    digest = repaired.splitlines()[0].split()[-1]
    assert "stale" in run(trial, "goal", "--revision", digest, code=1)
    assert "use 5 SquareKit.Author.along" in run(trial, "goal")
    trial.write_text(trial.read_text().replace("along ", ""))
    assert "SquareKit.Author.along" not in run(trial, "goal")
assert "cut" in run("Limit.forms", "answer")

exercise = Path("exercise.forms")
expected = Path("expected.forms")
assert exercise.read_text().replace(
    "?lifted", "(congruence2 A f x y z w t u)").replace(
    "?saved", "s").replace("guess", "(Equal A (f x y) (f z w))") == expected.read_text()
logs = Path("observations")
logs.mkdir()
for mode in ["inspect", "bounded", "native"]:
    for site in ["lifted", "saved"]:
        log = run(exercise, site, "--mode", mode)
        (logs / f"{mode}-{site}").write_text(log)
        if site == "saved":
            assert "matches s t" in log
        elif mode == "bounded":
            assert "Examples.FreeAlgebraLibrary" in log
            assert "(Equal A (f x y)) x (f z w) needs Equal A x (f z w)" in log
            for x in "st":
                for y in "uv":
                    assert f"(congruence2 A f x y z w {x} {y})" in log

for name in ["Manual.forms", "Both.forms", "expected.forms"]:
    subprocess.run([sys.executable, "-B", "goals.py", name], check=True)
for a in "st":
    for b in "uv":
        candidate = logs / f"{a}{b}.forms"
        candidate.write_text(expected.read_text().replace(" z w t u)", f" z w {a} {b})"))
        assert (candidate.read_bytes() == expected.read_bytes()) == (a == "t" and b == "u")
        subprocess.run([sys.executable, "-B", "goals.py", candidate], check=True)
