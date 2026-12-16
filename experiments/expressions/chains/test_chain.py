"""Controls at the file/command boundary."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def query(source, *args, site="wanted", code=2):
    p = subprocess.run([sys.executable, "-B", "chain.py", source, site, *args],
                       text=True, capture_output=True)
    print(p.stdout, p.stderr, sep="", end="")
    assert p.returncode == code, (p.returncode, source, args)
    return p.stdout + p.stderr


assert "usage:" in query("Fork.forms", "--limit", "bad", code=1)
assert "usage:" in query("Fork.forms", "--help", code=0)

reverse = query("TestChoice.forms", site="goal")
for name in "uv":
    assert f"(along A P x y (symmetry A y x e) {name})" in reverse
assert "Examples.FreeAlgebraLibrary" in reverse


def terms(log):
    return [s[5:] for s in log.splitlines() if s.startswith("term ")]


def check(file, keys, term, expected):
    with tempfile.TemporaryDirectory() as tmp:
        checked = Path(tmp) / "check.forms"
        checked.write_text(Path(file).read_text().replace("?wanted", term))
        result = subprocess.run([sys.executable, "-B", "goals.py", checked],
                                text=True, capture_output=True)
        assert result.returncode == 0, result
        print("verified", term, "intended", term == expected)
        assert (term == expected) == keys


def combine(left, right):
    return f"(congruence2 A f x x y y (symmetry A y x {left}) (symmetry A y x {right}))"


fork = query("Fork.forms")
assert terms(fork) == [combine(a, b) for a in "ed" for b in "ed"]
for i, term in enumerate(terms(fork)):
    check("Fork.forms", i == 2, term, combine("d", "e"))
assert "root.4.4 (symmetry A x y needs x = y" in query("Cycle.forms", "--detail")
assert "outside inferred grammar" in query("Twice.forms", "--detail")
roll = query("Rollback.forms", "--detail")
assert "root.6 (along A P z y (symmetry A y z d) needs P z" in roll
assert terms(roll) == [terms(reverse)[0]]
small = query("Rollback.forms", "--limit", "35", "--detail")
assert "needs P z" in small and "cut" in small and not terms(small)
short = query("Fork.forms", "--limit", "40")
assert "cut" in short and 0 < len(terms(short)) < 4
narrow = query("Alternative.forms", "--root", "along", "--child", "symmetry")
assert terms(narrow) == terms(reverse) and "matches w" in narrow
for t in ["w", *terms(narrow)]:
    check("Alternative.forms", t == terms(reverse)[1], t, "(along A P x y (symmetry A y x e) v)")
with tempfile.TemporaryDirectory() as folder:
    path = Path(folder) / "edit.forms"
    start = Path("Rollback.forms").read_text()
    path.write_text(start.replace("(z A) (x A)", "(x A) (z A)").replace("along symmetry", "symmetry along"))
    old = roll.splitlines()[0].split()[1]
    assert "stale revision" in query(path, "--revision", old, code=1)
    assert "stale revision" in query(path, "--revision", "", code=1)
    reordered = query(path)
    assert terms(reordered) == terms(roll) and "use 4 SquareKit.Author.symmetry" in reordered
    path.write_text(start.replace("along symmetry", "along"))
    assert not terms(query(path))
    assert "unselected" in query(path, "--child", "symmetry", code=1)
    path.write_text(start.replace("(e (Equal A y x))", ""))
    assert "root.5.4 (symmetry A y x needs y = x" in query(path, "--detail")

    source = Path("enclosure.forms").read_text().split("(prove example")[0]
    path.write_text(source.replace("(enclose p b x h)", "?inner"))
    assert terms(query(path, site="inner")) == ["(enclose p b x h)"]
    path.write_text(source[:source.index("(along Rational")] + "?outer\n    " +
                    source[source.index("(enclose q b x h)"):])
    outer = query(path, "--detail", site="outer")
    assert not terms(outer) and "root.1 (along outside inferred grammar" in outer
    path.write_text(Path("TestChoice.forms").read_text().replace("?goal", "(along A P x y ?eq v)"))
    assert "(symmetry A y x e)" in query(path, site="eq")


def baseline(*args):
    p = subprocess.run([sys.executable, "-B", "lookup.py", *args], capture_output=True, text=True)
    assert p.returncode == 2, p.stderr
    return p.stdout


with tempfile.TemporaryDirectory() as folder:
    path = Path(folder) / "partial.forms"
    start = Path("TestChoice.forms").read_text()
    path.write_text(start.replace("?goal", "(along A P x y ?eq v)"))
    assert "(symmetry A y x e)" in baseline(path, "eq")
    local = "(symmetry (all ((T Small) (a T) (b T) (h (Equal T a b))) (Equal T b a)))"
    path.write_text(start.replace("same symmetry", "same").replace("(u (P x))", local + " (u (P x))"))
    lookup = query(path, site="goal")
    assert "SquareKit.Author.symmetry" not in lookup and not terms(lookup)

case = "Cascade.forms"
plain = baseline(case, "carried", "--mode", "inspect")
one = baseline(case, "carried")
assert "A P y z j needs P y" in one
full = query(case, site="carried")
focused = query(case, "--root", "along", "--child", "along", site="carried")
assert terms(full) == terms(focused) == [
    f"(along A P y z j (along A P x y {a} {b}))" for a in "hk" for b in "uv"]
print("feedback bytes", [len(s.encode()) for s in (plain, one, full, focused)])
expected = Path("Installed.forms").read_text()
assert Path(case).read_text().replace("?carried", terms(full)[-1]).replace(
    "guess", "(P z)").replace("?kept", "h") == expected
