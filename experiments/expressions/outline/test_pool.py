"""Standalone controls for optional data and local evidence."""
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    sys.exit("run with assertions enabled")


def call(src, *flags, label="outer", code=2, children=("--child", "enclose")):
    raw = src.read_bytes()
    run = subprocess.run([sys.executable, "-B", "chain.py", src, label, "--root", "along",
                          *children, "--detail", *flags],
                         capture_output=True, text=True)
    out = run.stdout + run.stderr
    assert run.returncode == code and raw == src.read_bytes(), out
    print(src.name, flags, run.returncode)
    for line in out.splitlines():
        if line.startswith(("term ", "heads ", "visits ")):
            print(line)
    return out


def terms(out):
    return [line[5:] for line in out.splitlines() if line.startswith("term ")]


def ordinary(src, term, label="?outer"):
    with tempfile.TemporaryDirectory() as folder:
        file = Path(folder) / "result.forms"
        file.write_text(src.read_text().replace(label, term))
        subprocess.run([sys.executable, "-B", "forms.py", "check", file], check=True,
                       stdout=subprocess.DEVNULL)


target = Path("Outer.forms")
lead = ("--apply", "agree")
for case in ["Outer", "Escapes", "Twin", "Move"]:
    src = Path(case + ".forms")
    x = "z" if case == "Move" else "x"
    plain = call(src, "--pool")
    assert not terms(plain)
    assert not any(line.startswith("choice agree ") for line in plain.splitlines())
    full = call(src, *lead)
    assert f"choice agree {x} (point p {x})" in full
    assert terms(full) == [
        f"(along Rational (Inside (image p b)) (point p {x}) (point q {x}) "
        f"(agree {x}) (enclose p b {x} {h}))"
        for h in (["h", "other"] if case == "Twin" else ["h"])
    ]
    for term in terms(full):
        ordinary(src, term)

assert "missing local function" in call(target, "--apply", "t", code=1)
assert "expected a local function" in call(target, "--apply", "p", code=1)
assert "stale revision" in call(target, *lead, "--revision", "", code=1)
assert "invalid local name" in call(target, "--apply", "f x", code=1)
limited = call(target, *lead, "--limit", "10")
assert "limit 10 cut" in limited and not terms(limited)

dock = Path("Dock.forms")
literal = call(dock, "--pool", label="goal", children=())
assert not terms(literal) and "backup needs Ready (berth ship)" in literal, literal
for fn in ["inspect", "reserve"]:
    out = call(dock, "--apply", fn, label="goal", children=())
    assert terms(out) == [
        f"(along Port Ready (berth ship) quay {path} ({fn} ship))"
        for path in ["landing", "backup"]
    ]
    for term in terms(out):
        ordinary(dock, term, "?goal")
        exact = dock.read_text().replace("?goal", term) == Path("Delivered.forms").read_text()
        assert exact == (fn == "inspect" and " backup " in term)

assert "expected a proof result" in call(
    dock, "--apply", "berth", label="goal", children=(), code=1)
