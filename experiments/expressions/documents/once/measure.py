"""Run with lake env python3 -B after replay. Measures the program layer only."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

from prepare import HERE, expand, inputs


def copies(text, count):
    # Alternate all color literals in successive copies.
    # Retain references to earlier declarations in the same copy.
    names = r"\b(marked|trial|built|example)\b"
    for index in range(count):
        changed = re.sub(names, lambda m: m[0] + str(index), text)
        if index % 2:
            changed = re.sub(r"\b(red|blue)\b",
                             lambda m: "blue" if m[0] == "red" else "red", changed)
        yield changed


def measure(root, kind, count, route):
    folder = HERE / kind
    target = root / f"{kind}-{count}-{route}"
    target.mkdir()
    prefix, original, _ = inputs(kind)
    setup = ""
    if route == "template":
        setup = (folder / "template.forms").read_text()
        original = (folder / "use.forms").read_text()
    if route in ("packed", "auto"):
        setup = (folder / "rules.forms").read_text()
    if route == "packed":
        setup += (folder / "pack.forms").read_text()
        original = (folder / "example.forms").read_text()
    if route == "auto":
        original = (folder / "program.forms").read_text()
    source = "".join(copies(original, count))
    program = target / "program.forms"
    program.write_text(source)
    plan = folder / "plan"
    setup_bytes = len(setup.encode()) + (plan.stat().st_size if route == "auto" else 0)
    start = time.monotonic()
    expanded = expand(plan, program) if route == "auto" else source
    full = target / "input.forms"
    full.write_text(prefix + setup + expanded)
    lean = target / "Input.lean"
    with lean.open("wb") as output:
        subprocess.run([sys.executable, "scripts/forms.py", "emit", full], stdout=output, check=True)
    prepared = time.monotonic()
    with (target / "Input.log").open("wb") as log:
        subprocess.run(["lean", "-EhasSorry", "-j1", "-Dpp.explicit=true", "-Dpp.proofs=true",
                        "Input.lean"], cwd=target,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    checked = time.monotonic()
    print(kind, count, route, setup_bytes, program.stat().st_size, full.stat().st_size,
          lean.stat().st_size, round((prepared - start) * 1000), round((checked - prepared) * 1000),
          flush=True)


if __name__ == "__main__":
    output = Path(tempfile.mkdtemp())
    print("Evidence in", output)
    print("grammar copies route setup written expanded_with_prefix lean prepare_ms lean_ms")
    for language in ("doc", "style"):
        for n in (1, 8, 32):
            for mode in ("old", "template", "packed", "auto"):
                measure(output, language, n, mode)
