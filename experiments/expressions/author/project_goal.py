"""Inspect one whole proof goal in a trusted Draw project. Run from the repo root."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path("scripts").resolve()))
project = runpy.run_path("scripts/forms-project.py")


def inspect(source, alias, root):
    text = source.read_text()
    labels = re.findall(r"\?[a-zA-Z][a-zA-Z0-9]*", text)
    if len(labels) != 1:
        raise ValueError("expected one ?label")
    label, = labels
    marker = "DraftGoal"
    while marker in text:
        marker += "X"
    draft = text.replace(label, marker)
    entries = list(project["forms"](draft, word="[a-zA-Z][a-zA-Z0-9_]*"))
    if not any(e and e[0] == 'use' for _, e in entries):
        raise ValueError('expected a project with use declarations')
    proof = None
    checks = []
    for line, entry in entries:
        match entry:
            case ["prove", name, _, _, body] if body == marker:
                proof = name
            case ["library", module, parts, local]:
                ref = "_root_." + ".".join(f"«{x}»" for x in parts)
                checks.append((local, ".".join(module), ref, line))
            case ["from", dep, export, local]:
                checks.append((local, dep, f"_root_.Projects.P_{dep}.user_{export}", line))
    if proof is None:
        raise ValueError("label must be a whole proof")
    selected = [item for item in checks if item[0] == alias]
    if len(selected) != 1:
        raise ValueError("select one library or from alias")
    _, provider, ref, line = selected[0]
    for path in source.parent.glob("*.forms"):
        if path != source:
            (root / path.name).write_bytes(path.read_bytes())
    (root / source.name).write_text(f"(use {marker}) " + draft)
    units, _, providers = project["build"](root / source.name)
    project["check_providers"](providers)
    fingerprint = hashlib.sha256(json.dumps(units).encode()).hexdigest()
    lean = units.pop(source.stem)
    for name, unit in units.items():
        path = root / (project["module_name"](name) + ".lean")
        path.write_text(unit)
        result = subprocess.run(
            ["lean", "-j1", "-EhasSorry", "--json", "-o", path.with_suffix(".olean"), path],
            cwd=root, capture_output=True, text=True)
        if result.returncode:
            messages = [json.loads(row) for row in result.stdout.splitlines()]
            errors = [m["data"] for m in messages if m["severity"] == "error"]
            raise ValueError(f"blocked dependency {name}\n" + "\n".join(errors) + result.stderr)
    token = f"_root_.SquareKit.Author.«{marker}»"
    lean = lean.replace(f"#check @{token}\n", "")
    if lean.count(token) != 1:
        raise ValueError("missing proof marker")
    path = root / "Draft.lean"
    path.write_text("import InspectGoal\n" + lean.replace(token, f'(by show_context "{label}")')
                    + f"\n#check {ref}\n")
    result = subprocess.run(["lean", "-j1", "--json", path], cwd=root,
                            text=True, capture_output=True)
    messages = [json.loads(row) for row in result.stdout.splitlines()]
    errors = [m["data"] for m in messages if m["severity"] == "error"]
    if result.returncode != 1 or errors != [f"open goal {label}"]:
        raise ValueError("blocked draft\n" + "\n".join(errors) + result.stderr)
    row, = [json.loads(m["data"][8:]) for m in messages if m["data"].startswith("CONTEXT ")]
    signature, = [m["data"] for m in messages if m["severity"] == "information"
                  and m["pos"]["line"] == len(path.read_text().splitlines())]
    offset = text.index(label)
    row.update(project=fingerprint, file=source.name, proof=proof, line=text.count("\n", 0, offset)+1,
               column=offset-text.rfind("\n", 0, offset), alias=alias, provider=provider,
               binding=line, reference=ref, signature=signature)
    return row


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("alias")
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory() as tmp:
            os.environ["LEAN_PATH"] = tmp + os.pathsep + os.environ["LEAN_PATH"]
            print(json.dumps(inspect(args.source, args.alias, Path(tmp)), ensure_ascii=False))
    except (ValueError, OSError, subprocess.CalledProcessError) as err:
        sys.exit(str(err))
