"""Look up one checked projection law for a library alias in a closed project."""
import argparse
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path("scripts").resolve()))
project = runpy.run_path("scripts/forms-project.py")
laws = {"roll": "v ++ u", "carry": "u ++ v"}


def explain(source, alias):
    units, _, providers = project["build"](source)
    project["check_providers"](providers)
    body = project["forms"](source.read_text(), word="[a-zA-Z][a-zA-Z0-9_]*")
    found = [(n, m, ref) for n, entry in body
             if len(entry) == 4 and entry[0] == "library" and entry[-1] == alias
             for m, ref in [entry[1:3]]]
    if not found:
        raise ValueError("expected a library alias in the root module")
    line, module, ref = found[0]
    if module != ["Summary"] or ref[:-1] != ["Segment"] or ref[-1] not in laws:
        raise ValueError("no registered projection law for " + ".".join(ref))
    name = ref[-1]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
        for unit, lean in units.items():
            path = root / (project["module_name"](unit) + ".lean")
            path.write_text(lean)
            result = subprocess.run(
                ["lean", "-j1", "-EhasSorry", "-o", path.with_suffix(".olean"), path],
                cwd=root, env=env, text=True, capture_output=True)
            if result.returncode:
                raise ValueError(result.stdout + result.stderr)
        query = f"""import Summary
open Segment
theorem selected (s u v : Segment.Word) :
    Segment.{name} s (Segment.read s u) (Segment.read s v) =
      Segment.read s ({laws[name]}) :=
  Segment.{name}_read s u v
#check Segment.{name}_read
"""
        check = subprocess.run(["lean", "-j1", "-EhasSorry", "--stdin"], input=query,
                               env=env, cwd=root, text=True, capture_output=True)
        if check.returncode:
            raise ValueError(check.stdout + check.stderr)
        return f"{source.name}:{line} {alias} via Summary\n{check.stdout}"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("alias")
    args = parser.parse_args()
    try:
        print(explain(args.source, args.alias), end="")
    except (ValueError, OSError) as err:
        sys.exit(str(err))
