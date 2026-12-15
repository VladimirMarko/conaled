"""One installation with fixed selections and a JSON request stream."""
import argparse
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(Path("scripts").resolve()))
project = runpy.run_path("scripts/forms-project.py")


def runner(module, selections):
    checks = [f"import {module}", "import Session", "open AuthorSession", "run_meta do"]
    table = []
    for name, (root, expected) in selections.items():
        checks.append(f'  match verify (← Lean.getEnv) "{root}" {json.dumps(expected)} with')
        checks.append('  | .error e => throwError e\n  | .ok _ => pure ()')
        table.append(f'("{name}", invoke _root_.{root})')
    return "\n".join(checks + ["def main := serve [" + ", ".join(table) + "]", ""])


def execute(source, names, reload, translation):
    units, entries, providers = project["build"](source)
    module = project["module_name"](source.stem)
    selections = {}
    for name in names:
        if name not in entries or name in selections:
            raise ValueError(f"unknown or repeated entry {name}")
        path = source.with_name(name + ".expected")
        fields = path.read_text().split()
        if len(fields) != 6 or fields[0] != entries[name] or not all(
                re.fullmatch(r"[A-Za-z0-9_.]+", x) for x in fields):
            raise ValueError(f"invalid selection for {name}")
        selections[name] = fields[0], fields[1:]
    files = project["bundle"](units)
    if translation is not None:
        for name, content in files.items():
            path = translation / name
            if not path.is_file() or path.read_bytes() != content:
                raise ValueError(f"stale translation at {path}")
    project["check_providers"](providers)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        project["write_files"](files, root)
        (root / "Session.lean").write_bytes((HERE / "Session.lean").read_bytes())
        (root / "Run.lean").write_text(runner(module, selections))
        cmd = """cd "$1"
lean -j1 -EhasSorry --run "$3" $(cat order) Session </dev/null
export LEAN_PATH="$PWD:$LEAN_PATH"
for name in $(cat order) Session; do
  lean -j1 -EhasSorry -o "$name.olean" "$name.lean" </dev/null >check.log ||
    { cat check.log >&2; exit 1; }
done
if [[ $2 == reload ]]; then
  while IFS= read -r line || [[ -n $line ]]; do
    lean -j1 -EhasSorry --run Run.lean <<< "$line"
  done
else
  exec lean -j1 -EhasSorry --run Run.lean
fi
"""
        return subprocess.run(["lake", "env", "bash", "-eu", "-c", cmd, "_", tmp, "reload" if reload else "once",
                               HERE / "Disjoint.lean"]).returncode


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.allow_abbrev = False
    cli.add_argument("--reload", action="store_true", help="reopen compiled modules per line")
    cli.add_argument("--translation", type=Path, help="require matching generated files at startup")
    cli.add_argument("source", type=Path)
    cli.add_argument("names", nargs="+")
    args = cli.parse_args()
    try:
        sys.exit(execute(args.source, args.names, args.reload, args.translation))
    except (OSError, ValueError, RecursionError) as err:
        sys.exit(str(err))
