"""Check a project and its explicit dependencies as separate Lean modules."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from forms import declarations, forms, fresh


GENERATED_PREFIX = "AuthorFile_"


def build(path):
    units = {}
    exports = {}
    active = []
    entries = {}
    providers = {}

    def visit(name):
        if not re.fullmatch("[a-zA-Z][a-zA-Z0-9]*", name):
            raise ValueError(f"invalid project name {name}")
        if name in units:
            return
        if name in active:
            raise ValueError("project cycle " + " -> ".join(active + [name]))
        active.append(name)
        env, body = {}, []
        items = {}
        libraries = {}
        raw = path.with_name(name + ".forms").read_bytes()
        for line, form in forms(raw.decode(), word="[a-zA-Z][a-zA-Z0-9_]*"):
            match form:
                case ["entry", str(entry), str(fn), str(spec), str(law), str(parse), str(display)]:
                    libraries["«Examples».«ProjectEntry»"] = None
                    fresh(entry, items)
                    items[entry] = line, (fn, spec, law, parse, display)
                    continue
                case ["library", [*module], [*parts], str(local)]:
                    if not module or not parts or not all(isinstance(x, str) for x in module + parts):
                        raise ValueError(f"{name}.forms:{line}: expected module and declaration paths")
                    if module[0].startswith(GENERATED_PREFIX):
                        raise ValueError(f"{name}.forms:{line}: reserved module prefix {GENERATED_PREFIX}")
                    provider = ".".join(f"«{x}»" for x in module)
                    libraries[provider] = None
                    ref = "_root_." + ".".join(f"«{x}»" for x in parts)
                    origin = f"{name}.forms:{line}: {'.'.join(module)}"
                    providers.setdefault(provider, []).append((origin, ref))
                case ["from", str(dep), str(export), str(local)]:
                    visit(dep)
                    libraries[module_name(dep)] = None
                    if export not in exports[dep]:
                        raise ValueError(f"{name}.forms:{line}: missing {dep}.{export}")
                    ref = f"_root_.Projects.P_{dep}.user_{export}"
                case ["use", *_]:
                    libraries["Examples.ExpressionLibrary"] = None
                    body.append((line, form))
                    continue
                case _:
                    body.append((line, form))
                    continue
            try:
                fresh(local, env)
            except ValueError as e:
                raise ValueError(f"{name}.forms:{line}: {e}") from e
            env[local] = ref
        checks = "".join(f"#check @{ref}\n" for ref in env.values())
        imports = "".join(f"import {m}\n" for m in libraries)
        units[name] = imports + checks + declarations(raw, f"Projects.P_{name}", body, env, has_entry=bool(items))
        exports[name] = {form[1] for _, form in body if form[0] in ("def", "prove")}
        for entry, (line, names) in items.items():
            key = f"Projects.P_{name}.entry_{entry}"
            for local in names:
                if local not in env:
                    raise ValueError(f"{name}.forms:{line}: unknown name {local}")
            args = " ".join(f"_root_.Projects.P_{name}.{env[x]}" if x in exports[name] else env[x]
                            for x in names)
            units[name] += f"def {key} := AuthorProject.Entry.mk {args}\n#print axioms {key}\n"
            if name == path.stem:
                entries[entry] = key
        active.pop()

    if path.suffix != ".forms":
        raise ValueError(f"expected .forms source, got {path}")
    visit(path.stem)
    return units, entries, providers


def module_name(name):
    return GENERATED_PREFIX + name


def bundle(units):
    result = {module_name(name) + ".lean": text.encode() for name, text in units.items()}
    result["order"] = "".join(module_name(name) + "\n" for name in units).encode()
    return result


def write_files(files, root):
    for name, content in files.items():
        (root / name).write_bytes(content)


def check_providers(providers):
    """Check each explicit library in isolation before checking the projects."""
    for module, claims in providers.items():
        lines = [f"import {module}", *(f"#check @{ref}" for _, ref in claims)]
        result = subprocess.run(["lake", "env", "lean", "-j1", "--stdin"],
                                input="\n".join(lines), capture_output=True, text=True)
        if result.returncode:
            origins = "\n".join(f"{site} {ref}" for site, ref in claims)
            raise ValueError(f"{origins}\n{result.stdout}{result.stderr}")


def invoke(files, module, mode, entries, args):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        write_files(files, root)
        run = []
        if mode == "inspect":
            script = Path(__file__).resolve().with_name("InspectEntry.lean")
            run = [script, str(Path(args[0]).resolve()), module, *entries.values()]
        elif mode == "run":
            if args[0] not in entries:
                raise ValueError(f"unknown entry {args[0]}")
            script = root / "Run.lean"
            script.write_text(
                f"import {module}\ndef main := AuthorProject.run {entries[args[0]]}\n")
            run = [script, *args[1:]]
        command = """cd "$1"
shift
export LEAN_PATH="$PWD:$LEAN_PATH"
while read -r name; do
  lean -j1 -EhasSorry -o "$name.olean" "$name.lean" </dev/null >check.log ||
    { cat check.log >&2; exit 1; }
  if (( ! $# )); then cat check.log; fi
done <order
if (( $# )); then lean -j1 -EhasSorry --run "$@"; fi
"""
        return subprocess.run(["lake", "env", "bash", "-eu", "-c", command, "_", tmp,
                               *run]).returncode


def main():
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""Build imported Lean libraries first. Use a root .forms file as SOURCE.

  check SOURCE                check all dependencies and print declarations
  emit SOURCE DIR             write generated Lean in a new directory
  replay SOURCE DIR           compare the translation and check it afresh
  run SOURCE ENTRY [ARG ...]  execute a checked entry with new arguments
  inspect SOURCE FILE         check the entry and five names listed in FILE

See docs/research/language-programme/projects/entries.md for examples.
Only use trusted Lean libraries.""")
    parser.add_argument("mode", choices=["check", "emit", "replay", "run", "inspect"])
    parser.add_argument("source", type=Path)
    parser.add_argument("rest", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.mode == "run" and not args.rest:
        parser.error("expected an entry name")
    if args.mode != "run" and len(args.rest) != int(args.mode in ("emit", "replay", "inspect")):
        parser.error("emit and replay take a directory, inspect takes a file")
    try:
        units, entries, providers = build(args.source)
        files = bundle(units)
        if args.mode == "emit":
            target = Path(args.rest[0])
            target.mkdir()
            write_files(files, target)
            return 0
        if args.mode == "replay":
            target = Path(args.rest[0])
            if any(not (target / name).is_file() or (target / name).read_bytes() != content
                   for name, content in files.items()):
                raise ValueError("stale translation")
        check_providers(providers)
        return invoke(files, module_name(args.source.stem), args.mode, entries, args.rest)
    except (OSError, ValueError, RecursionError) as e:
        print(e, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
