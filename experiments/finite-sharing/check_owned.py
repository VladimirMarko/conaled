"""Compare pure replies and inspect copy-on-write at ordered sweep writes."""
from collections import Counter
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
IR = ROOT / ".lake/build/ir/Applications"
SOURCE = Path(__file__).with_name("Owned.lean").resolve().relative_to(ROOT)
UNITS = ("Matroid/PivotScan", "Matroid/AdaptivePivot", "Matroid/PivotTariff",
         "Matroid/PivotSweep", "Memoization/Stencil", "Memoization/StencilSweep")
# Each sweep writes indices in order. Only the forced alias should need a copy.
CONTROLS = {"pivot": (12, 79), "reference": (12, 0), "adaptive": (12, 0),
            "cycle": (4, 1), "direct": (4, 1), "repeat": (4, 3),
            "keep": (4, 0), "unsafe": (4, 0), "alias": (4, 1)}

HOOK = r"""
#include <lean/lean.h>
#include <stdio.h>
static lean_object *record_write(lean_object *a, lean_object *i, lean_object *v) {
    int unique = lean_is_exclusive(a);
    uintptr_t old = (uintptr_t)a;
    size_t index = lean_unbox(i);
    lean_object *out = lean_array_fset(a, i, v);
    fprintf(stderr, "%zu %d %d\n", index, unique, (uintptr_t)out != old);
    return out;
}
"""


def run(*args):
    return subprocess.run(args, cwd=ROOT, text=True, check=True, capture_output=True)


def mark_tables(unit, work):
    """Count completed vector tabulations by caller, apart from set operations."""
    out = work / f"{unit.stem}_tables.c"
    code = ["#include <stdio.h>"]
    for line in unit.read_text().splitlines():
        code.append(line)
        if " = l_Array_ofFn___redArg(" in line:
            result = line.split()[0]
            code.append(f'fprintf(stderr, "table %s %zu\\n", __func__, lean_array_size({result}));')
    out.write_text("\n".join(code) + "\n")
    return out


def tables(events, width):
    counts = Counter()
    for line in events:
        if not line.startswith("table "):
            continue
        _, caller, size = line.split()
        if int(size) != width:
            raise RuntimeError(f"Unexpected table size in {caller}")
        if "PivotScan_" in caller:
            counts["residual"] += 1
        elif "Stencil_run___" in caller:
            counts["fallback"] += 1
        elif "Stencil_iterate___" in caller or caller == "l_stencil":
            counts["initial"] += 1
    return counts


def check(work):
    source = IR / "Memoization/OrderedSweep.c"
    raw = source.read_text()
    if raw.count(" = lean_array_fset(") != 1:
        raise RuntimeError("Inspect the generated ordered sweep before probing writes")
    patched = work / "probe.c"
    patched.write_text(HOOK + raw.replace(" = lean_array_fset(", " = record_write("))
    main = work / "Owned.c"
    run("lean", "-EhasSorry", "-c", main, SOURCE)
    objects = []
    for unit in [main, *(IR / f"{name}.c" for name in UNITS)]:
        obj = work / f"{unit.stem}.o"
        run("leanc", "-O2", "-fno-lto", "-c", unit, "-o", obj)
        objects.append(obj)
    marked = []
    for obj in objects:
        if obj.stem in ("Owned", "StencilSweep"):
            unit = main if obj.stem == "Owned" else IR / "Memoization/StencilSweep.c"
            obj = work / f"{obj.stem}_tables.o"
            run("leanc", "-O2", "-fno-lto", "-c", mark_tables(unit, work), "-o", obj)
        marked.append(obj)
    plain, probe = work / "plain", work / "probe"
    for binary, unit, linked in [(plain, source, objects), (probe, patched, marked)]:
        run("leanc", "-O2", "-fno-lto", *linked, unit, "-o", binary)
    for name, (width, sweeps) in CONTROLS.items():
        args = [name, "1" if width == 12 else "13"]
        expected = run("lean", "--run", SOURCE, *args).stdout
        ordinary = run(plain, *args)
        observed = run(probe, *args)
        if not expected or ordinary.stdout != expected or observed.stdout != expected:
            raise RuntimeError(f"Reply mismatch for {name}")
        records = observed.stderr.splitlines()
        counts = tables(records, width)
        target = {"pivot": {"residual": 22}, "reference": {"residual": 101},
                  "adaptive": {"residual": 71}, "repeat": {"initial": 1},
                  "keep": {"fallback": 1}, "unsafe": {"fallback": 1}}.get(name, {})
        if width == 4 and name != "repeat":
            target["initial"] = 1
        if counts != target:
            raise RuntimeError(f"Inspect generated table producers for {name}: {counts}")
        events = [line for line in records if not line.startswith("table ")]
        wanted = [f"{i} 1 0" for i in range(width)] * sweeps
        if name == "alias":
            wanted[0] = "0 0 1"
        if events != wanted:
            raise RuntimeError(f"{name}: {len(events)} writes, "
                               f"first records {events[:8]}, copies {events.count('0 0 1')}")
        print(expected.strip())
        print(f"{name} sweep_writes={len(events)} copies={events.count('0 0 1')} tables={dict(counts)}")


if __name__ == "__main__":
    try:
        with tempfile.TemporaryDirectory() as directory:
            check(Path(directory))
    except subprocess.CalledProcessError as exc:
        print(exc.stdout, exc.stderr)
        raise
