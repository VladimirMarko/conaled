"""Replay the generated packet classifier against the interpreter and a direct oracle."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path.cwd()
HERE = Path(__file__).resolve().parent
IR = ROOT / ".lake/build/ir"


def run(*args):
    return subprocess.run(args, check=True, capture_output=True, text=True)


def once(text, pattern, insert):
    matches = list(re.finditer(pattern, text))
    if len(matches) != 1:
        raise ValueError(f"Inspect generated site {pattern}: {len(matches)} matches")
    site = matches[0]
    return text[:site.end()] + insert(site) + text[site.end():]


HOOK = r"""
#include <lean/lean.h>
#include <stdio.h>
static lean_object *record(lean_object *a, size_t i, lean_object *x) {
    int unique = lean_is_exclusive(a);
    uintptr_t old = (uintptr_t)a;
    lean_object *out = lean_array_uset(a, i, x);
    fprintf(stderr, "write %zu %d %d\n", i, unique, old != (uintptr_t)out);
    return out;
}
"""


def instrument(code):
    if code.count(" = lean_array_uset(") != 2:
        raise ValueError("Inspect generated map writes")
    code = HOOK + code.replace(" = lean_array_uset(", " = record(")
    for name in ("classify", "store", "both", "fetch", "byMap", "report", "delayed"):
        pattern = rf"LEAN_EXPORT lean_object\* l_PacketSharing_{name}\([^\n]+\)\{{"
        code = once(code, pattern, lambda _: f'\nfprintf(stderr, "{name}\\n");')
    return once(code, r"(\w+) = l_Array_ofFn___redArg\(.*?\);",
                lambda m: f'\nfprintf(stderr, "size %zu %d\\n", lean_array_size({m[1]}), '
                          f'lean_is_exclusive({m[1]}));')


def oracle(keys, edit):
    marks = "some (false, false)" if edit else "some (false, true)"
    phases = [3, 1, 2, 3, 3, 3, 3, 3]
    pairs = [f"({phases[k]}, {marks if k == 2 else 'none'})" for k in keys]
    return "[" + ", ".join(pairs) + "]"


def check(work):
    main = work / "Probe.lean"
    main.write_text((ROOT / "Examples/PacketClassifier.lean").read_text() + (HERE / "Bench.lean").read_text().removeprefix("import Examples.PacketClassifier\n"))
    run("lean", "-R", work, "-EhasSorry", "-c", work / "Probe.c", main)
    # Only the static installed literal is referenced from PacketReplay.
    init = "res = initialize_compilingWithSquares_Examples_PacketReplay(builtin);"
    code = (work / "Probe.c").read_text()
    if code.count(init) != 1:
        raise ValueError("Inspect the initializer graph")
    code = code.replace(init, "res = initialize_Init(builtin);")
    for name, text in (("plain", code), ("probe", instrument(code))):
        unit = work / f"{name}.c"
        unit.write_text(text)
        run("leanc", "-O2", "-fno-lto", "-ffunction-sections", "-fdata-sections",
            "-Wl,--gc-sections", unit, IR / "Applications/Stack/GrammarTable.c",
            IR / "Examples/PacketReplay.c", "-o", work / name)
    for mode, keys in (("sparse", [2]), ("repeat", [2] * 16), ("all", list(range(8)))):
        n = len(keys)
        calls = ["classify"]
        fill = ["store"] + calls * 8 + ["size 8 1"]
        expected = (["report", "delayed"] + calls * (2*n) + ["report", "delayed"] +
                    calls * n + ["report", "both"] + calls * (2*n) +
                    ["report"] + fill + ["fetch", "delayed"] + fill * n)
        expected.append("byMap")
        for i in range(8):
            expected += [f"write {i} {int(i != 0)} {int(i == 0)}", "classify", f"write {i} 1 0"]
        expected.append("fetch")
        for edit in (False, True):
            args = [mode, "edit" if edit else "original"]
            observed = run(work / "probe", *args)
            for result in (run("lean", "--run", main, *args), run(work / "plain", *args), observed):
                if result.stdout.split() != oracle(keys, edit).split() * 6:
                    raise ValueError((args, result.stdout[:250]))
            if observed.stderr.splitlines() != expected:
                raise ValueError((args, observed.stderr[-500:]))
            print(*args, "classifier calls", 2*n, n, 2*n, 8, 8*n, 8, "map writes", 16)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
