"""Compare slot entries with charges for one miss and a subsequent hit."""
from pathlib import Path
import re
import subprocess
import tempfile

from check_cases import HERE, ROOT, require, visits

IR = ROOT / ".lake/build/ir/Applications/Memoization"
PROBE = HERE / "SlotProbe.lean"
SITES = {"read": "Applications_Memoization_Slots_read",
         "write": "Applications_Memoization_Slots_write",
         "inductionRead": "Examples_SlotVisits_inductionRead",
         "inductionWrite": "Examples_SlotVisits_inductionWrite"}


def expected():
    output, trace = [], []
    for i in (0, 1, 2, 6, 10, 16):
        v, n = 2**70 + i, i + 1
        for old in (True, False):
            output.append(f"{v} (0, (1, ({n}, {n}))) {v} (1, (0, ({n}, 0)))")
            path = list(visits(i)) if old else range(i, -1, -1)
            require(len(path) == (2**i if old else n), i)
            for op in ("read", "write", "read"):
                name = "induction" + op.title() if old else op
                trace.extend(f"{name} {j}" for j in path)
    return output, trace


def instrument_lean(source):
    for name in SITES:
        pattern = rf"(def {name} :[^\n]+\n  \| 0,[^\n]+\n  \| [^\n]+? => )"
        hook = 'dbgTrace s!"' + name + ' {i.val}" fun _ => '
        source, n = re.subn(pattern, lambda m: m[1] + hook, source)
        require(n == 1, name)
    lemma = "@[local simp] theorem mark_eq (m : String) (k : Unit → α) : dbgTrace m k = k () := rfl"
    return source.replace("namespace Applications.Memoization",
                          lemma + "\nnamespace Applications.Memoization", 1)


def instrument_c(source):
    for name, symbol in SITES.items():
        pattern = (rf"^LEAN_EXPORT lean_object\* l_{symbol}___redArg\("
                   r"lean_object\* \w+, lean_object\* \w+, lean_object\* (\w+)"
                   r"(?:, lean_object\* \w+)?\)\{$")
        sites = list(re.finditer(pattern, source, re.MULTILINE))
        require(len(sites) == 1, symbol)
        site, = sites
        log = f'\nfprintf(stderr, "{name} %zu\\n", (size_t)lean_unbox({site[1]}));'
        source = source[:site.end()] + log + source[site.end():]
    return "#include <stdio.h>\n" + source


def cache_unit():
    # Only Storage.call and its runtime dependencies survive section collection.
    # Omit the three unrelated imports' initializers in this temporary object.
    source = (IR / "Cache.c").read_text()
    for module in ("compilingWithSquares_Applications_Memoization_Representation",
                   "compilingWithSquares_Applications_Resources_Workload", "mathlib_Mathlib_Tactic"):
        site = f"res = initialize_{module}(builtin);"
        require(source.count(site) == 1, module)
        source = source.replace(site, "res = initialize_Init(builtin);")
    return source


def replay(work):
    def run(*args, **kwargs):
        return subprocess.run(args, cwd=ROOT, check=True, text=True, **kwargs)

    output, events = expected()

    def check(*args, trace=False):
        p = run(*args, capture_output=True)
        require(p.stdout.splitlines() == output, (args, p.stdout[:200]))
        require(p.stderr.splitlines() == (events if trace else []), (args, p.stderr[:200]))
        print(args[-1], len(events) if trace else 0, "events checked")

    check("lean", "--run", PROBE)
    source = (ROOT / "Applications/Memoization/Slots.lean").read_text()
    for path in (ROOT / "Examples/SlotVisits.lean", PROBE):
        source += "\n" + re.sub(r"^import .*\n", "", path.read_text(), flags=re.MULTILINE)
    (work / "Trace.lean").write_text(instrument_lean(source))
    check("lean", "--run", work / "Trace.lean", trace=True)
    (work / "Plain.lean").write_text(source)
    run("lean", "-R", work, "-EhasSorry", "-c", work / "Plain.c", work / "Plain.lean")
    (work / "Hook.c").write_text(instrument_c((work / "Plain.c").read_text()))
    (work / "Cache.c").write_text(cache_unit())
    for unit in ("Plain", "Hook"):
        run("leanc", "-O2", "-fno-lto", "-ffunction-sections", "-fdata-sections",
            "-Wl,--gc-sections", IR / "TupleCases.c", work / "Cache.c", work / f"{unit}.c",
            "-o", work / unit)
        check(work / unit, trace=unit == "Hook")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        replay(Path(directory))
