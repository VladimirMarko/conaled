"""Replay the native lookup controls from the repository development shell."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = ("Producer", "Lookup", "Consume")
ROWS = list(range(8))
REQUESTS = [[], [7], [5, 5, 5], [0, 7, 3, 7], ROWS, ROWS[::-1] * 2]
ONCE = ("vector", "bound", "pair")
PER_READ = ("function", "let", "local", "eta", "inline", "deferred", "generic", "specialized")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def instrument(source):
    # Target-specific hook. Refuse missing or ambiguous symbol definitions.
    signature = re.compile(
        r"^LEAN_EXPORT lean_object\* l_FiniteProbe_produce\("
        r"lean_object\* \w+, lean_object\* (\w+)\)\{$", re.MULTILINE)
    sites = list(signature.finditer(source))
    require(len(sites) == 1, "unknown producer ABI")
    site, = sites
    emit = '\nfprintf(stderr, "row %zu\\n", (size_t)lean_unbox(' + site[1] + '));'
    return "#include <stdio.h>\n" + source[:site.end()] + emit + source[site.end():]


def check_once(events):
    if events is None:
        return "unknown"
    return "pass" if events == ROWS else "reject"


def replay(work):
    def run(*args, **kwargs):
        return subprocess.run(args, cwd=work, check=True, text=True,
                              env=dict(os.environ, LEAN_PATH=str(work)), **kwargs)

    shutil.copy(ROOT / "lean-toolchain", work)
    run("lean", "--version")
    for name in MODULES:
        shutil.copy(HERE / f"{name}.lean", work)
        run("lean", "-EhasSorry", "-o", f"{name}.olean", "-c", f"{name}.c", f"{name}.lean")

    # Use the regular inventory with only the three modules in this directory.
    (work / "scripts").mkdir()
    shutil.copy(ROOT / "scripts/project_sources.py", work / "scripts")
    audit = (ROOT / "ProofAudit.lean").read_text()
    require(audit.count("import SquareApplications\n") == 1, "audit entry changed")
    (work / "ProofAudit.lean").write_text(audit.replace("import SquareApplications\n", "import Consume\n"))
    run("lean", "-EhasSorry", "ProofAudit.lean")

    # Keep the comparison meaningful if compiler heuristics change.
    consumer = (work / "Consume.c").read_text()
    require(" = l_generic(" in consumer and " = l_specialized___at" in consumer,
            "inspect specialization again")
    require(" = l_FiniteProbe_projected(" in consumer and
            "l_FiniteProbe_inlineProjected" not in consumer, "inspect inlining again")
    source = (work / "Producer.c").read_text()
    (work / "Probe.c").write_text(instrument(source))
    for bad in ("", source + source):
        try:
            instrument(bad)
        except RuntimeError:
            continue
        raise RuntimeError("accepted an absent or ambiguous hook")

    for unit in (*MODULES, "Probe"):
        run("leanc", "-O2", "-fno-lto", "-c", f"{unit}.c", "-o", f"{unit}.o")
    for unit, exe in (("Producer", "plain"), ("Probe", "traced")):
        run("leanc", "-fno-lto", "Consume.o", "Lookup.o", f"{unit}.o", "-o", exe)

    require(check_once(None) == "unknown", "unobserved production")
    for name in ("direct", *ONCE, *PER_READ):
        counts = []
        for xs in REQUESTS:
            expected = xs if name == "direct" else ROWS if name in ONCE else ROWS * len(xs)
            for seed in (13, 2**70):
                args = (name, str(seed), *map(str, xs))
                result = str([seed + i*i for i in xs]) + "\n"
                plain = run("./plain", *args, capture_output=True)
                traced = run("./traced", *args, capture_output=True)
                require(plain.stdout == traced.stdout == result and not plain.stderr, args)
                require(traced.stderr == "".join(f"row {i}\n" for i in expected),
                        (args, traced.stderr, expected))
                events = [int(line.split()[1]) for line in traced.stderr.splitlines()]
                if name in ONCE:
                    require(check_once(events) == "pass", args)
                if name in PER_READ and len(xs) > 1:
                    require(check_once(events) == "reject", args)
            counts.append(len(events))
        print(name, *counts)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        replay(Path(directory))
