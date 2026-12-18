"""Replay tuple selection counts and report diagnostic timings, without timing gates."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CORE = Path("Applications/Memoization/TupleCases")
MODES = ("chain", "cases", "match", "pred", "split", "array")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def visits(i):
    yield i
    for j in range(i):
        yield from visits(j)


def events(mode, i, reps, native_hook):
    strict = list(visits(i))
    require(len(strict) == 2**i, i)
    if native_hook:
        indices = {"chain": strict, "cases": strict, "match": range(i, -1, -1),
                   "pred": range(i, -1, -1), "split": [i], "array": []}[mode]
        return [f"select {j}" for j in indices] * reps
    if mode == "chain":
        return []
    if mode in ("split", "array"):
        loads = range(1, i + 1) if mode == "split" else [i]
        return [f"load {j}" for j in loads] * reps
    builds = [f"build {j}" for j in range(17)]
    indices = strict if mode == "cases" else range(i, -1, -1)
    return builds + [f"visit {j}" for j in indices] * reps


def instrument(source):
    pattern = re.compile(
        r"^LEAN_EXPORT lean_object\* l_Applications_Memoization_TupleCases_select___redArg\("
        r"lean_object\* \w+, uint8_t \w+, lean_object\* \w+, lean_object\* \w+, "
        r"lean_object\* (\w+)\)\{$", re.MULTILINE)
    sites = list(pattern.finditer(source))
    require(len(sites) == 1, "inspect selector ABI")
    site, = sites
    log = '\nfprintf(stderr, "select %zu\\n", (size_t)lean_unbox(' + site[1] + '));'
    return "#include <stdio.h>\n" + source[:site.end()] + log + source[site.end():]


def replay(work):
    def run(*args, **kwargs):
        return subprocess.run(args, cwd=work, check=True, text=True,
                              env=dict(os.environ, LEAN_PATH=str(work)), **kwargs)

    shutil.copy(ROOT / "lean-toolchain", work)
    run("lean", "--version")
    (work / CORE.parent).mkdir(parents=True)
    shutil.copy(ROOT / CORE.with_suffix(".lean"), work / CORE.parent)
    shutil.copy(HERE / "TupleProbe.lean", work)
    for name in (str(CORE), "TupleProbe"):
        run("lean", "-EhasSorry", "-o", f"{name}.olean", "-c", f"{name}.c", f"{name}.lean")

    (work / "scripts").mkdir()
    shutil.copy(ROOT / "scripts/project_sources.py", work / "scripts")
    audit = (ROOT / "ProofAudit.lean").read_text()
    require(audit.count("import SquareApplications\n") == 1, "audit entry changed")
    (work / "ProofAudit.lean").write_text(audit.replace("import SquareApplications\n",
                                                       "import TupleProbe\n"))
    run("lean", "-EhasSorry", "ProofAudit.lean")
    (work / "Hook.c").write_text(instrument((work / CORE.with_suffix(".c")).read_text()))
    for unit in ("TupleProbe", str(CORE), "Hook"):
        run("leanc", "-O2", "-fno-lto", "-c", f"{unit}.c", "-o", f"{unit}.o")
    for unit, target in ((str(CORE), "plain"), ("Hook", "hook")):
        run("leanc", "-fno-lto", "TupleProbe.o", f"{unit}.o", "-o", target)

    def test(command, mode, seed, i, reps, flag="plain"):
        args = (*command, flag, mode, str(seed), str(i), str(reps))
        p = run(*args, capture_output=True)
        checksum, ns = map(int, p.stdout.split())
        require(checksum == reps * (seed + i), args)
        hook = command == ("./hook",)
        expected = events(mode, i, reps, hook) if hook or flag == "trace" else []
        require(p.stderr.splitlines() == expected, (args, p.stderr[:150], expected[:10]))
        return ns

    for backend, command in (("native", ("./plain",)), ("lean", ("lean", "--run", "TupleProbe.lean"))):
        print(backend, "ns for 100 reads", *MODES, flush=True)
        for mode in MODES:
            for i, reps in [(4, 0), (0, 1), (1, 2), (2, 2), (6, 1), (10, 2), (16, 1)]:
                test(command, mode, 2**70, i, reps, "trace")
                if backend == "native":
                    test(("./hook",), mode, 2**70, i, reps)
        for i in (0, 4, 8, 12, 16):
            print(i, *(test(command, m, 11, i, 100) for m in MODES), flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        replay(Path(directory))
