"""Controlled builds in a fresh directory. Replay the receipt separately."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

from certificate import CHOICES, OLD, proof
from controls import controls
from extend import client, check
from recognize import require

HERE = Path(__file__).resolve().parent
MODULES = ["Foundation", "Evidence", *CHOICES, "Main"]
TRACES = ["-Dtrace.Compiler." + t + "=true" for t in ("init", "saveBase", "saveImpure")]


def call(folder, *args):
    env = dict(os.environ, LEAN_PATH=str(folder) + os.pathsep + os.environ["LEAN_PATH"])
    r = subprocess.run(args, cwd=folder, env=env, capture_output=True)
    if r.returncode or r.stderr:
        raise RuntimeError((args, r.returncode, r.stdout[-500:], r.stderr[:500]))
    return r.stdout


def sha(data):
    return hashlib.sha256(data).hexdigest()


def compile_pair(folder, tracing):
    folder.mkdir()
    begin = time.monotonic_ns()
    for module in MODULES:
        name = module + ".lean"
        shutil.copyfile(HERE / "pair" / name, folder / name)
        output = call(folder, "lean", "-j1", "-EhasSorry", *(TRACES if tracing else []),
                      "-c", module + ".c", "-o", module + ".olean", name)
        (folder / (module + ".trace")).write_bytes(output)
    compiled = time.monotonic_ns()
    for module in MODULES:
        call(folder, "leanc", "-include", "stdio.h", "-c", module + ".c", "-o", module + ".o")
    call(folder, "leanc", *(m + ".o" for m in MODULES), "-o", "compare")
    print(folder.name, "compile ns", compiled - begin, "objects + link ns",
          time.monotonic_ns() - compiled, flush=True)


def exercise(folder):
    for m in CHOICES:
        for bits in ("", "11", "10", "001"):
            result = call(folder, str(folder / "compare"), m, *bits)
            saved = bits[::-1] if m == "Right" else bits
            word = ", ".join("true" if bit == "1" else "false" for bit in saved)
            want = ("EXTRA\n" if m == "Noticed" else "") + f"[{word}]\n"
            require(result == want.encode(), (m, bits, result))


def observed(root, previous):
    data = {}
    for path in json.loads((HERE / "pinned.json").read_text()):
        file = (previous if "/" in path else root / "capture") / path
        data[path] = file.read_bytes()
    return data


def decode(data):
    for path, expected in json.loads((HERE / "pinned.json").read_text()).items():
        require(path in data and sha(data[path]) == expected, "unsupported input " + path)
    text = {k: v.decode() for k, v in data.items()}
    return proof(text, {k: text[k+"/Supplier.c"] for k in [*OLD, "external"]})


EXTRA = {"First": ["cancel", "clean", "proxy"],
         "Next": ["cancel", "clean", "proxy", "proxy"]}


def change_external(root):
    # Change only the inline pattern. The resulting caller looks identical
    # through the three trace stages, including the observed local choice.
    folder = root / "quiet"
    folder.mkdir()
    old = (HERE / "pair/Foundation.lean").read_text()
    quiet = old.replace(r'(puts(\"EXTRA\"), #1)', "(#1)")
    require(old != quiet, "external template")
    (folder / "Foundation.lean").write_text(quiet)
    shutil.copyfile(root / "capture/Evidence.olean", folder / "Evidence.olean")
    shutil.copyfile(HERE / "pair/Noticed.lean", folder / "Noticed.lean")
    for m in ("Foundation", "Noticed"):
        output = call(folder, "lean", "-j1", "-EhasSorry", *TRACES,
                      "-c", m+".c", "-o", m+".olean", m+".lean")
        require(output == (root / "capture" / (m + ".trace")).read_bytes(), "trace changed")
        require((folder / (m+".c")).read_bytes() !=
                (root / "capture" / (m+".c")).read_bytes(), "C unchanged")
    # Isolated emitted-code control only. Do not mix dependencies at link time.
    print("quiet external has the same two traces and different emitted units")


def inventory(root):
    return {f.relative_to(root).as_posix(): sha(f.read_bytes()) for name in ("capture", "baseline", *EXTRA)
            for f in sorted((root / name).iterdir())}


def build(root, previous):
    compile_pair(root / "baseline", False)
    compile_pair(root / "capture", True)
    for m in MODULES:
        path = m + ".c"
        require((root / "capture" / path).read_bytes() == (root / "baseline" / path).read_bytes(),
                "different C " + path)
    for name, sequence in EXTRA.items():
        folder = root / name
        folder.mkdir()
        shutil.copyfile(root / "capture/Foundation.olean", folder / "Foundation.olean")
        (folder / "Added.lean").write_text(client(sequence))
        call(folder, "lean", "-j1", "-EhasSorry", "-c", "Added.c", "-o", "Added.olean", "Added.lean")
    change_external(root)
    (root / "receipt.json").write_text(json.dumps(inventory(root), sort_keys=True))
    start = time.monotonic_ns()
    for folder in ("capture", "baseline"):
        exercise(root / folder)
    print("32 runs ns", time.monotonic_ns() - start)


def replay(root, previous):
    start = time.monotonic_ns()
    require(inventory(root) == json.loads((root / "receipt.json").read_text()), "stale capture")
    data = observed(root, previous)
    seen = time.monotonic_ns()
    artifact = decode(data)
    for name, sequence in EXTRA.items():
        folder = root / name
        require((folder / "Added.lean").read_text() == client(sequence), "source mismatch")
        artifact += "\nopen Supplier\n" + check(sequence, (folder / "Added.c").read_text(),
                                                "added_" + name.lower())
    print("inventory and inputs ns", seen - start, "decode ns", time.monotonic_ns() - seen,
          "pinned bytes", sum(map(len, data.values())))
    (root / "Tests.lean").write_text(artifact)
    controls(data, decode)


if __name__ == "__main__":
    _, mode, out, previous = sys.argv
    {"build": build, "replay": replay}[mode](Path(out).resolve(), Path(previous).resolve())
