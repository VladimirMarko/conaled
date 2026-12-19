"""Rebuild each installed packet release and compare with its sealed run."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
FREEZE = ROOT / "freeze"
BASE = FREEZE / "base"
MODULES = ("Provider.lean", "Entry.lean", "Main.lean")
HASHES = {
    "setH": "ee1e5d963ea6cc789042bde619c91995b0c42ac1f80b0b857481530f85e2348c",
    "freeze": "90b8eaaceb12cb4802bf57b9b270e9008d47fbbe88d5ccbd35ea4aa7b952a5d2",
    "setC": "a4b4239c8e0c8ca8d344a945f656add5a2eb93da839e0bb5680ee61e965dbef2",
    "setP": "b33c4b5f4c034f1be50991be4274f26818da444a7457e4f26fe22c0fd723d4e3",
    "setG": "3a2983309e486628ff9e2ea2f04cf595310bf55234c79dbbdb8571627c33d915",
}


def require(condition, label):
    if not condition:
        raise ValueError(label)


def verify(raw, expected):
    require(hashlib.sha256(raw).hexdigest() == expected, expected)


def load():
    for directory, digest in HASHES.items():
        path = ROOT / directory
        raw = (path / "SHA256SUMS").read_bytes()
        verify(raw, digest)
        for line in raw.decode().splitlines():
            expected, name = line.split()
            verify((path / name).read_bytes(), expected)
    raw = (ROOT / "attempts.json").read_bytes()
    verify(raw, "f73d33b0b1471a81abf770804d6f63e262c932fc594c8557f605523f140f124e")
    archive = json.loads(raw)
    raw = (ROOT / "hard.json").read_bytes()
    verify(raw, "313c1ab2a439904c33ab431e2b28fd5771c9c2dc6fba3d9ec66c1117b22014cc")
    extra = json.loads(raw)
    archive["contents"].update(extra["contents"])
    archive["arms"].update(extra["arms"])
    for digest, text in archive["contents"].items():
        verify(text.encode(), digest)
    return {name: {k: archive["contents"][v] for k, v in record["files"].items()}
            for name, record in archive["arms"].items()}


def check_start(arms, name):
    files = arms[name]
    parent = arms[name[0] + name[-1]] if len(name) == 3 else {}
    inputs = {f: parent.get(f, (BASE / f).read_text()) for f in MODULES}
    inputs["Brief.md"] = (ROOT / ("set" + name[-2]) / "Brief.md").read_text()
    inputs["Contract.md"] = (FREEZE / "Contract.md").read_text()
    inputs["check.py"] = (FREEZE / "check.py").read_text()
    inputs["submit.py"] = (ROOT / "submit.py").read_text()
    if name.endswith("A"):
        inputs["Hint.lean"] = (BASE / "Hint.lean").read_text()
    start = {f: key for key, f in map(str.split, files["start"].splitlines())}
    require(start.keys() == inputs.keys(), name)
    for f, data in inputs.items():
        verify(data.encode(), start[f])
    require(files["Main.lean"] == inputs["Main.lean"], name)
    if name[-2] == "C":
        require(files["Provider.lean"] == inputs["Provider.lean"], name)


def stable(log):
    # Compare diagnostics through the Lean error, excluding Python paths.
    lines = log.split("Traceback (most recent call last):")[0].splitlines()
    return [line for line in lines if not re.fullmatch(
        r"\w+\.(lean [01] [\d.]+s|olean \d+ bytes)", line)]


def audit(source, release, middle):
    parts = ["import Entry"]
    for change in release:
        check = "Middle.lean" if middle else "Expect.lean"
        path = ROOT / ("set" + change) / check
        parts.append(path.read_text().removeprefix("import Entry"))
    if "P" in release:
        parts.append((ROOT / "Storage.lean").read_text().removeprefix("import Entry"))
    if release == "H":
        parts.append((ROOT / "Cold.lean").read_text().removeprefix("import Entry"))
    path = source / "Audit.lean"
    path.write_text("\n".join(parts))
    return path


def replay(name, files, prefix, full):
    label = name + "/" + prefix
    hint = files[prefix + "mode"].strip() == "hint"
    status = int(files[prefix + "status"].split()[0])
    if not full and (hint or status):
        return
    middle = name.startswith("G") and prefix == "try-1/"
    with tempfile.TemporaryDirectory() as work:
        source = Path(work)
        command = [sys.executable, "-B", str(FREEZE / "check.py"), work]
        for f in MODULES:
            (source / f).write_text(files[prefix + f])
        if hint:
            require(name.endswith("A"), label)
            (source / "Hint.lean").write_bytes((BASE / "Hint.lean").read_bytes())
            command.append("--hint")
        elif status == 0:
            command.extend(["--expect", str(audit(source, name[:-1], middle))])
        result = subprocess.run(command, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        log = result.stdout
        if result.returncode != status or stable(log) != stable(files[prefix + "check.log"]):
            raise ValueError(label + "\n" + log)
        if not hint and status == 0:
            choice = "second" if name.startswith(("G", "H")) and not middle else "first"
            require("@Choice.prefer " + choice + "\n" in log, label)
            if "C" in name:
                require("direct_checked" in log, label)
        print(label, "advice" if hint else ("expected failure" if status else "passed"),
              *[line for line in log.splitlines() if re.match(r"^\w+\.lean [01] ", line)],
              flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="include advice and failed attempts")
    parser.add_argument("--show", nargs=2, metavar=("ARM", "FILE"))
    parser.add_argument("--arm", help="only replay one arm")
    args = parser.parse_args()
    arms = load()
    if args.show:
        arm, path = args.show
        print(arms[arm][path], end="")
        return
    if args.arm:
        require(args.arm in arms, args.arm)
    for name, files in arms.items():
        if args.arm and name != args.arm:
            continue
        check_start(arms, name)
        tries = sorted(k.removesuffix("mode") for k in files if k.endswith("/mode"))
        for f in MODULES:
            require(files[f] == files[tries[-1] + f], name)
        for prefix in tries:
            replay(name, files, prefix, args.all)


if __name__ == "__main__":
    main()
