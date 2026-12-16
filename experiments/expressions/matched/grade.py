"""Check the author's expression before testing its independent reference."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import time
from spine import calls


def scan(text):
    return re.findall(r"[a-zA-Z0-9]+|[^\s]", text)


def require(ok, note):
    if not ok:
        raise ValueError(note)


def invoke(*argv):
    p = subprocess.run(argv, capture_output=True, text=True)
    if p.returncode:
        raise ValueError(p.stdout + p.stderr)


def check(source, mode, reference, tmp):
    data = (source / "answer").read_bytes()
    entry = data.decode()
    require(0 < len(data) <= 8192 and len(scan(entry)) <= 2048, "size")
    lines = entry.strip().splitlines()
    require(mode == "lean" or len(lines) == (2 if mode == "alike" else 1), "expected just goal")
    if mode == "alike":
        require(lines[0].split()[:1] == ["goal"] and lines[1].split()[:1] == ["goal"],
                "expected goal")
        body = lines[1].partition("=")[2]
    else:
        require(entry.split()[:2] == ["def", "goal"], "expected def goal")
        body = entry.partition(":=")[2]
    require(body, "missing body")
    starter = (source / "starter").read_text()
    signature = entry.partition("=" if mode == "alike" else ":=")[0]
    require(scan(signature) == scan((reference.parent / (mode + ".sig")).read_text()),
            "check goal binders and their types against the requested interface")
    if mode == "lean":
        # Only local arguments, the advertised earlier map and transport.
        rest = re.sub(r"hB\.transport|[a-zA-Z][a-zA-Z0-9]*|[()\s]", "", body)
        words = re.findall(r"hB\.transport|[a-zA-Z][a-zA-Z0-9]*", body)
        require(not rest and set(words) <= set("hB hx hy hz hp hq hr hs ht hu hB.transport v".split()),
                "use only the advertised operations")
        data = starter + entry.strip() + "\nend\nend Candidate\n"
        selected = "Candidate.goal"
        uses = words.count("v")
    else:
        path = tmp / ("Input." + mode)
        path.write_text(starter + entry.strip() + "\n")
        invoke(sys.executable, "-B", "surface.py", path.name, "Candidate.lean")
        data = Path("Candidate.lean").read_text()
        selected = "Surface.decl1"
        uses = data.split("def decl1")[-1].count("decl0 ")
    Path("Candidate.lean").write_text(data)
    invoke("lean", "-j1", "-EhasSorry", "-o", "Candidate.olean", "Candidate.lean")
    require(uses == int((reference / "uses").read_text()), "check earlier call count")
    Path("Test.lean").write_text("import Candidate\nimport Gold\n"
                                f"theorem agreed : @{selected} = @Gold.goal := rfl\n")
    try:
        invoke("lean", "-j1", "-EhasSorry", "Test.lean")
    except ValueError:
        raise ValueError("typechecked but did not match the required derivation") from None


    require(calls(body, mode == "lean") == (reference / "path").read_text().split(),
            "check location of earlier calls")


def run(source, mode, reference, output):
    # Record the independent decision without giving corrective feedback.
    output.mkdir()
    for s in ("answer", "decision", "starter"):
        shutil.copyfile(source / s, output / s)
    require((output / "decision").read_text().strip() in ("yes", "no"), "expected yes or no")
    os.chdir(output)
    for s in ("Root.olean", "surface.py"):
        shutil.copyfile(reference.parent / s, s)
    shutil.copyfile(reference / "Gold.olean", "Gold.olean")
    os.environ["LEAN_PATH"] = str(output) + ":" + os.environ["LEAN_PATH"]
    check(output, mode, reference, output)


if __name__ == "__main__":
    start = time.monotonic()
    source, mode, reference, output = sys.argv[1:]
    folder = Path(output).resolve()
    stamp = time.time_ns()
    try:
        run(Path(source).resolve(), mode, Path(reference).resolve(), folder)
        feedback = "accepted"
    except ValueError as e:
        feedback = str(e)
    (folder / "timestamp").write_text(str(stamp))
    (folder / "elapsed").write_text(str(time.monotonic() - start))
    data = (feedback + "\n").encode()[:2048]
    (folder / "feedback").write_bytes(data)
    sys.stdout.buffer.write(data)
    sys.exit(int(feedback != "accepted"))
