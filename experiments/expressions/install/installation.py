"""Single-writer experiment with a fixed external environment and flat imports."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

FIXED = {"Init", "JointPull", "Lean"}
HERE = Path(__file__).resolve().parent


def digest(data):
    return sha256(data).hexdigest()


def lean(root, *args, stdin=None):
    env = dict(os.environ, LEAN_PATH=f"{root}:" + os.environ["LEAN_PATH"])
    return subprocess.run(["lean", "-j2", "-EhasSorry", *args], cwd=root, env=env,
                          input=stdin, capture_output=True, text=True)


class Install:
    """Records live outside the installation. Only this producer writes them."""
    def __init__(self, root):
        self.root = root
        root.mkdir(exist_ok=True)
        self.record = {}
        self.reset()

    def reset(self):
        self.built = []
        self.examined = []
        self.bytes_read = 0

    def path(self, name, suffix):
        return self.root / f"{name}.{suffix}"

    def check(self, name, seen):
        if name in seen:
            return seen[name]
        self.examined.append(name)
        rec = self.record[name]
        for suffix, field in [("lean", "source"), ("olean", "object"), ("log", "log")]:
            data = self.path(name, suffix).read_bytes()
            self.bytes_read += len(data)
            if digest(data) != rec[field]:
                raise ValueError(f"stale {name}.{suffix}")
        for module, key in rec["imports"]:
            if self.check(module, seen) != key:
                raise ValueError(f"stale input {module} for {name}")
        seen[name] = digest(json.dumps(rec, sort_keys=True).encode())
        return seen[name]

    def accepts(self, name):
        try:
            self.check(name, {})
            return True
        except (KeyError, FileNotFoundError, ValueError):
            return False

    def unit(self, name, source, *, broken=False):
        # Trusted fixture headers, one simple import per line, dependencies first.
        inputs = []
        seen = {}
        for module in re.findall(r"^import (\w+)$", source, re.M):
            if module not in FIXED:
                inputs.append((module, self.check(module, seen)))
        key = digest(source.encode())
        prior = self.record.get(name)
        if prior and prior["source"] == key and self.accepts(name):
            return
        self.record.pop(name, None)
        self.built.append(name)
        self.path(name, "olean").unlink(missing_ok=True)
        self.path(name, "lean").write_text(source)
        proc = lean(self.root, "-o", name+".olean", name+".lean")
        log = proc.stdout + proc.stderr
        self.path(name, "log").write_text(log)
        if broken:
            self.path(name, "olean").unlink(missing_ok=True)
            if not proc.returncode or "Type mismatch" not in log:
                raise ValueError(log)
            return
        if proc.returncode:
            raise ValueError(log)
        self.record[name] = dict(source=key, imports=inputs, log=digest(log.encode()),
                                 object=digest(self.path(name, "olean").read_bytes()))

    def execute(self, query):
        if not self.accepts("SelectedPull"):
            raise ValueError("no runnable entry")
        proc = lean(self.root, "--stdin", stdin="import SelectedPull\n" + query)
        if proc.returncode:
            raise ValueError(proc.stdout + proc.stderr)
        return proc.stdout.strip()

    def costs(self):
        stored = sum(self.path(name, ext).stat().st_size
                     for name in self.record for ext in ("lean", "olean", "log"))
        return dict(built=self.built, visited=len(self.examined), read=self.bytes_read,
                    files=stored, receipts=len(json.dumps(self.record).encode()))


def source(name):
    return (HERE / (name+".lean")).read_text()


def release(project, choice, edit):
    if choice not in ("rich", "compact") or edit not in ("base", "proof", "broken"):
        raise ValueError("unknown release")
    project.reset()
    for name in ("Interface", "Engines"):
        project.unit(name, source(name))
    project.unit("SelectedPull", source("SelectedPull").replace("instance] rich", "instance] "+choice))
    run = project.execute("#eval (InstalledPull.result [6,0,1,7], InstalledPull.probe)")
    selected = project.path("SelectedPull", "log").read_text().strip()
    before = project.accepts("CheckPull")
    project.unit("Proofs", source("Proofs"))
    review = source("Review")
    if edit != "base":
        proof = ("Eq.trans (List.reverse_reverse xs) (Eq.refl xs)"
                 if edit == "proof" else "Eq.refl xs")
        review = review.replace("List.reverse_reverse xs", proof)
    project.unit("Review", review, broken=edit == "broken")
    valid = project.accepts("CheckPull")
    if edit != "broken":
        project.unit("CheckPull", source("CheckPull").replace("rich_correct", choice+"_correct"))
        project.unit("InspectPull", source("InspectPull"))
    else:
        for name in ("CheckPull", "InspectPull"):
            if project.accepts(name):
                raise ValueError("stale theorem")
            project.record.pop(name, None)
            project.path(name, "olean").unlink(missing_ok=True)
    inspect = (project.path("InspectPull", "log").read_text().strip()
               if project.accepts("InspectPull") else None)
    return dict(selected=selected, run=run, certified=project.accepts("CheckPull"),
                inspect=inspect), dict(prior=before, afterProof=valid, **project.costs())


def resolve(out, rows):
    """Clean lexical oracle for the frozen history, separate from invalidation."""
    queries = ["import Routes"]
    for order, overlay in rows:
        provider = f'(some "{overlay}")' if overlay else 'none'
        queries.append(f'#eval IO.println (InstalledPull.lookup {json.dumps(order)} {provider} "clock")')
    proc = lean(out, "--stdin", stdin="\n".join(queries))
    if proc.returncode:
        raise ValueError(proc.stdout + proc.stderr)
    return proc.stdout.splitlines()


def refresh(previous, cell, fresh):
    if previous is not None:
        support = {entry.split("=")[0] for entry in previous.split()[1:]}
        if cell not in support:
            return previous, 0
    return fresh, len(fresh.split()) - 1



def observations(run, require, cap=None):
    """Only the first saved stack and first tick charge are private extensions."""
    values, checkpoint, charge = run
    if require and checkpoint != [1,0,0,0,1,0,0,1,0]:
        return "first saved result differs"
    if cap is not None and charge > cap:
        return "first tick exceeds cap"
    return values


def whole(root, reply, choice):
    """Compare with a single unit, using the same sources in dependency order."""
    directory = root / "whole"
    directory.mkdir()
    parts = ["import JointPull", "import Lean"]
    for name in ["Interface", "Engines", "SelectedPull", "Proofs", "Review",
                 "CheckPull", "InspectPull"]:
        path = root / (name + ".lean")
        part = path.read_text() if path.exists() else source(name).replace("rich_correct", choice+"_correct")
        parts += [line for line in part.splitlines() if not line.startswith("import ")]
    parts.append("#eval (InstalledPull.result [6,0,1,7], InstalledPull.probe)")
    file = directory / "Whole.lean"
    file.write_text("\n".join(parts)+"\n")
    result = lean(directory, "-o", "Whole.olean", "Whole.lean")
    log = result.stdout + result.stderr
    (directory / "output").write_text(log)
    if reply["certified"]:
        if result.returncode:
            raise ValueError(log)
        assert log.replace("_private.Whole.", "_private.Review.").strip() == "\n".join(
            reply[key] for key in ["selected", "inspect", "run"])
        return (directory / "Whole.olean").stat().st_size
    assert result.returncode and "Type mismatch" in log and "xs.reverse.reverse = xs" in log
    return 0
