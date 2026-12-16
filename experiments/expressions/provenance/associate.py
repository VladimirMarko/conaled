"""Measure fresh binding against selected fixture paths. Only run trusted projects."""
from dataclasses import dataclass, replace
from pathlib import Path
import shutil
import subprocess
import sys
from time import perf_counter

ROOT = Path.cwd()


def command(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd)


@dataclass(frozen=True)
class Request:
    run: int
    source: bytes
    generated: bytes
    emitter: bytes
    toolchain: tuple
    options: tuple
    providers: tuple
    loaded: tuple
    owner: str
    helper: str
    site: str


def file(path):
    return path.resolve(strict=True), path.read_bytes()


def snapshot(path, tag, site, options):
    deps = command("lean", "--deps", "Project.lean", cwd=path).decode().splitlines()
    exe = Path(shutil.which("lean"))
    return Request(tag, (path / "source.forms").read_bytes(), (path / "Project.lean").read_bytes(),
                   file(Path("scripts/forms.py"))[1],
                   (file(exe), command("lean", "--version"), file(Path("lean-toolchain"))),
                   options, tuple(file(Path(dep)) for dep in deps), file(path / "Project.olean"),
                   "AuthorText.user_certified", "AuthorText.user_certified._proof_1", site)


def emitted(path):
    return command(sys.executable, "scripts/forms.py", "emit", path / "source.forms")


def measure(out):
    start = perf_counter()
    opts = ("-j1", "-EhasSorry")
    requests = {}
    for tag, (name, site) in enumerate([("inline", "x"), ("manual", "x"), ("two", "fxx"),
                                         ("options", "x")]):
        path = out / name
        flags = opts + (("-Dpp.universes=true",) if name == "options" else ())
        expected = emitted(path)
        if (expected == (path / "Project.lean").read_bytes()) != (name != "manual"):
            raise ValueError(name)
        command("lean", *flags, "-o", "Project.olean", "./Project.lean", cwd=path)
        requests[name] = snapshot(path, tag, site, flags)
        (path / "expected.bin").write_bytes(requests[name].loaded[1])
    a, b, c, d = (requests[k] for k in ("inline", "manual", "two", "options"))
    if a.source != b.source or a.loaded[1] == b.loaded[1] or a.generated == b.generated:
        raise ValueError("history control")
    if a.source != d.source or a.generated != d.generated or a.options == d.options:
        raise ValueError("options control")
    for key, claim in requests.items():
        if snapshot(out / key, claim.run, claim.site, claim.options) != claim:
            raise ValueError("unstable inputs")
    for k, v in [("run", 20), ("options", d.options), ("loaded", (a.loaded[0], b.loaded[1])),
                 ("helper", b.owner), ("owner", a.helper), ("providers", a.providers[::-1]),
                 ("generated", b.generated), ("source", c.source), ("toolchain", ())]:
        if replace(a, **{k: v}) == a:
            raise ValueError(k)
    if replace(c, site="xx") == c:
        raise ValueError("other occurrence")
    print("build and compare seconds", round(perf_counter() - start, 3))


if __name__ == "__main__":
    measure(Path(sys.argv[1]).resolve())
