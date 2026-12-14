"""Build inputs for replay. Run from the repository root."""
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def inputs(kind):
    if kind == "doc":
        source = HERE.parent / "author/edit.forms"
        start = "(def marked "
    else:
        source = HERE.parent / "style/style.forms"
        start = "(def trial "
    end = "(use Word emptyWord "
    text = source.read_text()
    if text.count(start) != 1 or text.count(end) != 1 or text.index(start) >= text.index(end):
        raise ValueError(f"check example boundaries in {source}")
    return text[:text.index(start)], text[text.index(start):text.index(end)], text[text.index(end):]


def expand(plan, program):
    return subprocess.check_output([sys.executable, HERE / "intro.py", plan, program], text=True)


def prepare(root, kind):
    prefix, original, tail = inputs(kind)
    library = HERE / kind
    rules = (library / "rules.forms").read_text()
    packing = (library / "pack.forms").read_text()
    claim = "(prove built () (Generated trial) trialProof)\n"

    def write(name, middle):
        client = tail
        if kind == "style" and name in ("packed", "auto"):
            marker = "    (h stamp\n"
            if tail.count(marker) != 1 or not tail.endswith(" m))))\n"):
                raise ValueError("check the final stamp witness in style.forms")
            evidence = "(ok safeStamp)" if name == "packed" else "stampIntro"
            client = tail.split(marker)[0] + f"    (h stamp {evidence})))\n"
        target = root / kind / name
        target.mkdir(parents=True)
        (target / "input.forms").write_text(prefix + middle + client)

    write("old", original)
    write("template", (library / "template.forms").read_text() + (library / "use.forms").read_text())
    write("packed", rules + packing + (library / "example.forms").read_text())
    program = library / "program.forms"
    write("auto", rules + expand(library / "plan", program) + claim)
    if kind == "doc":
        write("shared", rules + packing + (library / "packed-extra.forms").read_text())
        extra = root / kind / "changed.forms"
        extra.write_text(program.read_text() + (library / "extra.forms").read_text())
        for route in ("plan", "choice"):
            write(route, rules + (library / "alias.forms").read_text()
                  + expand(library / route, extra) + claim
                  + (library / "unsupported.forms").read_text()
                  + (library / "fallback.forms").read_text())


if __name__ == "__main__":
    for grammar in ("doc", "style"):
        prepare(Path(sys.argv[1]), grammar)
