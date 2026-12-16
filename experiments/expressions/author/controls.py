"""Check the project query and a same-reference dependency edit."""
import json
from pathlib import Path
import subprocess
import sys


def query(source, alias, *, blocked=None):
    tool = Path(__file__).with_name("project_goal.py")
    result = subprocess.run([sys.executable, "-B", tool, source, alias],
                            text=True, capture_output=True)
    if blocked is not None:
        if result.returncode != 1 or result.stdout or blocked not in result.stderr:
            raise ValueError(f"expected {blocked}, got {result}")
        return
    if result.returncode or result.stderr:
        raise ValueError(result.stderr)
    return json.loads(result.stdout)


def main(root):
    work = root / "open"
    work.mkdir()
    source = work / "Trial.forms"
    dep = work / "TapeExample.forms"
    trial = root / "assisted"
    text = (trial / source.name).read_text()
    proof = "(then_ok g e red one (p lhs) (p rhs) (q lhs) (q rhs) (h lhs) (h rhs))"
    assert text.count(proof) == 1
    source.write_text(text.replace(proof, "?step"))
    original = (trial / dep.name).read_text()
    dep.write_text(original)
    answer = query(source, "then_ok")
    assert (answer["line"], answer["column"], answer["site"]) == (53, 3, "?step")
    assert answer["provider"] == "Interface" and "SingleDraw.then_ok" in answer["signature"]
    assert "SingleDraw.Fits" in answer["goal"] and "Good" in answer["signature"]
    assert [x[0] for x in answer["context"]] == ["user_" + n for n in "sgepqh"]
    route = query(source, "lhs")
    assert route["provider"] == "TapeExample" and "user_lhs" in route["signature"]
    assert route["project"] == answer["project"]
    dep.write_text(original + "\n(def extra () Number one)\n")
    changed = query(source, "then_ok")
    assert answer.pop("project") != changed.pop("project") and answer == changed
    dep.write_text(original + "\n(def extra () Number blue)\n")
    query(source, "then_ok", blocked="blocked dependency TapeExample")
    dep.write_text(original.replace("lhs", "moved"))
    query(source, "then_ok", blocked="missing TapeExample.lhs")
    dep.write_text(original)
    query(source, "unknown", blocked="select one")
    print("checked goal, aliases, changed project, bad and missing imports")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
