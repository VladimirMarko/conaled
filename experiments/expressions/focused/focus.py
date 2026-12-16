"""Report a failed flat project body at its source occurrence."""
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

import forms


def position(text, token):
    prefix = text[:token.start()]
    return prefix.count("\n")+1, len(prefix.split("\n")[-1])+1


def source_error(path, reason):
    match = re.fullmatch(r"line (\d+): unknown name (\w+)", reason)
    if match:
        text = path.read_text()
        rows = list(re.finditer(r"[^\s()]+", text))
        hits = [r for r in rows if r[0] == match[2]]
        if len(hits) == 1:
            line, column = position(text, hits[0])
            return f"{path.name}:{line}:{column} {match[2]} unknown name"
    return f"{path.name} {reason}"


def sites(text, generated):
    words = list(re.finditer(r"[()]|[^()\s]+", text))
    depth, starts = 0, []
    for i, w in enumerate(words):
        if w[0] == "(":
            if depth == 0:
                starts.append(i)
            depth += 1
        elif w[0] == ")":
            depth -= 1
    starts.append(len(words))
    entries = forms.forms(text, word=r"[a-zA-Z][a-zA-Z0-9_]*")
    found = {}
    rows = generated.splitlines()
    row = 0
    for i, (line, form) in enumerate(entries):
        if form[0] not in ("prove", "def"):
            continue
        row = rows.index(f"-- source line {line}", row) + 2
        # Parentheses and leaf positions survive in ordinary applications.
        target = list(re.finditer(r"[()]|[^()\s]+", rows[row]))
        end = starts[i+1]-1
        start = end - 1
        if words[start][0] == ")":
            depth = 1
            while depth:
                start -= 1
                depth += (words[start][0] == ")") - (words[start][0] == "(")
        raw = words[start:end]
        if any(t[0] in ("fn", "all", "compute") for t in raw):
            continue
        if len(raw) != len(target):
            continue
        if any((a[0] if a[0] in "()" else "") != (b[0] if b[0] in "()" else "")
               for a, b in zip(raw, target)):
            continue
        stack = []
        for j, (a, b) in enumerate(zip(raw, target)):
            if a[0] == "(":
                stack.append(j)
            if a[0] == ")":
                first = stack.pop()
                if raw[first+1][0] != "(":
                    for start_at, stop in [(first, j), (first+1, j-1)]:
                        found[row+1, target[start_at].start(), target[stop].end()] = (
                            *position(text, raw[first+1]), raw[first+1][0] + " (application)")
            if a[0] not in "()":
                address = position(text, a)
                found[row+1, b.start(), b.end()] = (*address, a[0])
    return found


def capture(root, **values):
    values["files"] = {p.name: sha256(p.read_bytes()).hexdigest()
                       for p in root.iterdir() if p.is_file() and p.suffix != ".olean"}
    (root / "result").write_text(json.dumps(values))
    return display(root)


def verified(root):
    meta = json.loads((root / "result").read_text())
    for name, previous in meta["files"].items():
        path = root / name
        if not path.is_file() or sha256(path.read_bytes()).hexdigest() != previous:
            raise ValueError("stale capture " + name)
    return meta


def display(root):
    meta = verified(root)
    src = meta["source"]
    lean = meta["unit"]
    if meta.get("frontend"):
        print(source_error(root / src, (root / "messages").read_text()))
        print("full log", root / "messages")
        return 1
    mapped = sites((root / src).read_text(), (root / lean).read_text())
    if not meta["status"]:
        print("unit accepted")
        return 0
    for message in map(json.loads, (root / "messages").read_text().splitlines()):
        if message["severity"] != "error":
            continue
        start, end = message["pos"], message.get("endPos")
        hit = None
        if message["fileName"] == lean and end and start["line"] == end["line"]:
            hit = mapped.get((start["line"], start["column"], end["column"]))
        location = (f"{src}:{hit[0]}:{hit[1]} {hit[2]}" if hit else
                    f"{message['fileName']}:{start['line']}:{start['column']}")
        reason = message["data"]
        print(location, reason.splitlines()[0])
        if "\nhas type\n" in reason and "\nbut is expected to have type\n" in reason:
            actual, expected = reason.split("\nhas type\n", 1)[1].split("\nbut is expected to have type\n", 1)
            expected = re.split(r"\n(?:in the application|the following variables)", expected)[0]
            for label, value in (("given", actual), ("needed", expected)):
                line = " ".join(value.split())
                print(" ", label, line[:120] + ("…" if len(line) > 120 else ""))
        if "implicit lambda feature" in reason:
            print("  implicit lambda introduced", reason.split("implicit lambda feature\n")[-1].splitlines()[0].strip())
    print("full log", root / "messages")
    return 1


def main(path, root):
    if path != "read":
        api = runpy.run_path(str(Path(forms.__file__).with_name("forms-project.py")))
        source = Path(path)
        root.mkdir()
        dest = root / source.name
        dest.write_bytes(source.read_bytes())
        try:
            units, _, providers = api["build"](dest)
            api["check_providers"](providers)
        except ValueError as error:
            (root / "messages").write_text(str(error))
            return capture(root, source=source.name, unit=None, frontend=True)
        name = "AuthorFile_" + source.stem + ".lean"
        (root / name).write_text(units[source.stem])
        run = subprocess.run(["lean", "-EhasSorry", "-j1", "--json", name],
                             cwd=root, capture_output=True)
        (root / "messages").write_bytes(run.stdout)
        (root / "stderr").write_bytes(run.stderr)
        return capture(root, source=source.name, unit=name, status=run.returncode)
    return display(root)


def signature(root, alias):
    meta = verified(root)
    if meta.get("frontend"):
        raise ValueError("no compiled unit")
    text = (root / meta["source"]).read_text()
    for _, entry in forms.forms(text, word=r"[a-zA-Z][a-zA-Z0-9_]*"):
        match entry:
            case ["library", _, parts, name] if alias == name:
                break
            case ["use", *names] if alias in names:
                parts = ["SquareKit", "Author", alias]
                break
    else:
        raise ValueError("not a library alias")
    # Only reproduce a check emitted for this exact path in the saved unit.
    ref = "#check @_root_." + ".".join(f"«{part}»" for part in parts)
    if entry[0] == "use":
        ref = f"#check @_root_.SquareKit.Author.«{alias}»"
    rows = (root / meta["unit"]).read_text().splitlines()
    answers = [m["data"] for m in map(json.loads, (root / "messages").read_text().splitlines())
               if m["severity"] == "information" and m["fileName"] == meta["unit"]
               and 1 <= m["pos"]["line"] <= len(rows)
               and rows[m["pos"]["line"] - 1] == ref]
    if len(set(answers)) != 1:
        raise ValueError("no unique signature in this capture")
    print(answers[0])
    return 0


def selected(root, path):
    meta = verified(root)
    if meta.get("status") != 0:
        raise ValueError("watch needs two successful captures")
    text = (root / meta["source"]).read_text()
    *earlier, last = [row for _, row in forms.forms(text, word=r"[a-zA-Z][a-zA-Z0-9_]*")]
    if last[0] not in ("prove", "def"):
        raise ValueError("expected final declaration")
    context = [earlier, last[:-1]]
    term = last[-1]
    for n in map(int, path.split(".")):
        if (not isinstance(term, list) or not 0 < n < len(term)
                or not isinstance(term[0], str) or term[0] in ("all", "fn")):
            raise ValueError("expected named application argument")
        context.append((term[0], len(term)))
        term = term[n]
    if not isinstance(term, str):
        raise ValueError("expected one name")
    return context, term


def watch(old, new, path):
    before, expected = selected(Path(old), path)
    after, found = selected(Path(new), path)
    if before != after:
        raise ValueError("changed statement, scope or route")
    if expected != found:
        print(f"argument {path} expected {expected}, found {found}")
        return 1
    print(f"argument {path} kept {found}")
    return 0


if __name__ == "__main__":
    try:
        if sys.argv[1:2] == ["signature"] and len(sys.argv) == 4:
            sys.exit(signature(Path(sys.argv[2]), sys.argv[3]))
        if sys.argv[1:2] == ["watch"] and len(sys.argv) == 5:
            sys.exit(watch(*sys.argv[2:]))
        if len(sys.argv) != 3:
            raise ValueError("expected SOURCE|read DIR, signature DIR NAME or watch OLD NEW PATH")
        sys.exit(main(sys.argv[1], Path(sys.argv[2])))
    except (ValueError, OSError) as error:
        print(error)
        sys.exit(2)
