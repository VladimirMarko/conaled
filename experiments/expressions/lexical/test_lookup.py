"""File and command controls for the lexical lookup experiment."""
from pathlib import Path
import json
import subprocess
import sys

here = Path(__file__).resolve().parent


def run(which):
    return json.loads(subprocess.check_output(
        [sys.executable, str(here / "lookup.py"), which], text=True))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run controls without -O")
    cross = run("Cross")
    assert cross["selectors"]["yes"] == [1, 44, "Counter", 8, "Init", "Bool.true"]
    assert [item[:2] for item in cross["uses"] if item[2] == "yes"] == [
        [33, 38], [33, 49], [40, 36], [40, 47]]
    tape = run("TapeExample")
    assert tape["selectors"]["yes"] == [1, 16, "Tape", 3, "Init", "Option.some"]
    assert tape["selectors"]["start"][2:] == ["Tape", 10, "Interface", "SingleDraw.start"]
    assert [58, 31, "start"] in tape["uses"]
    assert len(cross["uses"]) == 50
    third = next(i for i, use in enumerate(cross["uses"]) if use == [33, 38, "yes"])
    assert cross["states"][0]["rows"][third] == [
        "Counter:Init/Bool.true@8", "local.yes=-", "order=Counter,Tape",
        "Counter.yes=Init/Bool.true@8"]
    assert cross["states"][1]["rows"][third][0] == "Tape:Init/Option.some@3"
    def yes(index):
        return cross["states"][index]["rows"][third]
    assert yes(3)[0] == yes(4)[0] == "Counter:Init/Nat.zero@2"
    assert "Tape.zero=-" not in yes(3) and "Tape.zero=-" in yes(4)
    assert yes(5)[0] == "Tape:Init/Nat.succ@25"
    assert yes(6) == yes(5)
    assert yes(7)[0] == "cycle:yes"
    assert yes(8)[0] == "missing:flag"
    assert yes(9)[0] == "local:Init/Nat.zero@2"
    assert yes(10) == yes(5)
    assert yes(11)[0] == "Tape:Init/Option.some@3"
    start = tape["uses"].index([58, 31, "start"])
    assert tape["states"][-1]["rows"][start][0] == "Tape:Steps/SingleDraw.start@10"
    def changed(i):
        return cross["states"][i]["changes"]
    assert changed(1)["answer"] == [j for j, u in enumerate(cross["uses"]) if u[2] == "yes"]
    assert changed(1)["recheck"] == list(range(50))
    assert changed(4)["answer"] == []
    assert third in changed(4)["support"] and third not in changed(4)["provider"]
    assert changed(6)["recheck"] == []
    assert changed(12)["recheck"] and changed(12)["trace"] == []
    last = tape["states"][-1]["changes"]
    assert last["provider"] == [start] and last["answer"] == []
    from lookup import expand, catalogs, pinned
    tables = {p.stem: p.read_text() for p in catalogs.glob("*.bindings")}

    def refused(action, reason):
        try:
            action()
        except ValueError as ex:
            assert str(ex) == reason, ex
        else:
            raise AssertionError(reason)

    refused(lambda: pinned("Cross", b"new binding"), "unexpected Cross body")
    refused(lambda: expand("@Counter yes yes", tables),
            "line 1: duplicate yes first at (1, 'Counter')")
    refused(lambda: expand("@Counter yes\n@Tape yes", tables),
            "line 2: duplicate yes first at (1, 'Counter')")
    refused(lambda: expand("@Counter yes\n@No yes", tables), "line 2: unknown No.yes")
    refused(lambda: expand("@Counter yes", dict(tables, Other="(bad)")),
            "Other:1: expected a library binding")
    assert cross["states"][0]["prices"]["fresh"] == 350
    assert cross["states"][0]["prices"]["tree"] == 747
    assert cross["states"][6]["prices"]["tree"] == 2
    assert cross["states"][6]["prices"]["flat"] == 100
    assert cross["states"][1]["prices"]["tree"] == 945 + 46*3
    assert cross["states"][0]["prices"]["shared_flat"] == 362
    assert cross["states"][6]["prices"]["shared_flat"] == 102
    assert tape["states"][13]["prices"]["shared_flat"] == 44+46+3+12

    def totals(report):
        return {k: sum(state["prices"][k] for state in report["states"])
                for k in report["states"][0]["prices"]}

    assert totals(cross) == dict(fresh=5922, shared=3796, shared_flat=3323, flat=5305, tree=6712)
    assert totals(tape) == dict(fresh=5276, shared=3374, shared_flat=2918, flat=4399, tree=4943)
    assert [u[:2] for u in tape["uses"] if u[2] == "yes"] == [[40, 18], [41, 19]]
    refused(lambda: expand("@Tape yes\n@Counter yes", tables),
            "line 2: duplicate yes first at (1, 'Tape')")
    refused(lambda: expand("@Counter yes", dict(tables, Tape=tables["Tape"]*2)),
            "Tape:25: duplicate Maybe")

    def at(which, state, point):
        return subprocess.run([sys.executable, str(here / "lookup.py"), which, state, point],
                              capture_output=True, text=True)

    result = at("Cross", "4", "33:38")
    assert result.returncode == 0, result.stderr
    focus = json.loads(result.stdout)
    assert focus["use"] == [33, 38, "yes"]
    assert focus["selector"] == cross["selectors"]["yes"]
    assert focus["reads"] == yes(4)[1:]
    assert focus["answer"] == "Nat.zero" and focus["provider"] == ["Counter:Init", "2"]
    assert focus["changes"] == ["support", "trace", "recheck"]
    assert len(result.stdout.encode()) < 1024
    assert at("TapeExample", "0", "58:32").stderr == "no selected use starts at 58:32\n"
    assert at("Cross", "-1", "33:38").stderr == "choose a state from 0 through 13\n"
