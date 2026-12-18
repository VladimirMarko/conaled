"""Closed catalogue, trusted flat headers and one in-memory installer from #1348."""
from ast import literal_eval
from collections import Counter
from pathlib import Path
import sys

from check import execute, parse
from installation import Install, lean
from observe import flatten

HERE = Path(__file__).resolve().parent
PULL = "StreamBlocks.Pull.LibraryChoice"
HOLD = PULL + ".Full"


def resolve(imports, preference, need_first):
    # Candidate generation only. Lean and the requested observation check the result.
    for name in preference:
        if name in imports and (not need_first or name == "Full"):
            return name
    return None


def pin(store, imports, name, first=False):
    if name not in imports or name not in ("Weights", "Full"):
        raise ValueError("missing")
    if first and name != "Full":
        raise ValueError("first coordinate")
    return (name, HOLD if name == "Full" else PULL, first, store.check(name, {}))


def replay(store, imports, receipt):
    name, space, first, _ = receipt
    if pin(store, imports, name, first) != receipt:
        raise ValueError("changed")
    # Instantiate the provider explicitly. No call to resolve here.
    proof = "" if not first else """
theorem first_visible (z : Nat × Nat) : (picked.project z).1 = z.1 := rfl
"""
    store.unit("Chosen", f"""import {name}
namespace {PULL}
def picked := {space}.offer (0,0) (multiples 3 (some 62))
#print picked
#check picked.seed
#check picked.step
{proof}
theorem certified (ns : List Nat) :
    let k := project (0,0)
    let r := retainLoop k.right
    let code := generate (optimize k picked r)
    ns.foldl (Pulls.resume (sticky code.step)) ([],some code.beginAt) =
      Prod.map id (Option.map (projectAt k picked r))
        (ns.foldl (Pulls.resume (sticky k.tick)) ([],some k.beginAt)) :=
  small_replay _ _ _ ns

#eval logCase "pinned" (generate (optimize (project (0,0)) picked (retainLoop _)))
end {PULL}
""")
    print("pinned", receipt)
    log = store.path("Chosen", "log").read_text()
    print(log.partition("setup ")[0].strip())
    return log


def refuse(reason, *args):
    try:
        replay(*args)
    except ValueError as error:
        if str(error) == reason:
            print("refused", reason)
            return
        raise
    raise RuntimeError("accepted stale choice")


def machine(lines):
    _, name, seed, body = next(lines).split()
    counts = Counter()
    state = execute(parse(next(lines), int(seed)), (), counts)
    assert sum(counts.values()) == int(seed)
    code = parse(next(lines), int(body))
    assert flatten(state) == literal_eval(next(lines).removeprefix("seed "))
    trace = [state]
    while (line := next(lines)) != "finish":
        tag, work, route, data = line.split(maxsplit=3)
        local = Counter()
        reply, state = execute(code, ((), state), local)
        assert tag == "step" and local["IF"] == len(route)
        assert int(work) == sum(local.values())
        assert flatten((reply, state)) == literal_eval(data)
        counts.update(local)
        trace.append((reply, state))
    print(name, "setup", seed, "body", body, "setup + ticks", sum(counts.values()))
    return trace


def main(root):
    store = Install(root)
    def read(file):
        return (HERE / file).read_text()

    store.unit("Project", read("Project.lean"))
    old = store.check("Project", {})
    print("original", store.costs())
    store.reset()
    weights = read("Weights.lean")
    store.unit("Weights", weights)
    store.unit("Caller", read("Caller.lean"))
    print("explicit", store.costs())
    rows = iter(store.path("Caller", "log").read_text().splitlines())
    rich, small = machine(rows), machine(rows)
    assert next(rows, None) is None and len(rich) == len(small) == 14
    for (reply, ((left, right), held)), (answer, ((value, rest), pending)) in zip(
            rich[1:], small[1:], strict=True):
        assert (reply, right, held) == (answer, rest, pending)
        assert left[0] + 2 * left[1] == value
    store.reset()
    store.unit("Full", f"""import Project
namespace {HOLD}
def offer (a : Nat × Nat) (gate : Demand) := retainLoop (source a gate)
end {HOLD}
""")
    both = ["Weights", "Full"]
    choice = pin(store, both, resolve(both, both, False))
    log = replay(store, both, choice)
    assert machine(iter(("setup " + log.split("setup ", 1)[1]).splitlines())) == small
    print("discovered", store.costs())
    store.reset()
    assert resolve(both, both[::-1], False) == "Full"
    assert resolve(both, both, True) == "Full"
    assert resolve(["Weights"], both, True) is None
    assert replay(store, both[::-1], choice) == log and not store.built
    print("reordered", store.costs())
    refuse("missing", store, ["Full"], choice)
    refuse("first coordinate", store, both, ("Weights", PULL, True, choice[-1]))
    full = pin(store, both, "Full", True)
    other = replay(store, both, full)
    assert machine(iter(("setup " + other.split("setup ", 1)[1]).splitlines())) == rich
    # The ordinary sum side condition genuinely fails on these update columns.
    bad = lean(root, "--stdin", stdin=f"""import Project
namespace {PULL}
example : (Counter.mk (0,0) ⟨0,2,0⟩ ⟨1,1,1⟩ (multiples 3)).Eligible := by
  unfold Counter.Eligible
  decide
end {PULL}
""")
    if not bad.returncode or "is false" not in bad.stdout + bad.stderr:
        raise RuntimeError(bad.stdout + bad.stderr)
    print("rejected unavailable sum premise")
    store.reset()
    changed = weights.replace("2 2 rfl rfl rfl z", "2 2 (by decide) rfl rfl z")
    assert changed != weights
    store.unit("Weights", changed)
    assert not store.accepts("Caller") and store.accepts("Chosen")
    refuse("changed", store, both, choice)
    again = replay(store, both, pin(store, both, "Weights"))
    assert again.split("setup ")[-1] == log.split("setup ")[-1]
    store.unit("Caller", read("Caller.lean"))
    print("new proof", store.costs())
    store.path("Weights", "olean").unlink()
    assert not store.accepts("Chosen") and store.check("Project", {}) == old
    store.unit("Weights", weights)
    store.unit("Caller", read("Caller.lean"))
    replay(store, both, pin(store, both, "Weights"))
    store.reset()
    store.unit("Bridge", (HERE.parents[1] / "existing-language-frontends/finite/Bridge.lean").read_text())
    bridge = store.check("Bridge", {})
    store.unit("Boolean", read("Boolean.lean"))
    print("circuits", store.costs())
    token = store.check("Boolean", {})
    circuit_client = """import Boolean
open Surfaces
#check Compact.replay
#guard (Compact.offer false).tickWork < (build original false).tickWork
"""
    store.unit("Consumer", circuit_client)
    store.unit("Boolean", read("Boolean.lean") + "\n-- library patch\n")
    assert store.check("Boolean", {}) != token and store.check("Bridge", {}) == bridge
    assert not store.accepts("Consumer")
    store.unit("Consumer", circuit_client)
    assert store.accepts("Consumer")
    print("reinstalled", store.costs())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main(Path(sys.argv[1]))
