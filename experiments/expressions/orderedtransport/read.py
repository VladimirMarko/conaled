"""Check one of the two fixed trial signatures and emit a Lean review."""
from pathlib import Path
import sys

from spine import calls
from surface import tokens


def demand(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(mode, folder, answer):
    demand(mode in ("slean", "alike"), "unknown syntax")
    sep = "=" if mode == "alike" else ":="
    header, delimiter, body = answer.read_text().partition(sep)
    expected = (folder / (mode + ".sig")).read_text()
    demand(delimiter and tokens(header) == tokens(expected), "expected trial telescope")
    ts = tokens(body)
    demand(set(ts) <= set("p q r s t u v B transport ( )".split()), "unexpected token")
    groups = calls(body, False)
    demand(all(len(g) in (1, 2) and set(g) <= set("pqrst") for g in groups),
           "expected labelled paths")
    return groups


def script(groups):
    def line(g):
        action = '.via "v" ' if len(g) == 2 else '.single '
        return "⟨" + action + " ".join(g) + ", none⟩"
    return "def src : Script := [" + ", ".join(map(line, groups)) + "]"


def intent(order, index):
    demand(set(order) <= set("pqrst") and 0 <= index < len(order), "invalid request")
    return ("def goal : Request Path := ⟨[" + ",".join(order) + "], " + str(index) +
            ", ⟨" + order[index] + ', some "v"⟩⟩')


if __name__ == "__main__":
    _, folder, mode, answer, order, position = sys.argv
    actions = read(mode, Path(folder), Path(answer))
    text = Path("Replay.lean.in").read_text()
    print(text.replace("-- REQUEST", intent(order, int(position) - 1))
          .replace("-- SOURCE", script(actions)), end="")
