"""Recognize two independent representations. Emit closed Lean obligations."""
from recognize import helper_graph, require, scoped, unary

CHOICES = {"Left": ("clean", "clean", ".call 0"),
           "Right": ("proxy", "backwards", ".call 2"),
           "Twice": ("cancel", "cancel", ".call 3"),
           "Noticed": ("announce", "announce", ".call 4")}
OLD = {"plain": "keep", "harmless": "appendEmpty", "empty": "drop",
       "backwards": "flip", "nested": "flip", "dormant": "keep", "local": "drop"}


def source(name, trace, base):
    initial, final, edge = CHOICES[name]
    require(f"FACT {name}.caller supply {initial} {final} fun (w : Bits) => supply w" in
            trace.splitlines(), "unmatched scope")
    for stage, op, ty in [("init", initial, "List Bool"), ("saveBase", final, "List Bool"),
                          ("saveImpure", final, "tobj")]:
        require(f"[Compiler.{stage}] size: 1\n    def {name}.caller w : {ty} :=\n"
                f"      let _x.1 := {op} w;\n      return _x.1" in trace, stage)
    for evidence in ["@List.instAppend _;", "@instHAppendOfAppend _ _x.1;",
                     "@List.appendTR _ w _x.1;", "@List.reverse _ w;",
                     "proxy w;\n      let _x.2 := proxy _x.1;",
                     "backwards w;\n      let _x.2 := backwards _x.1;"]:
        require(evidence in base, "missing helper or instance")
    return [".leaf .appendEmpty", ".leaf .flip", ".call 1", ".seq 2 2", ".leaf .notice", edge]


def target(name, caller, base):
    graph = helper_graph(base)
    op, = unary(caller, name + "_caller")
    graph.append({"clean": ".call 0", "backwards": ".call 1", "cancel": ".call 2",
                  "notice": ".leaf .notice"}[op])
    return graph


def obligation(name, left, right, expected):
    a, b = (f"[{', '.join(g)}]" for g in (left, right))
    return (f"private theorem {name} : assess {a} {len(left)-1}\n"
            f"    {b} {len(right)-1} = some {expected} := by decide\n")


def proof(pair, old):
    result = ["import Scoped\nopen Supplier\nnamespace Captured\n"]
    for name in CHOICES:
        left = source(name, pair[name+".trace"], pair["Foundation.trace"])
        right = target(name, pair[name+".c"], pair["Foundation.c"])
        expected = {"Right": "⟨.backwards,0⟩", "Noticed": "⟨.same,1⟩"}.get(name, "⟨.same,0⟩")
        result.append(obligation("effective_" + name.lower(), left, right, expected))
    for name, atom in OLD.items():
        selected = scoped(old[name])
        expected = {"flip": "⟨.backwards,0⟩", "drop": "⟨.erase,0⟩"}.get(atom, "⟨.same,0⟩")
        left = [".leaf ."+atom]
        if name == "nested":
            left.extend([".call 0", ".call 1", ".call 2"])
        if name == "local":
            left.extend([".call 0", ".call 1"])
        result.append(obligation("prior_" + name, left, [".leaf ."+selected], expected))
    try:
        scoped(old["external"])
    except ValueError as problem:
        require(str(problem) == "unknown supplier", "unexpected failure")
    else:
        raise ValueError("unaccounted external")
    return "\n".join(result + ["end Captured\n"])
