"""Counterfactual records and decoded statements, isolated from the installed trial."""

from certificate import source, target
from recognize import require, scoped


def rejects(label, thunk):
    try:
        thunk()
    except ValueError:
        print("rejected", label)
    else:
        raise AssertionError(label)


def controls(data, decode):
    def missing():
        rest = dict(data)
        del rest["Foundation.trace"]
        decode(rest)
    rejects("missing helper", missing)
    for key, other in [("direct/Choice.out", "sibling/Choice.out"),
                       ("Left.trace", "Right.trace"), ("Right.c", "Left.c"),
                       ("nested/Supplier.c", "plain/Supplier.c")]:
        rejects(key, lambda: decode({**data, key: data[other]}))

    # Exercise the readers directly as well as the complete digest check.
    text = {k: v.decode() for k, v in data.items()}
    rejects("wrong scope", lambda: source("Left", text["Right.trace"], text["Foundation.trace"]))
    wrong = text["Foundation.trace"].replace("@List.instAppend", "@anotherInstance")
    rejects("wrong append instance", lambda: source("Left", text["Left.trace"], wrong))
    wrong = text["Foundation.c"].replace("l_backwards(v___x_7_)", "l_backwards(v_w_6_)")
    rejects("ignored first return", lambda: target("Twice", text["Twice.c"], wrong))
    wrong = text["Left.c"].replace("return v___x_2_;", 'puts("EXTRA"); return v___x_2_;')
    rejects("extra effect", lambda: target("Left", wrong, text["Foundation.c"]))
    wrong = text["dormant/Supplier.c"].replace(", v_x_23_, v_y_24_", ", v_y_24_, v_x_23_")
    rejects("ordered operands", lambda: scoped(wrong))
    require(text["local/Inspect.out"] == text["dormant/Inspect.out"], "control changed")
