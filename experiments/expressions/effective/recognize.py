"""Narrow recognition of the pinned Lean C backend's word helpers."""
import re


def require(cond, message):
    if not cond:
        raise ValueError(message)


def body(text, name):
    prefix = "LEAN_EXPORT lean_object* l_" + name + "("
    lines = [line for line in text.splitlines() if line.startswith(prefix) and line.endswith("{")]
    require(len(lines) == 1, f"expected one body {name}")
    decl, = lines
    args = decl[len(prefix):-2].split(", ")
    params = [arg.removeprefix("lean_object* ") for arg in args]
    require(all(re.fullmatch(r"v_\w+", p) for p in params), "unsupported parameters")
    block = text.split(decl + "\n_start:\n{\n", 1)
    require(len(block) == 2, "unknown block")
    contents, end, _ = block[1].partition("\n}\n}\n")
    require(end and contents.endswith(";"), "incomplete function")
    return params, [s.strip() for s in contents[:-1].split(";")]


def unary(text, name):
    """Decode only a linear chain. Never skip an unknown statement."""
    params, lines = body(text, name)
    require(len(params) == 1, "arity")
    current, = params
    declared = set()
    consumed = {current}
    chain = []
    empty = None
    for line in lines[:-1]:
        if line.startswith("lean_object* "):
            tmp = line.removeprefix("lean_object* ")
            require(re.fullmatch(r"v_\w+", tmp) and tmp not in declared | consumed, "duplicate")
            declared.add(tmp)
            continue
        if line == f"lean_inc({current})" and name == "supply":
            continue
        lhs, _, rhs = line.partition(" = ")
        require(lhs in declared - consumed, "expected fresh temporary")
        consumed.add(lhs)
        if rhs == "lean_box(0)" and empty is None:
            empty = lhs
            continue
        if rhs == f'l_List_appendTR___redArg({current}, {empty})' and empty is not None:
            chain.append("appendEmpty")
            empty = None
        elif rhs == f'l_List_reverse___redArg({current})':
            chain.append("flip")
        elif rhs == f'(puts("EXTRA"), {current})':
            chain.append("notice")
        else:
            match = re.fullmatch(r"l_(clean|backwards|cancel)\((v_\w+)\)", rhs)
            require(match and match[2] == current, "unsupported use or argument")
            chain.append(match[1])
        current = lhs
    require(lines[-1] == f"return {current}" and empty is None and
            declared <= consumed, "unaccounted result")
    return chain or ["keep"]


def helper_graph(text):
    rows = []
    for key in ("clean", "backwards", "cancel", "supply"):
        chain = unary(text, key)
        if chain == ["backwards", "backwards"]:
            rows.append(".seq 1 1")
        else:
            require(len(chain) == 1 and chain[0] in ("flip", "appendEmpty", "keep"),
                    "unsupported helper")
            rows.append(".leaf ." + chain[0])
    return rows


def unpack(lines):
    variables = []
    while lines and lines[0].startswith("lean_object* "):
        variables.append(lines.pop(0).removeprefix("lean_object* "))
    require(all(re.fullmatch(r"v_\w+", v) for v in variables) and
            len(set(variables)) == len(variables), "invalid temporaries")
    return variables


def scoped(text):
    """Consume each instruction reaching the request, including the reduced wrapper."""
    (x, y, w), code = body(text, "WordVM_call")
    temps = unpack(code)
    reduced = len(temps) == 1
    if reduced:
        only, = temps
        require(code == [f"{only} = l_WordVM_call___redArg({x}, {y})", f"return {only}"],
                "unexpected wrapper")
        (x, y), code = body(text, "WordVM_call___redArg")
        temps = unpack(code)
    require(len(temps) in (2, 3), "unexpected request")
    prog, result = temps[0], temps[-1]
    require(code.pop(0) == f"{prog} = l_WordVM_program", "program")
    if len(temps) == 2:
        require(not reduced, "missing saved argument")
        action, saved = "keep", w
    else:
        saved = temps[1]
        line = code.pop(0)
        if reduced:
            require(line == f"{saved} = lean_box(0)", "bad constant")
            action = "drop"
        elif line == f"{saved} = l_List_reverse___redArg({w})":
            action = "flip"
        else:
            require(line == f"{saved} = l_WordVM_harmless({w})", "unknown supplier")
            action, = unary(text, "WordVM_harmless")
    require(code == [f"{result} = l_WordVM_request({prog}, {x}, {y}, {saved})",
                     f"return {result}"], "bad request dataflow")
    return action
