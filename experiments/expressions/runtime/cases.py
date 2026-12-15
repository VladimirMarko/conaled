"""Independent fixtures and checks for the scoped example."""

WORDS = [
    ("0", "1", "11", "01001"),
    ("0", "1", "10", "01001"),
    ("1", "0", "10", "10110"),
    ("01", "1", "001", "01101011"),
    ("10", "-", "-", "101010"),
    ("-", "1", "0", "11"),
    ("-", "-", "01", "-"),
]
INVALID = [[], ["0", "1"], ["0", "1", "2"], ["", "1", "-"], ["0", "0", "-", "0"]]


def replies(label):
    for x, y, w, word in WORDS:
        saved = w
        if label in {"local", "empty", "external"}:
            saved = "-"
        if label in {"nested", "backwards"}:
            saved = w[::-1]
        yield [x, y, w], 0, f"{word} {saved}\n".encode(), b""
    for args in INVALID:
        yield args, 1, b"", b"expected three bit words, - for empty\n"


def policies(template, offered, facts):
    """Both policies require the fixed build and logical proof checks separately."""
    replacement = template.replace("def supply ", "@[implemented_by harmless]\ndef supply ")
    plain = offered == template
    mapped = offered == replacement
    required = {"supply", "empty", "backwards", "via", "proxy", "harmless", "call"}
    rows = {name.removeprefix("WordVM."): fields for name, *fields in facts}
    for name in required:
        target = "WordVM.harmless" if name == "supply" and mapped else "[anonymous]"
        if rows.get(name) != [target, "[anonymous]", "-"]:
            return False, False
    return plain, plain or mapped


def emitted(label, c):
    """Version-specific evidence of the call that supplies the VM."""
    start = c.index("LEAN_EXPORT lean_object* l_WordVM_call")
    # Skip declarations, including any boxed wrappers.
    body = next(part for part in c[start:].split("LEAN_EXPORT ")
                if part.startswith("lean_object* l_WordVM_call")
                and part.splitlines()[0].endswith("{"))
    required = {
        "plain": ", v_w_",
        "dormant": ", v_w_",
        "harmless": "l_WordVM_harmless(",
        "nested": "l_List_reverse___redArg(",
        "backwards": "l_List_reverse___redArg(",
        "empty": "lean_box(0)",
        "local": "lean_box(0)",
        "external": "l_WordVM_switch(",
    }
    if "l_WordVM_request(" not in body or required[label] not in body:
        raise ValueError(f"unexpected compiler output for {label}")
    if label == "external" and "((uint8_t)0)" not in c:
        raise ValueError("missing inline pattern")
    return body
