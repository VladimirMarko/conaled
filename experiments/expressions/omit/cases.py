"""Render the frozen reference proofs and their authored omission patterns."""
from pathlib import Path
import sys

import forms
from omit import show

root = Path(sys.argv[1])
out = Path(sys.argv[2])
out.mkdir()
lib = root / "reuse"


def read(path, stop=None):
    return [t for _, t in forms.forms(path.read_text().split(stop)[0] if stop else path.read_text())]


rules = read(Path(__file__).with_name("roles.forms"))


def use(t, mode, used, active):
    if not isinstance(t, list):
        return t
    for rule in active:
        _, alias, head, *roles = rule
        if not t or t[0] != head or len(t)-1 != len(roles):
            continue
        if any((arg == "guess") != (role == "guess") for arg, role in zip(t[1:], roles)):
            continue
        used.add(alias)
        args = [(role, use(arg, mode, used, active)) for arg, role in zip(t[1:], roles) if role != "guess"]
        return [mode, alias, *([r, a] if mode == "via" else a for r, a in args)]
    return [use(x, mode, used, active) for x in t]


def save(name, entries):
    (out / (name+".forms")).write_text("".join(show(entry)+"\n" for entry in entries))


def case(label, prefix, theorem, short):
    save(label, prefix + [theorem])
    save(label+"-guess", prefix + [theorem[:-1]+[short]])

    def candidate(bits):
        active = [r for i, r in enumerate(rules) if bits & (1 << i)]
        body = use(short, "pos", set(), active)
        return active + [theorem[:-1]+[body]]

    best = min(map(candidate, range(1 << len(rules))), key=lambda ts: sum(len(show(t))+1 for t in ts))
    save(label+"-select", prefix + best)
    for mode in ["via", "pos"]:
        used = set()
        body = use(short, mode, used, rules)
        save(label+"-"+mode, prefix + [r for r in rules if r[1] in used] + [theorem[:-1]+[body]])


imports, returns, cancel, (_, short) = read(lib/"distinct.forms")
case("cancel", [imports, returns], cancel, short)

laws = read(root/"semigroups/laws.forms")
pred, change, (_, direct), (_, first), (_, second) = read(lib/"changed.forms")
case("induction", laws+[pred], change, first)
prefix = laws + read(lib/"unique.forms") + [pred]
gen = change[:-1]+[direct]
case("change", prefix, gen, second)
loose = forms.forms(show(second).replace("(chain guess (v (w (forkOf X l m))) guess (g (v (w l)) (v (w m)))",
                                       "(chain guess guess guess guess"))
case("loose", prefix, gen, next(loose)[1])
*front, recover = read(root/"finite/finite.forms", "(prove finiteComplete")
case("recover", laws+read(root/"semigroups/clients.forms")+front, recover, dict(read(lib/"short.forms"))["recover"])


def replace(t, before, after):
    if t == before:
        return after
    return [replace(x, before, after) for x in t] if isinstance(t, list) else t


# Only these literal instances. In folded, p is outside the inner function.
wrappers = read(Path(__file__).with_name("wrappers.forms"))
for name, decl, instances in zip(("cancel", "induction", "change", "recover"), wrappers,
                                 (("x",), ("l", "m"), ("m",), ("p", "q"))):
    *base, proof = read(out / (name+".forms"))
    body = proof[-1]
    args = [n for n, _ in decl[2]]
    for argument in instances:
        pattern = replace(decl[-1], args[-1], argument)
        assert show(pattern) in show(body)
        body = replace(body, pattern, [decl[1], *args[:-1], argument])
    save(name+"-wrapper", base + [decl, proof[:-1]+[body]])
    for argument in instances:
        body = replace(body, [decl[1], *args[:-1], argument], replace(decl[-1], args[-1], argument))
    assert body == proof[-1]


# Share setup across these alternative trials as a sensitivity calculation.
clients = ("cancel", "induction", "change", "recover")
shortened = [read(out / (n+"-guess.forms"))[-1] for n in clients]


def bundle(mask):
    active = [r for i, r in enumerate(rules) if mask & (1 << i)]
    return active + [entry[:-1] + [use(entry[-1], "pos", set(), active)] for entry in shortened]


def bytes_used(es):
    return sum(len(show(e))+1 for e in es)


for mode in ("", "-guess", "-via", "-pos", "-wrapper"):
    data = [read(out / (n+mode+".forms")) for n in clients]
    shared = {show(t) for es, n in zip(data, clients)
              for t in es[len(read(out / (n+".forms")))-1:-1]}
    setup = sum(len(t)+1 for t in shared)
    print("combined", mode or "plain", setup, setup + bytes_used([es[-1] for es in data]))
best = min(map(bundle, range(1 << len(rules))), key=bytes_used)
print("shared selection", [t[1] for t in best[:-4]], bytes_used(best))
for label, proof in zip(clients, best[-4:]):
    # Only include the declarations in scope for this proof.
    local_rules = [r for r in best[:-4] if forms.mentions(r[1], proof[-1])]
    save(label+"-shared", read(out / (label+".forms"))[:-1]+local_rules+[proof])

# Additional controls after the independent author's trial.
*prefix, across = read(root/"omit/transfer/ordinary.forms")
point = wrappers[4]
body = across[-1]
pairs = []
for names in ("X A a b c ab cb t", "X A c d e cd ed t"):
    args = names.split()
    mapping = dict(zip((n for n, _ in point[2]), args, strict=True))

    def instantiate(t):
        return list(map(instantiate, t)) if isinstance(t, list) else mapping.get(t, t)

    expanded = instantiate(point[-1])
    call = [point[1], *args]
    assert show(expanded) in show(body)
    body = replace(body, expanded, call)
    pairs.append((call, expanded))
client = prefix + [point, across[:-1] + [body]]
print("pointCross setup/body/file", bytes_used([point]), len(show(body)), bytes_used(client))
save("point", client)
for call, expanded in pairs:
    body = replace(body, call, expanded)
assert body == across[-1]

*before, loose = read(out/"loose-guess.forms")
map_eq = next(rule for rule in rules if rule[1] == "mapEq")
mapped = ["congruence", "guess", "guess", "v", "guess", "guess", ["mapFork", "l", "m"]]
mixed = replace(loose, mapped, ["pos", "mapEq", "v", ["mapFork", "l", "m"]])
assert mixed != loose
save("mixed", before + [map_eq, mixed])
