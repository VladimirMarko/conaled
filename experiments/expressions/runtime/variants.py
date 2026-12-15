"""Generate clean supplier builds, keeping rejected controls isolated."""

def override(text, name, target):
    before = f"def {name} "
    if text.count(before) != 1:
        raise ValueError(name)
    return text.replace(before, f"@[implemented_by {target}]\n{before}")


def variants(source):
    yield "plain", source
    for name in ("harmless", "empty", "backwards"):
        yield name, override(source, "supply", name)
    yield "nested", override(override(source, "supply", "via"), "proxy", "backwards")
    # An unused replacement and the same replacement activated locally.
    for local in (False, True):
        rule = "@[local csimp] " if local else ""
        text = source.replace("def call ", f"""@[implemented_by empty]
def latent (w : Bits) : Bits := w

section
{rule}theorem redirect : @supply = @latent := rfl
@[noinline] def call """).replace("end WordVM", "end\nend WordVM")
        yield "local" if local else "dormant", text
    yield "external", source.replace("def supply ", '''@[extern c inline "((uint8_t)0)"]
def keep (b : Bool) := b
def switch (w : Bits) : Bits := if keep true then w else []

@[implemented_by switch]
def supply ''')
