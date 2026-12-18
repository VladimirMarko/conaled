"""Run in a disposable directory. Only normalized Boolean literals cross the bridge."""
from itertools import product
import json
from pathlib import Path
import subprocess

bits = ("false", "true")
keys = list(product(bits, ("inj₁", "inj₂"), bits))


def check(module, failure=None, *flags, interaction=None):
    args = ["agda", "--no-libraries", "-i", "../agda-stdlib-2.3/src", "-i", ".", *flags]
    if interaction is None:
        args.append(module + ".agda")
    else:
        args.append("--interaction-json")
    result = subprocess.run(args, input=interaction, text=True, capture_output=True)
    log = result.stdout + result.stderr
    if (failure is None and result.returncode) or (
            failure and (not result.returncode or failure not in log)):
        raise RuntimeError(log[-1600:])
    if failure:
        print("rejected", module, failure)
    return result.stdout


def export(name):
    check(name, None, "--dependency-graph=" + name + ".dot")
    path = json.dumps(str(Path(name + ".agda").resolve()))
    commands = [f"Cmd_load {path} []"]
    for s, tag, x in keys:
        for projection in ("proj₁", "proj₂"):
            expr = f"{projection} (step {s} ({tag} {x}))"
            commands.append(f"Cmd_compute_toplevel DefaultCompute {json.dumps(expr, ensure_ascii=False)}")
    data = check(name, interaction="".join(f"IOTCM {path} None Direct ({c})\n" for c in commands))
    answers = []
    for line in data.replace("JSON> ", "").splitlines():
        if not line:
            continue
        info = json.loads(line).get("info", {})
        if info.get("kind") == "NormalForm":
            answers.append(info["expr"].removeprefix("Agda.Builtin.Bool.Bool."))
    if len(answers) != 16 or not set(answers) <= set(bits):
        raise ValueError((name, answers))
    print(name, Path(name + ".dot").read_text().count("[label="), "nodes", *answers)
    return dict(zip(keys, zip(answers[::2], answers[1::2], strict=True), strict=True))


def certify(name, table, stale=False):
    module = "Check" + name + ("Stale" if stale else "")
    code = ["""{-# OPTIONS --safe --without-K #-}
module """ + module + """ where
open import Agreement
open import Data.Bool.Base using (true; false)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong)
open import """ + name + """ using (step; run)
table : Step"""]
    for (s, tag, x), (out, nxt) in table.items():
        code.append(f"table {s} ({tag} {x}) = {out} , {nxt}")
    code.append("rows : ∀ s x → step s x ≡ table s x")
    for s, tag, x in keys:
        code.append(f"rows {s} ({tag} {x}) = refl")
    code.append("""source : ∀ s xs → run s xs ≡ trace step s xs
source s [] = refl
source s (x ∷ xs) = cong (proj₁ (step s x) ∷_) (source (proj₂ (step s x)) xs)

whole : ∀ s xs → run s xs ≡ trace table s xs
whole s xs = trans (source s xs) (preserve step table rows s xs)
""")
    Path(module + ".agda").write_text("\n".join(code))
    check(module, "true != false of type Data.Bool.Base.Bool" if stale else None)


def lean(client, table, expected):
    name = client + "Graph"
    code = [f"def {name} : Step"]
    for (s, tag, x), (out, nxt) in table.items():
        arm = {"inj₁": "inl", "inj₂": "inr"}[tag]
        code.append(f"  | {s}, .{arm} {x} => ({out}, {nxt})")
    code.append(f"""
theorem {client}_agreement : {client} = {name} := by
  funext s x
  cases x with
  | inl b | inr b => cases s <;> cases b <;> rfl

theorem {client}_circuit (s : Bool) (xs : List Input) :
    execute {name} s xs = (Progress.Feedback.run {client} s xs).1 ++
      [(Progress.Feedback.run {client} s xs).2] :=
  flattened {client} {name} {client}_agreement s xs
""")
    for s, word in zip(bits, expected, strict=True):
        trace = ", ".join(bits[int(i)] for i in word)
        code.append(f"#guard execute {name} {s} sample == [{trace}]")
    return "\n".join(code)


base = Path("AgdaClient.agda").read_text()
alias = base.replace("module AgdaClient", "module Alias").replace(
    "; [_,_]′)", ") renaming ([_,_]′ to fold)").replace("[ (λ x → x xor mask) , not ]′",
                                                      "fold (λ x → x xor mask) not")
other = base.replace("module AgdaClient", "module Evidence").replace(
    "(_≡_; refl)", "(_≡_; refl; sym)").replace("correct = refl", "correct = sym refl")
if "fold (λ x → x xor mask) not" not in alias or "correct = sym refl" not in other:
    raise ValueError("fixture edits failed")
original = export("AgdaClient")
certify("AgdaClient", original)
for name, text in (("Alias", alias), ("Evidence", other)):
    Path(name + ".agda").write_text(text)
    if export(name) != original:
        raise ValueError(name)
    certify(name, original)
edited = export("Changed")
certify("Changed", edited)
certify("Changed", original, stale=True)
Path("Tables.lean").write_text("""import Edited
namespace Surfaces
def sample : List Input := [.inl false, .inl true, .inr false, .inr true]
""" + lean("original", original, ["00110", "11010"]) + "\n" +
    lean("edited", edited, ["01110", "10001"]) + "\nend Surfaces\n")

law = """open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
forget : {A : Set} (x : A) (h : x ≡ x) → h ≡ refl
forget x refl = refl
"""
for name, mode, failure in (("StrictProbe", "--without-K", "Cannot eliminate reflexive equation"), ("LooseProbe", "--with-K", None)):
    Path(name + ".agda").write_text("{-# OPTIONS --safe " + mode + " #-}\nmodule " + name +
                                    " where\n" + law)
    check(name, failure)
