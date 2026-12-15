import World
import Examples.WordLibrary
import SquareKit.FirstOrderSubstitution

namespace SingleDraw
open FirstOrderCompiler SquareKit.Author

abbrev Cell := Option Word
abbrev Packet := Ty.prod .base .base
abbrev Answer := Option (Word × Word)
abbrev Command := Word → Answer

def draw : Command
  | [] => none
  | b :: bs => some ([b], bs)

def constant (w : Word) : Command := fun t => some (w,t)

def after (keep : Bool) (x : Command) (y : Word → Command) : Command :=
  fun t => do
    let (a,r) ← x t
    let (b,s) ← y a r
    return (if keep then a ++ b else b,s)

def pack : Answer → Cell × Cell
  | none => (none,none)
  | some (x,t) => (some x,some t)

inductive Op : Ty → Ty → Type
  | next : Op .base Packet
  | finish (keep : Bool) : Op (.prod Packet Packet) Packet

def op : {a b : Ty} → Op a b → Val Cell a → Val Cell b
  | _, _, .next, t => pack (t.bind draw)
  | _, _, .finish keep, ((some x,some _),(some y,some t)) =>
      (some (if keep then x ++ y else y), some t)
  | _, _, .finish _, _ => (none,none)

abbrev Slot (g : Ctx) := Term Op g .base
abbrev Script (g : Ctx) := Slot g → Term Op g Packet
abbrev Store (g : Ctx) := Val Cell (context g)

def target : OpenFold.Target where
  Scope := Ctx
  Change := Term.Ren
  Slot := Slot
  Result := Script
  move := Term.rename
  read x t := .pair x t

variable {g : Ctx}

def Fits (ρ : Store g) (p : Command) (c : Script g) : Prop :=
  ∀ (t : Slot g) (w : Word), eval op t ρ = some w → eval op (c t) ρ = pack (p w)

def compare : OpenFold.Comparison target Command where
  Env := Store
  Agrees ρ r τ := ∀ {a} (v : Var _ a), lookup (r v) τ = lookup v ρ
  Value ρ x v := ∃ a : Word, x = constant a ∧ eval op v ρ = some a
  Related := Fits
  stable := by
    rintro g d ρ τ r x v h ⟨a,e,l⟩
    exact ⟨a,e,(Term.eval_rename op v r ρ τ h).trans l⟩
  lookup := by
    rintro g ρ _ v ⟨a,rfl,h⟩ t w e
    exact congrArg₂ Prod.mk h e

def build (keep : Bool) (x : Script g) (y : Slot (Packet :: g) → Script (Packet :: g)) :
    Script g := fun t =>
  .letE (x t) (.prim (.finish keep)
    (.pair (.var .here) (y (.fst (.var .here)) (.snd (.var .here)))))

theorem build_ok {ρ : Store g} {keep : Bool} {x : Script g} {p : Command}
    {y : Slot (Packet :: g) → Script (Packet :: g)} {q : Word → Command}
    (h : Fits ρ p x)
    (k : ∀ a r, Fits (g := Packet :: g) (ρ,(some a,some r)) (q a) (y (.fst (.var .here)))) :
    Fits ρ (after keep p q) (build keep x y) := by
  intro t w e
  simp only [build, eval, h t w e]
  cases hp : p w with
  | none => simp [after, hp, op, lookup, pack]
  | some z =>
    obtain ⟨a,r⟩ := z
    have eq := k a r (.snd (.var .here)) r rfl
    change op (.finish keep) ((some a,some r),eval op (y (.fst (.var .here)) (.snd (.var .here))) (ρ,(some a,some r))) = _
    rw [eq]
    cases hq : q a r <;> simp [after, hp, hq, pack, op]

end SingleDraw
