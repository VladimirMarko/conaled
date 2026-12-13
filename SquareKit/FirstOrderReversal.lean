import FirstOrder

/-! Which primitive laws can an observer of all compiled terms recover? -/
namespace SquareKit.FirstOrderReversal
open FirstOrderCompiler

variable {P : Ty → Ty → Type} {B : Type}

/-- Observe all result types, open contexts and input environments. -/
def Correct (K : Target P)
    (D : {a b : Ty} → K.Hom a b → Val B a → Val B b)
    (m : {a b : Ty} → P a b → Val B a → Val B b) : Prop :=
  ∀ {Γ a} (t : Term P Γ a) (ρ : Val B (context Γ)), D (compile K t) ρ = eval m t ρ

/-- Only this instance of composition compatibility occurs in the reversal.
The second projection itself is observable as the compilation of a variable. -/
def ProbeCommutes (K : Target P)
    (D : {a b : Ty} → K.Hom a b → Val B a → Val B b) : Prop :=
  ∀ {a b} (p : P a b) (x : Val B a),
    D (K.comp (K.primitive p) (K.snd (a := .unit) (b := a))) ((), x) =
      D (K.primitive p) (D (K.snd (a := .unit) (b := a)) ((), x))

variable {K : Target P}
  {D : {a b : Ty} → K.Hom a b → Val B a → Val B b}
  {m : {a b : Ty} → P a b → Val B a → Val B b}

/-- Given universal correctness, even the restricted composition assumption
is precisely as strong as the missing primitive equation. -/
theorem Correct.primitive_iff_probe (h : Correct K D m) :
    (∀ {a b} (p : P a b) (x : Val B a), D (K.primitive p) x = m p x) ↔
      ProbeCommutes K D := by
  have var (a : Ty) (x : Val B a) : D (K.snd (a := .unit) (b := a)) ((), x) = x :=
    h (.var (.here : Var [a] a)) ((), x)
  have app {a b} (p : P a b) (x : Val B a) :
      D (K.comp (K.primitive p) (K.snd (a := .unit) (b := a))) ((), x) = m p x :=
    h (.prim p (.var (.here : Var [a] a))) ((), x)
  constructor
  · intro prim a b p x
    exact ((app p x).trans (prim p x).symm).trans (congrArg (D (K.primitive p)) (var a x).symm)
  · intro compat a b p x
    exact (congrArg (D (K.primitive p)) (var a x).symm).trans
      ((compat p x).symm.trans (app p x))

/-- Keep the target and denotation fixed. The reference meaning may always
be taken to be the denotations of the target's own primitives, making the
reference primitive field reflexive. The tested meaning m is independent. -/
theorem correct_iff_primitive {reference : {a b : Ty} → P a b → Val B a → Val B b}
    (S : Sound B K reference)
    (m : {a b : Ty} → P a b → Val B a → Val B b) :
    Correct K S.denote m ↔
      ∀ {a b} (p : P a b) (x : Val B a), S.denote (K.primitive p) x = m p x := by
  constructor
  · intro h
    apply h.primitive_iff_probe.mpr
    intro a b p x
    exact S.comp _ _ _
  · intro prim
    let updated : Sound B K m :=
      ⟨S.denote, S.ident, S.comp, S.terminal, S.fst, S.snd, S.pair, prim⟩
    exact fun {_ _} t ρ => compile_sound K updated t ρ

end SquareKit.FirstOrderReversal
