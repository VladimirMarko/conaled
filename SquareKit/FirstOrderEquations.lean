import SquareKit.FirstOrderInterpretation
import SquareKit.DependentTheoryMaps

/-! A small equational calculus for open first-order terms. Axioms are
indexed so that two declarations can share a conclusion. -/
namespace FirstOrderCompiler
open Term
open SquareKit.DependentTheoryMaps (Rules Derivation TheoryMap)

structure Equation (P : Ty → Ty → Type) where
  ctx : Ctx
  ty : Ty
  lhs : Term P ctx ty
  rhs : Term P ctx ty

variable {P Q : Ty → Ty → Type}

namespace Equation

def equate (x y : Term P Γ a) : Equation P := ⟨Γ,a,x,y⟩

def image (i : Interpretation P Q) (e : Equation P) : Equation Q :=
  equate (Interpretation.translate i e.lhs) (Interpretation.translate i e.rhs)

def Holds {B : Type} (m : {a b : Ty} → P a b → Val B a → Val B b) (e : Equation P) : Prop :=
  ∀ ρ, eval m e.lhs ρ = eval m e.rhs ρ

theorem image_iff {B : Type} (m : {a b : Ty} → Q a b → Val B a → Val B b)
    (i : Interpretation P Q) (e : Equation P) :
    Holds m (image i e) ↔ Holds (Interpretation.pull i m) e := by
  simp only [Holds, image, equate, Interpretation.eval_translate]

variable {I : Type} (A : I → Equation P)

inductive Step : List (Equation P) → Equation P → Type where
  | law (k : I) : Step [] (A k)
  | refl (x : Term P Γ a) : Step [] (equate x x)
  | symm (x y : Term P Γ a) : Step [equate x y] (equate y x)
  | trans (x y z : Term P Γ a) : Step [equate x y, equate y z] (equate x z)
  | inst (x y : Term P Γ a) (s : Sub P Γ Δ) :
      Step [equate x y] (equate (subst s x) (subst s y))
  | use (x y : Term P Γ a) (u : Term P (a :: Γ) b) :
      Step [equate x y] (equate (subst (single x) u) (subst (single y) u))
  | beta (x : Term P Γ a) (u : Term P (a :: Γ) b) :
      Step [] (equate (.letE x u) (subst (single x) u))
  | fst (x : Term P Γ a) (y : Term P Γ b) : Step [] (equate (.fst (.pair x y)) x)
  | snd (x : Term P Γ a) (y : Term P Γ b) : Step [] (equate (.snd (.pair x y)) y)

structure Label where
  inputs : List (Equation P)
  result : Equation P
  step : Step A inputs result

abbrev rules : Rules.{0,0} (Equation P) where
  Label := Label A
  count r := r.inputs.length
  premise r := r.inputs.get
  conclusion r := r.result

abbrev Tree (H : Equation P → Type) (e : Equation P) := Derivation (rules A) H e

abbrev Proof (e : Equation P) := Tree A (fun _ => Empty) e

variable {A} {H : Equation P → Type} {e : Equation P}

def zero (r : Step A [] e) : Tree A H e :=
  Derivation.rule (R := rules A) ⟨[],e,r⟩ (fun i => Fin.elim0 i)

def one (r : Step A [p] e) (d : Tree A H p) : Tree A H e :=
  Derivation.rule (R := rules A) ⟨[p],e,r⟩ (fun ⟨0,_⟩ => d)

def two (r : Step A [p,q] e) (d : Tree A H p) (f : Tree A H q) : Tree A H e :=
  Derivation.rule (R := rules A) ⟨[p,q],e,r⟩ (fun | ⟨0,_⟩ => d | ⟨1,_⟩ => f)

theorem sound {B : Type} (m : {a b : Ty} → P a b → Val B a → Val B b)
    (valid : ∀ k, Holds m (A k)) (d : Proof A e) : Holds m e := by
  induction d with
  | hyp h => exact nomatch h
  | rule r ds ih =>
    rcases r with ⟨ps,e,r⟩
    cases r with
    | law k => exact valid k
    | refl _ | fst _ _ | snd _ _ => exact fun _ => rfl
    | symm x y => exact fun ρ => (ih ⟨0, Nat.zero_lt_succ _⟩ ρ).symm
    | trans x y z => exact fun ρ => (ih ⟨0, Nat.zero_lt_succ _⟩ ρ).trans (ih ⟨1, Nat.lt_succ_self 1⟩ ρ)
    | inst x y s =>
      intro ρ
      change eval m (subst s x) ρ = eval m (subst s y) ρ
      exact (Sub.eval_substitution m s x ρ).trans
        ((ih ⟨0, Nat.zero_lt_succ _⟩ _).trans (Sub.eval_substitution m s y ρ).symm)
    | use x y u =>
      intro ρ
      change eval m (subst (single x) u) ρ = eval m (subst (single y) u) ρ
      exact (eval_single m u x ρ).trans
        ((congrArg (fun z => eval m u (ρ,z)) (ih ⟨0, Nat.zero_lt_succ _⟩ ρ)).trans
          (eval_single m u y ρ).symm)
    | beta x u => exact fun ρ => (eval_single m u x ρ).symm

open Interpretation
variable {J : Type} {D : J → Equation Q} (i : Interpretation P Q)

theorem on_single (x : Term P Γ a) :
    @Eq (Sub Q (a :: Γ) Γ) (onSub i (single x)) (single (translate i x)) := by
  funext c v
  cases v <;> rfl

/-- Only declared equations require explicit target proofs. -/
def lift (cert : ∀ k, Proof D (image i (A k))) : TheoryMap (rules A) (rules D) (image i) where
  certificate r := by
    rcases r with ⟨ps, e, r⟩
    cases r with
    | law k => exact (cert k).graft (fun _ v => nomatch v)
    | refl x => exact zero (.refl (translate i x))
    | symm x y =>
      exact one (.symm (translate i x) (translate i y)) (.hyp ⟨⟨0,Nat.zero_lt_succ _⟩,rfl⟩)
    | trans x y z =>
      exact two (.trans (translate i x) (translate i y) (translate i z))
        (.hyp ⟨⟨0,Nat.zero_lt_succ _⟩,rfl⟩) (.hyp ⟨⟨1,Nat.lt_succ_self 1⟩,rfl⟩)
    | inst x y s =>
      simp only [rules, image, equate, translate_subst]
      exact one (.inst (translate i x) (translate i y) (onSub i s))
        (.hyp ⟨⟨0,Nat.zero_lt_succ _⟩,rfl⟩)
    | use x y u =>
      simp only [rules, image, equate, translate_subst, on_single]
      exact one (.use (translate i x) (translate i y) (translate i u))
        (.hyp ⟨⟨0,Nat.zero_lt_succ _⟩,rfl⟩)
    | beta x u =>
      simp only [rules, image, equate, translate_subst, on_single, translate]
      exact zero (.beta (translate i x) (translate i u))
    | fst x y => exact zero (.fst (translate i x) (translate i y))
    | snd x y => exact zero (.snd (translate i x) (translate i y))

/-- A map of proof systems already supplies every required axiom image. -/
def recover (f : TheoryMap (rules A) (rules D) (image i)) (k : I) :
    Proof D (image i (A k)) :=
  f.transport (H := fun _ => Empty) (fun _ h => nomatch h) (zero (.law k))

def Step.used : {ps : List (Equation P)} → {j : Equation P} → Step A ps j → List I
  | _, _, .law k => [k]
  | _, _, _ => []

def used : {e : Equation P} → Proof A e → List I
  | _, .hyp h => nomatch h
  | _, .rule r ds => r.step.used ++ (List.ofFn fun k => used (ds k)).flatten

end Equation
end FirstOrderCompiler
