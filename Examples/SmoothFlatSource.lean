import Examples.SmoothCrispGeneric
import SquareKit.Internal.Cubical.SmoothFlatSource

/-! A crisp substitution followed by an ordinary match on the outer box. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothFlatSource
open CategoryTheory SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf IndexedTree Points Flat.Source
universe u

inductive Vars : Zone → Ty → Type where
  | x : Vars .crisp .atom
  | u : Vars .crisp .flat
  | free : Vars .ordinary .flat
  | y : Vars .ordinary .twice

def inner : Sub Vars Vars
  | _, _, .u => .box (.var .x)
  | _, _, v => .var v

def outer : Sub Vars Vars
  | _, _, .y => .weaken (.boxFlat (.var .u))
  | _, _, v => .var v

abbrev arg : Expr Vars .crisp .flat := .var .u
abbrev input : Expr Vars .ordinary .twice := .var .y

example : arg.subst inner ≠ arg := by
  change Expr.box (.var Vars.x) ≠ Expr.var Vars.u
  intro h
  cases h

example : input.subst outer ≠ input := by
  change Expr.weaken (.boxFlat arg) ≠ Expr.var Vars.y
  intro h
  cases h

example (t : Expr Vars .crisp .twice) : t.shape ≠ .box (.var .ordinary) :=
  no_ordinary_box Vars.free t

variable {K L : Context.{u+1}} {A X : Ordinary.{u+1}} {p : A ⟶ δ K}
    {σ : L ⟶ K} {ρ : X ⟶ δ L} (s : SmallFibers.{u+1,u} p) (P : LocalOperations p)
    (γ : Env Vars p σ ρ)

theorem two_matches :
    ((input.subst outer).subst inner).duplicateCounit s P γ =
      Line.const (((input.subst outer).subst inner).eval P γ).val := by
  have h := Expr.duplicateCounit_box s P γ (arg.subst inner)
  have k := Expr.eta_box s P γ (.var Vars.x)
  exact h.trans (congrArg (fun H => Line.reindex H ρ) k)

example : arg.eta s P (fun v => (inner v).eval P γ) =
    Line.const ((arg.subst inner).boxFlat.eval P γ).val :=
  (arg.eta_subst s P γ inner).symm.trans (Expr.eta_box s P γ (.var Vars.x))

/-- The generic point supplies all four variables without a global element of A. -/
def environment (p : A ⟶ δ K) : Env Vars p (p.app here) (𝟙 (δ (A.obj here)))
  | _, _, .x => ⟨Flat.eval A, Flat.eval_over p⟩
  | _, _, .u => ⟨Flat.box p, leaf_over _⟩
  | _, _, .free => ⟨Flat.box p, (leaf_over _).trans (Category.id_comp _).symm⟩
  | _, _, .y => ⟨Flat.introMap (Flat.display p) (Flat.box p),
      (box_over (p.app here) (leaf_over _)).trans (Category.id_comp _).symm⟩

example := two_matches s P (environment p)

theorem change_twice {J H : Context.{u+1}} {Y Z : Ordinary.{u+1}}
    {π : Y ⟶ δ J} {ψ : Z ⟶ δ H} (k : J ⟶ L) (l : H ⟶ J) (f : Y ⟶ X) (g : Z ⟶ Y)
    (a : f ≫ ρ = π ≫ StageFilling.delta k) (b : g ≫ π = ψ ≫ StageFilling.delta l) :
    input.duplicateCounit s P (pre (pre γ k f a) l g b) =
      (input.duplicateCounit s P γ).reindex (g ≫ f) := by
  rw [Expr.duplicateCounit_pre, Expr.duplicateCounit_pre]
  rfl

open Crisp StageFilling

section
variable {B C U W : Context.{u}} {r : B ⟶ U} {f : C ⟶ W}
    {m : B ⟶ C} {n : U ⟶ W} {e : IsPullback m r f n}
    {D M N : Ordinary.{u}} {q : M ⟶ D} {d : N ⟶ δ (V r)}
    {Q : LocalOperations q} {R : LocalOperations d} {c : LocalCode R Q} {z : δ B ⟶ N}
    (a : Crisp.Application Q c z e)
    {F : Composition (delta (first f D))} (hF : F.Lawful)
    {g : δ ((SectionSpace.space (delta (base f)) (toUnit _) (toUnit D)).left.obj here) ⟶ unitContext}
    {G : Composition g} (hG : G.Lawful)

abbrev closedInduction := SmoothCrispGeneric.induction_apply
  (p := first f D) (θ := motive f D) (X := δ (V r)) (g := g) Q hF hG
  (delta ((action a.square.w).app here))

abbrev closedComputation := SmoothCrispGeneric.beta_apply
  (p := first f D) (θ := motive f D) (X := δ B) (g := g) Q hF hG
  (delta a.variableMap)

end
end Examples.SmoothFlatSource
