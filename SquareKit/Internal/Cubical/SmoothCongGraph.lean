import SquareKit.Internal.Cubical.SmoothFunctionSpecialization
import SquareKit.Internal.Cubical.SmoothCongNatural

/-! Fix the generic naturality induction before choosing the word.
Read its restriction on the classified fibers of a diagram. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Crisp.Syntax.PathCode
universe u v w l
variable {C D : Type v} [Category.{w} C] [Category.{w} D]
    {Γ : C → Variables.{u}} {Δ : D → Variables.{u}} {I : Slots.{u} C} {J : Slots.{u} D}
    {A B : C} {i : Zone} {F : C ⥤ D}
    {K L : Presheaf.Context.{l+1}} {X : Ordinary.{l+1}} {σ : L ⟶ K} {ρ : X ⟶ δ L}
    {T : Crisp.FlatCodes.{l+1}} {N : Crisp.Syntax.PathCode T}
    {E : N.InductionAt} {H : N.Decoder E} {Z : Leaf H}
    {M : C ⥤ Over (δ K)}
    (G : Diagram Z M) (γ : Valuation Γ M σ ρ) (w : Inputs I G ρ)
    {P : Ends Γ I} {Q : Ends Δ J} {r : Assignment Γ Δ F} (a : Sub P Q r)
    {M' : D ⥤ Over (δ K)} (B₀ : Diagram Z M')
    (η : Valuation Δ M' σ ρ) (v : Inputs J B₀ ρ) (f : A ⟶ B)
open FunctionGraph

namespace Diagram
abbrev Generic (A B : C) :=
  FunctionInput Z (G.square A) (G.square B)
    (IsPullback.of_hasPullback (M.obj A).hom (delta (crispBase (M.obj A).hom (M.obj B).hom)))
    (IsPullback.of_hasPullback (M.obj B).hom (delta (crispBase (M.obj A).hom (M.obj B).hom)))

theorem generic (A B : C) : Nonempty (G.Generic A B) :=
  function_input Z (G.square A) (G.square B) _ _

abbrev AtWord (V : G.Generic A B) :=
  V.Application (G.fiber A) (G.fiber B) (M.map f).left

theorem at_word (V : G.Generic A B) : Nonempty (G.AtWord f V) :=
  V.apply_map (G.fiber A) (G.fiber B) (Over.w (M.map f))

end Diagram

namespace Arg
variable {V : G.Generic A B} (U : G.AtWord f V) (t : Arg Γ I A .ordinary)

def atGraph := U.line.reindex (t.eval G γ w)

theorem atGraph_ends :
    (t.atGraph G γ w f U).atEnd false = t.decode G γ w ≫ (G.action f).decoded ∧
    (t.atGraph G γ w f U).atEnd true = (t.map f).decode G γ w := by
  obtain ⟨x, y⟩ := U.endpoints (G.action f)
  exact ⟨congrArg (t.eval G γ w ≫ ·) x, congrArg (t.eval G γ w ≫ ·) y⟩

theorem atGraph_above (o : Valid G γ w P) :
    (t.atGraph G γ w f U).Above (Flat.target (G.fiber B).t (G.fiber B).ends)
      (Line.const (ρ ≫ delta (G.pair γ ((t.map f).endAt P)))) :=
  t.above_at G γ w f o U.result.above (t.atGraph_ends G γ w f U).2

theorem atGraph_restrict :
    (t.atGraph G γ w f U).post U.output =
      V.proof.run.line.reindex (t.eval G γ w ≫ U.input) :=
  congrArg (fun L => Line.reindex L (t.eval G γ w)) U.restrict

theorem atGraph_subst {V' : B₀.Generic (F.obj A) (F.obj B)} (R : B₀.AtWord (F.map f) V') :
    (t.subst a).atGraph B₀ η v (F.map f) R =
      t.atGraph (B₀.pre F) (Mapped.act r M' B₀.ops η) (a.act B₀ η v) f R := by
  rw [atGraph, eval_subst]
  rfl

theorem atGraph_pre {U' : Presheaf.Context.{l+1}} {Y : Ordinary.{l+1}} {π : Y ⟶ δ U'}
    (k : U' ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k) :
    t.atGraph G (precompose M γ k m e) (w.pre G π k m) f U =
      (t.atGraph G γ w f U).reindex m := by
  rw [atGraph, eval_pre]
  rfl

theorem atGraph_box (x : Arg Γ I A .crisp) :
    (x.box.atGraph G γ w f U).post U.output =
      V.proof.run.branch.line.reindex (ρ ≫ raw.map (x.eval G γ w) ≫
        delta ((pathMap U.source.right.w U.source.ends).app here)) := by
  rw [atGraph_restrict]
  have l : Flat.box (proj (G.fiber A).t (G.fiber A).ends) ≫ U.input =
      delta ((pathMap U.source.right.w U.source.ends).app here) ≫
        Flat.box (proj V.left.t V.left.ends) := mapTrees_leaf _
  have g : x.box.eval G γ w ≫ U.input =
      (ρ ≫ raw.map (x.eval G γ w) ≫ delta ((pathMap U.source.right.w U.source.ends).app here)) ≫
        Flat.box (proj V.left.t V.left.ends) := by
    exact congrArg ((ρ ≫ raw.map (x.eval G γ w)) ≫ ·) l
  refine (congrArg V.proof.run.line.reindex g).trans ?_
  exact congrArg (fun L => Line.reindex L
    (ρ ≫ raw.map (x.eval G γ w) ≫ delta ((pathMap U.source.right.w U.source.ends).app here)))
    V.proof.run.restrict

end Arg
end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong
