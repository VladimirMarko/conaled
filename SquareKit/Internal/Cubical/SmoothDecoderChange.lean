import SquareKit.Internal.Cubical.SmoothMixedDecoding
import SquareKit.Internal.Cubical.SmoothRaiseChange
import SquareKit.Internal.Cubical.SmoothProjectComposition

/-! Restriction of the classifying square and projected composition. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Decoding
open CategoryTheory Limits Opposite SmoothPresentationSite RepresentableClassification
open SplitPresheaf PresheafFamily.Projection
universe u
open IndexedTree
variable {S : System.{u} (Site × Cube)} (e : S.dataFunctor ⟶ PresheafFamily.system.dataFunctor)
    {Γ Δ : Base.{u}} (A : S.Data Γ)

theorem recovery_inv_heq (x : Γ.Elements) (v : (underlyingAt e A).obj x) :
    HEq ((recovery e A).inv.app x v) v :=
  ((evaluation e A).component_heq x ((recovery e A).inv.app x v)).symm.trans
    (heq_of_eq (ConcreteCategory.congr_hom ((recovery e A).inv_hom_id_app x) v))

theorem up_heq {α β : Type u} {a : α} {b : β} (h : HEq a b) :
    HEq (ULift.up.{u+1} a) (ULift.up.{u+1} b) := by
  cases h
  rfl

theorem classify_pre (σ : Δ ⟶ Γ)
    (m : extension (underlyingAt e (S.restrict A σ)) ⟶ extension (underlyingAt e A))
    (hm : ∀ I x, (m.app I x).1 = σ.app I x.1)
    (hv : ∀ I x, HEq (m.app I x).2 x.2) :
    raisedSub m ≫ classify e A = classify e (S.restrict A σ) := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  rintro ⟨x⟩
  apply Sigma.ext
  · exact (congrArg (fun w => (S.code A).app I ⟨w⟩) (hm I x)).trans
      (congrArg (fun c : raisedContext Δ ⟶ S.codes => c.app I ⟨x.1⟩) (S.code_reindex A σ).symm)
  · exact up_heq ((recovery_inv_heq e A (Γ.elementsMk I (m.app I x).1) (m.app I x).2).trans
      ((hv I x).trans (recovery_inv_heq e (S.restrict A σ) (Δ.elementsMk I x.1) x.2).symm))

abbrev decoderMap := universal underlying.{u}
abbrev baseCodes := presentation.functor.obj filledSystem.{u}.codes
abbrev nameMap (D : Filled Γ) := presentation.functor.map (filledSystem.code D)
variable {P Q : Ordinary.{u+1}} {L : Line P baseCodes} {φ : Extent P}
    (D : Filled Γ) (b : Box decoderMap L φ) (K : Line P (raise.{u,u+1}.obj (presentation.functor.obj Γ)))
    (h : L = K.post (nameMap D))

def run := Composition.project (raised_pullback underlying D) b K h (Composition.up D.lawful)

theorem run_pre (σ : Δ ⟶ Γ) (T : Line P (raise.{u,u+1}.obj (presentation.functor.obj Δ)))
    (k : K = T.post (raise.map (presentation.functor.map σ)))
    (j : L = T.post (nameMap (D.reindex σ))) :
    run (D.reindex σ) b T j = run D b K h := by
  let d := raise_square.{u,u+1} (square D.family σ)
  have t := Composition.project_paste (raised_pullback underlying D) b K h
    (Composition.up_lawful D.lawful) d T k
  refine Eq.trans ?_ t
  have a : raise.{u,u+1}.map (presentation.functor.map (lift D.family σ)) ≫
      presentation.functor.map (classify underlying D) =
      presentation.functor.map (classify underlying (D.reindex σ)) := by
    exact (presentation.functor.map_comp _ _).symm.trans
      (congrArg presentation.functor.map (classify_pre underlying D σ (lift D.family σ)
        (fun _ _ => rfl) (fun _ _ => HEq.rfl)))
  have c : raise.{u,u+1}.map (presentation.functor.map σ) ≫ nameMap D =
      nameMap (D.reindex σ) :=
    (presentation.functor.map_comp (raisedSub σ) (filledSystem.code D)).symm.trans
      (congrArg presentation.functor.map (filledSystem.code_reindex D σ).symm)
  unfold run
  have r := Composition.up_pull.{u,u+1} (square D.family σ) D.lawful
  exact Composition.project_congr _ _ _ _ _ _ a.symm c.symm r
end SquareKit.Cubical.SmoothModes.Mixed.Decoding
