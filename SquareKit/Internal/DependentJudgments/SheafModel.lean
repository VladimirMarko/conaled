import SquareKit.Internal.DependentJudgments.SheafStructural
import SquareKit.Internal.PathTransport.InterpretationMaps
import SquareKit.SplitSheafCoherence
/-! The set-valued sheaf interpretation of contextual identity elimination.
The reflexive inclusion and its telescope pullbacks are isomorphisms. -/
noncomputable section
namespace SquareKit.SplitSheaf
open CategoryTheory Internal.PathTransport.Typed
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (Base : Sheaf J (Type w)) (Fiber : Ty Base)
local notation "M" => structuralModel Base Fiber
set_option backward.isDefEq.respectTransparency false

def rootIso {Γ : Sheaf J (Type w)} (A : Ty Γ) (x : ULift.{max u v (w+1)} (Tm A)) :
    Γ ≅ (show Sheaf J (Type w) from (M).pathContext A x) where
  hom := ((M).rootSub A x).down
  inv := p _ ≫ p _
  hom_inv_id := rfl
  inv_hom_id := by
    apply Sheaf.hom_ext
    ext U z
    rcases z with ⟨⟨γ, y⟩, ⟨⟨h⟩⟩⟩
    change x.down.val (Γ.obj.elementsMk U γ) = y at h
    cases h
    rfl

def liftIso {Γ Δ : Sheaf J (Type w)} (A : Ty Γ) (e : Δ ≅ Γ) :
    extension (tySub A e.hom) ≅ extension A :=
  by
    letI := (extension_pullback A e.hom).isIso_fst_of_isIso
    exact asIso (lift A e.hom)
open StructuralModel

theorem telescopeLift_isIso {Γ Δ : Sheaf J (Type w)} {n}
    (T : Telescope (M) Γ n) (e : Δ ≅ Γ) :
    IsIso (show (show Sheaf J (Type w) from (Telescope.pullback (M) T ⟨e.hom⟩).total) ⟶
      (show Sheaf J (Type w) from T.total) from (Telescope.liftSub (M) T ⟨e.hom⟩).down) :=
  match T with
  | .nil => e.isIso_hom
  | .cons A T => telescopeLift_isIso T (liftIso A e)

def rootTailIso {Γ : Sheaf J (Type w)} {n} (A : Ty Γ)
    (x : ULift.{max u v (w+1)} (Tm A)) (T : Telescope (M) ((M).pathContext A x) n) :
    (show Sheaf J (Type w) from (Telescope.pullback (M) T ((M).rootSub A x)).total) ≅
      (show Sheaf J (Type w) from T.total) := by
  exact @asIso _ _ _ _ ((M).rootTail A x T).down
    (telescopeLift_isIso Base Fiber T (rootIso Base Fiber A x))

theorem tmSub_map_heq {Γ Δ : Sheaf J (Type w)} {A : Ty Γ} (t : Tm A)
    {σ τ : Δ ⟶ Γ} (h : σ = τ) : HEq (tmSub t σ) (tmSub t τ) := by
  cases h
  rfl

def extendAlongIso {Γ Δ : Sheaf J (Type w)} (A : Ty Γ) (e : Δ ≅ Γ)
    (t : Tm (tySub A e.hom)) : Tm A :=
  transport (by rw [tySub_comp, e.inv_hom_id, tySub_id]) (tmSub t e.inv)

theorem extendAlongIso_beta {Γ Δ : Sheaf J (Type w)} (A : Ty Γ) (e : Δ ≅ Γ)
    (t : Tm (tySub A e.hom)) : tmSub (extendAlongIso A e t) e.hom = t := by
  unfold extendAlongIso
  rw [← transport_sub]
  apply eq_of_heq
  apply (eqRec_heq _ _).trans
  exact tmSub_map_heq t e.hom_inv_id
def contextualJ {Γ : Sheaf J (Type w)} {n} (A : Ty Γ)
    (x : (M).Section Γ A) (T : Telescope (M) ((M).pathContext A x) n)
    (D : (M).Family T.total)
    (d : (M).Section (Telescope.pullback (M) T ((M).rootSub A x)).total
      ((M).subTy D ((M).rootTail A x T))) : (M).Section T.total D :=
  ⟨extendAlongIso D (rootTailIso Base Fiber A x T) d.down⟩

theorem contextualJ_beta {Γ : Sheaf J (Type w)} {n} (A : Ty Γ)
    (x : (M).Section Γ A) (T : Telescope (M) ((M).pathContext A x) n)
    (D : (M).Family T.total)
    (d : (M).Section (Telescope.pullback (M) T ((M).rootSub A x)).total
      ((M).subTy D ((M).rootTail A x T))) :
    HEq ((M).subTm (contextualJ Base Fiber A x T D d) ((M).rootTail A x T)) d := by
  apply heq_of_eq
  exact ULift.ext (extendAlongIso_beta D (rootTailIso Base Fiber A x T) d.down)

theorem subTm_iso_injective {Γ Δ : Sheaf J (Type w)} (A : Ty Γ) (e : Δ ≅ Γ)
    {t s : Tm A} (h : tmSub t e.hom = tmSub s e.hom) : t = s := by
  have hh := congrArg (fun z => tmSub z e.inv) h
  exact eq_of_heq ((tmSub_map_heq t e.inv_hom_id).symm.trans
    ((heq_of_eq hh).trans (tmSub_map_heq s e.inv_hom_id)))

theorem structural_subTm_iso_injective {Γ Δ : Sheaf J (Type w)} {A : Ty Γ}
    (e : Δ ≅ Γ) {t s : (M).Section Γ A}
    (h : HEq ((M).subTm t ⟨e.hom⟩) ((M).subTm s ⟨e.hom⟩)) : t = s :=
  ULift.ext (subTm_iso_injective A e (congrArg ULift.down (eq_of_heq h)))

theorem contextualJ_sub {Γ Δ : Sheaf J (Type w)} {n} (A : Ty Γ)
    (x : (M).Section Γ A) (T : Telescope (M) ((M).pathContext A x) n)
    (D : (M).Family T.total)
    (d : (M).Section (Telescope.pullback (M) T ((M).rootSub A x)).total
      ((M).subTy D ((M).rootTail A x T))) (σ : (M).Substitution Δ Γ) :
    HEq ((M).subTm (contextualJ Base Fiber A x T D d) ((M).pathTailMap A x T σ))
      (contextualJ Base Fiber ((M).subTy A σ) ((M).subTm x σ) ((M).pathTail A x T σ)
        ((M).subTy D ((M).pathTailMap A x T σ)) ((M).reindexBranch A x T σ D d)) := by
  apply heq_of_eq
  apply structural_subTm_iso_injective Base Fiber
    (rootTailIso Base Fiber ((M).subTy A σ) ((M).subTm x σ) ((M).pathTail A x T σ))
  change HEq ((M).subTm _ ((M).rootTail ((M).subTy A σ) ((M).subTm x σ) ((M).pathTail A x T σ)))
    ((M).subTm _ ((M).rootTail ((M).subTy A σ) ((M).subTm x σ) ((M).pathTail A x T σ)))
  apply ((M).subTm_comp _ _ _).trans
  rw [(M).branchMap_square]
  apply ((M).subTm_comp _ _ _).symm.trans
  apply ((M).subTm_congr rfl (contextualJ_beta Base Fiber A x T D d) _).trans
  apply (cast_heq _ _).symm.trans
  exact (contextualJ_beta Base Fiber _ _ _ _ _).symm

def model : Model.{max u v (w+1)} where
  toStructuralModel := M
  j := contextualJ Base Fiber
  j_beta := contextualJ_beta Base Fiber
  j_sub := contextualJ_sub Base Fiber
end SquareKit.SplitSheaf
