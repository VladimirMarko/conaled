import SquareKit.Internal.Cubical.SmoothLeafSections
import SquareKit.Internal.Cubical.SmoothSectionLine

/-! Lift an entire path of branches with given section endpoints.
The constant path on the generic restriction gives relative recovery. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.IndexedTree
open CategoryTheory Limits SectionSpace Box PathStart
universe u
variable {A W M : Ordinary.{u}} {π : A ⟶ W} {q : M ⟶ trees π} {S : Over W}

theorem readTrace_onLeaves (x : cylinderOver S ⟶ sectionSpace π q) :
    (readTrace _ _ _ _ (onLeaves x)).val =
      cylinderMap (leafAt π S) ≫ (readTrace _ _ _ _ x).val := by
  have e : (cylinderIso S π).hom ≫ leafAt π (cylinderOver S) =
      cylinderMap (leafAt π S) ≫ (cylinderIso S (baseMap π)).hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, leafAt_fst, Category.assoc, cylinderIso_fst, cylinderIso_fst]
      exact (congrArg cylinderMap (leafAt_fst π S).symm).trans (cylinderMap_comp _ _)
    · rw [Category.assoc, leafAt_snd, cylinderIso_snd_assoc, Category.assoc, cylinderIso_snd]
      exact congrArg (parameter (Extent.top _) ≫ ·) (leafAt_snd π S).symm
  change (cylinderIso S π).hom ≫ (read _ _ _ _ (onLeaves x)).val = _
  rw [read_onLeaves, ← Category.assoc, e, Category.assoc]
  rfl

variable (R : Patching (Projection.ofMap q)) {F : Composition q} (hF : F.Lawful)

include R hF in
theorem lift_trace (x : Bool → (S ⟶ sectionSpace π q)) (L : cylinderOver S ⟶ branchSpace π q)
    (e : ∀ c, endpoint S c ≫ L = onLeaves (x c)) :
    ∃ K : cylinderOver S ⟶ sectionSpace π q, (∀ c, endpoint S c ≫ K = x c) ∧ onLeaves K = L := by
  let b := pullback.snd S.hom (baseMap π)
  let sq := IsPullback.of_hasPullback q b
  let f := (readTrace _ _ _ _ L).val
  have hf : f ≫ q = (parameter (Extent.top _) ≫ leafAt π S) ≫ b := by
    rw [Category.assoc, show leafAt π S ≫ b = _ from leafAt_snd π S]
    exact (readTrace _ _ _ _ L).property
  let g := sq.lift f _ hf
  let y := fun c => (read _ _ _ _ (x c)).val
  have hy (c) : y c ≫ q = 𝟙 _ ≫ b :=
    (read _ _ _ _ (x c)).property.trans ((Category.comp_id b).trans (Category.id_comp b).symm)
  let a := fun c => sq.lift (y c) _ (hy c)
  have ha (c) : a c ≫ pullback.snd q b = 𝟙 _ := sq.lift_snd _ _ _
  have he (c) : (Line.fromTrace g).atEnd c = leafAt π S ≫ a c := by
    change Vertical.insert _ c ≫ g = _
    apply sq.hom_ext
    · rw [Category.assoc, Category.assoc, show g ≫ _ = f from sq.lift_fst _ _ _,
        show a c ≫ _ = y c from sq.lift_fst _ _ _]
      exact (read_endpoint L c).symm.trans
        ((congrArg (fun t => (read _ _ _ _ t).val) (e c)).trans (read_onLeaves (x c)))
    · rw [Category.assoc, Category.assoc, ha, Category.comp_id,
        show g ≫ _ = _ from sq.lift_snd _ _ _]
      rfl
  have ho : (Line.fromTrace g).Above (pullback.snd q b) (Line.const (leafAt π S)) := by
    intro X I z r
    exact congrArg (fun d : cylinder (pullback S.hom π) ⟶ pullback S.hom (baseMap π) =>
      atLabel d (X := X) (I := I) ⟨z,rfl,r⟩) (sq.lift_snd f _ hf)
  obtain ⟨K,hK,d,u⟩ := parameter_line (IsPullback.of_hasPullback S.hom π).flip
    (IsPullback.of_hasPullback S.hom (baseMap π)).flip (leafAt_snd π S) (leafAt_fst π S)
    (R.pull sq) (Composition.pull_lawful hF sq) ha (Line.fromTrace g) ho he
  have ht : K.traceMap ≫ pullback.snd q b = parameter (Extent.top _) := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro z
    exact hK z.x z.r
  have hb : (K.traceMap ≫ pullback.fst q b) ≫ q = parameter (Extent.top _) ≫ b ≫ 𝟙 _ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ht, Category.comp_id]
  refine ⟨(readTrace _ _ _ _).symm ⟨_,hb⟩, ?_, ?_⟩
  · intro c
    apply (read _ _ _ _).injective
    apply Subtype.ext
    rw [read_endpoint, Equiv.apply_symm_apply]
    exact (congrArg (· ≫ pullback.fst q b) (d c)).trans (sq.lift_fst _ _ _)
  · apply (readTrace _ _ _ _).injective
    apply Subtype.ext
    rw [readTrace_onLeaves, Equiv.apply_symm_apply]
    exact (congrArg (fun t => Line.traceMap t ≫ pullback.fst q b) u).trans (sq.lift_fst _ _ _)

include R hF in
theorem relative_recovery :
    ∃ K : cylinderOver (sectionSpace π q) ⟶ sectionSpace π q,
      endpoint _ false ≫ K = restrictSections π q ≫ extendSections R hF ∧
      endpoint _ true ≫ K = 𝟙 _ ∧
      K ≫ restrictSections π q = SectionSpace.forget _ ≫ restrictSections π q := by
  let r := restrictSections π q
  let x : Bool → (sectionSpace π q ⟶ sectionSpace π q) :=
    fun b => if b then 𝟙 _ else r ≫ extendSections R hF
  have e (b : Bool) : endpoint _ b ≫ SectionSpace.forget _ ≫ r = onLeaves (x b) := by
    rw [← restrictSections_apply, ← Category.assoc,
      show endpoint _ b ≫ SectionSpace.forget _ = 𝟙 (sectionSpace π q) from rfl, Category.id_comp]
    cases b
    · change r = (r ≫ extendSections R hF) ≫ restrictSections π q
      rw [Category.assoc, extendSections_restrictSections, Category.comp_id]
    · exact (Category.id_comp r).symm
  obtain ⟨K,h,u⟩ := lift_trace R hF x _ e
  exact ⟨K,h false,h true,(restrictSections_apply K).trans u⟩

def recoveryTrace (R : Patching (Projection.ofMap q)) {F : Composition q} (hF : F.Lawful) :
    cylinderOver (sectionSpace π q) ⟶ sectionSpace π q :=
  (relative_recovery R hF).choose

theorem recoveryTrace_zero :
    endpoint _ false ≫ recoveryTrace R hF = restrictSections π q ≫ extendSections R hF :=
  (relative_recovery R hF).choose_spec.1

theorem recoveryTrace_one :
    endpoint _ true ≫ recoveryTrace R hF = 𝟙 _ :=
  (relative_recovery R hF).choose_spec.2.1

theorem recoveryTrace_relative :
    recoveryTrace R hF ≫ restrictSections π q =
      SectionSpace.forget _ ≫ restrictSections π q :=
  (relative_recovery R hF).choose_spec.2.2
end SquareKit.Cubical.SmoothModes.IndexedTree
