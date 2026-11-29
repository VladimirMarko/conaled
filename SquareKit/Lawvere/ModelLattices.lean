import SquareKit.Lawvere.Subobjects
import SquareKit.Lawvere.Restriction

/-! Subsets, congruences and quotient models on the original distinguished generator. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace SquareKit.Lawvere
open CategoryTheory CategoryTheory.Limits Operations
universe u v w

namespace RelationTransport
variable {C D : Type*} [Category* C] [Category* D]
    {R A : C} {p₁ p₂ : R ⟶ A}

/-- An equivalence preserves joint monicity, also on objects outside its literal image. -/
theorem jointlyMono (F : C ⥤ D) [F.IsEquivalence] (e : EquivalenceRelation p₁ p₂) :
    JointlyMono₂ (F.map p₁) (F.map p₂) where
  right_cancellation {Y} f g h₁ h₂ := by
    let i := F.objObjPreimageIso Y
    apply (cancel_epi i.hom).1
    let f' := F.preimage (i.hom ≫ f)
    let g' := F.preimage (i.hom ≫ g)
    have h : f' = g' := e.right_cancellation f' g'
      (F.map_injective (by simp [f', g', Functor.map_comp, Category.assoc, h₁]))
      (F.map_injective (by simp [f', g', Functor.map_comp, Category.assoc, h₂]))
    simpa only [f', g', Functor.map_preimage] using congrArg F.map h

def map (F : C ⥤ D) [F.IsEquivalence] (e : EquivalenceRelation p₁ p₂) :
    EquivalenceRelation (F.map p₁) (F.map p₂) := by
  letI := jointlyMono F e
  exact
    { e.toReflexiveRelation.map F, e.toSymmetricRelation.map F,
      e.toTransitiveRelation.map F with }

end RelationTransport

namespace Model
variable {T : Theory.{u,v}} {M N P : Model T (Type w)}

def action (M : Model T (Type w)) : Action T.operations (M.toFunctor.obj T.generator) :=
  M.algebra.action

abbrev Subalgebra (M : Model T (Type w)) := M.action.Subalgebra
abbrev Congruence (M : Model T (Type w)) := M.action.Congruence

instance (T : Theory.{u,v}) : (originalRecovery.{u,v,w} T).IsEquivalence := by
  let : (restrict T.skeletonHom ⋙ Operations.Recovery.functor).IsEquivalence :=
    T.algebraModelEquivalence.isEquivalence_inverse
  exact Functor.isEquivalence_of_iso (originalRecoveryIso T)

instance : HasPullbacks (Model T (Type w)) :=
  Adjunction.hasLimitsOfShape_of_equivalence (originalRecovery T)

/-- Realization is inverse to the existing original-generator recovery. -/
def realization (T : Theory.{u,v}) : T.operations.Algebra.{v,w} ⥤ Model T (Type w) :=
  (originalRecovery T).asEquivalence.inverse

instance (T : Theory.{u,v}) : (realization.{u,v,w} T).IsEquivalence :=
  (originalRecovery T).asEquivalence.isEquivalence_inverse

def realizationIso (A : T.operations.Algebra.{v,w}) :
    ((realization T).obj A).algebra ≅ A :=
  (originalRecovery T).asEquivalence.counitIso.app A

def realizationCarrier (A : T.operations.Algebra.{v,w}) :
    ((realization T).obj A).toFunctor.obj T.generator ≃ A.Carrier :=
  Algebra.carrierEquiv (realizationIso A)

@[simp] theorem realizationCarrier_apply (A : T.operations.Algebra.{v,w})
    (x : ((realization T).obj A).toFunctor.obj T.generator) :
    realizationCarrier A x = (realizationIso A).hom.toFun x := rfl

/-- Model morphisms are determined by their original generator component. -/
theorem hom_ext_generator {f g : M ⟶ N}
    (h : ∀ x, f.app T.generator x = g.app T.generator x) : f = g := by
  apply (originalRecovery T).map_injective
  apply Algebra.Hom.ext
  funext x
  simp only [originalRecovery_map_apply, h]

theorem mono_iff_injective_generator (f : M ⟶ N) :
    Mono f ↔ Function.Injective (f.app T.generator) := by
  rw [← (originalRecovery T).mono_map_iff_mono f, Algebra.mono_iff_injective]
  change (∀ x y, ((originalRecovery T).map f).toFun x =
    ((originalRecovery T).map f).toFun y → x = y) ↔ _
  simp only [originalRecovery_map_apply]
  rfl

theorem recovered_surjective (f : M ⟶ N)
    (hf : Function.Surjective (f.app T.generator)) :
    Function.Surjective ((originalRecovery T).map f).toFun := by
  intro y
  obtain ⟨x, hx⟩ := hf y
  exact ⟨x, (originalRecovery_map_apply T f x).trans hx⟩

theorem surjective_hom_ext (f : M ⟶ N) (hf : Function.Surjective (f.app T.generator))
    {g h : N ⟶ P} (e : f ≫ g = f ≫ h) : g = h := by
  apply hom_ext_generator
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact congrArg (fun η => η.app T.generator x) e

namespace Subalgebra
def map (f : M ⟶ N) (S : M.Subalgebra) : N.Subalgebra :=
  Algebra.Subalgebra.map ((originalRecovery T).map f) S

def comap (f : M ⟶ N) (S : N.Subalgebra) : M.Subalgebra :=
  Algebra.Subalgebra.comap ((originalRecovery T).map f) S

@[simp] theorem mem_map (f : M ⟶ N) (S : M.Subalgebra) (y : N.toFunctor.obj T.generator) :
    y ∈ map f S ↔ ∃ x ∈ S, f.app T.generator x = y := by
  change (∃ x ∈ S, ((originalRecovery T).map f).toFun x = y) ↔ _
  simp only [originalRecovery_map_apply]

@[simp] theorem mem_comap (f : M ⟶ N) (S : N.Subalgebra) (x : M.toFunctor.obj T.generator) :
    x ∈ comap f S ↔ f.app T.generator x ∈ S := by
  change ((originalRecovery T).map f).toFun x ∈ S ↔ _
  rw [originalRecovery_map_apply]

def recoveredSubobjects (M : Model T (Type w)) : Subobject M ≃o Subobject M.algebra :=
  (Subobject.lowerEquivalence (MonoOver.congr M (originalRecovery T).asEquivalence)).toOrderIso

/-- All categorical subobjects are classified by closed subsets of the original generator. -/
def subobjectOrderIso (M : Model T (Type w)) : M.Subalgebra ≃o Subobject M :=
  (Algebra.Subalgebra.subobjectOrderIso M.algebra).trans (recoveredSubobjects M).symm

@[simp] theorem mem_subobjectOrderIso_symm_mk (f : N ⟶ M) [Mono f]
    (x : M.toFunctor.obj T.generator) :
    x ∈ (subobjectOrderIso M).symm (Subobject.mk f) ↔
      ∃ y, f.app T.generator y = x := by
  change x ∈ Algebra.Subalgebra.ofSubobject (Subobject.mk ((originalRecovery T).map f)) ↔ _
  rw [Algebra.Subalgebra.mem_ofSubobject_mk]
  simp only [originalRecovery_map_apply]
  rfl

end Subalgebra

namespace Congruence
def rel (c : M.Congruence) :
    M.toFunctor.obj T.generator → M.toFunctor.obj T.generator → Prop := c.r

def kernel (f : M ⟶ N) : M.Congruence :=
  Algebra.Congruence.kernel ((originalRecovery T).map f)

@[simp] theorem kernel_rel (f : M ⟶ N) (x y : M.toFunctor.obj T.generator) :
    rel (kernel f) x y ↔ f.app T.generator x = f.app T.generator y := by
  change ((originalRecovery T).map f).toFun x = ((originalRecovery T).map f).toFun y ↔ _
  simp only [originalRecovery_map_apply]

def quotient (c : M.Congruence) : Model T (Type w) :=
  (realization T).obj (Algebra.Congruence.quotient c)

def quotientIso (c : M.Congruence) :
    (quotient c).algebra ≅ Algebra.Congruence.quotient c := realizationIso _

/-- The generator of the quotient model is explicitly compared with the carrier quotient. -/
def quotientCarrier (c : M.Congruence) :
    (quotient c).toFunctor.obj T.generator ≃ Quotient c.toSetoid :=
  Algebra.carrierEquiv (quotientIso c)

def mkHom (c : M.Congruence) : M ⟶ quotient c :=
  (originalRecovery T).preimage (Algebra.Congruence.mkHom c ≫ (quotientIso c).inv)

@[simp] theorem recovered_mkHom (c : M.Congruence) :
    (originalRecovery T).map (mkHom c) =
      Algebra.Congruence.mkHom c ≫ (quotientIso c).inv :=
  Functor.map_preimage _ _

@[simp] theorem quotientCarrier_mk (c : M.Congruence) (x : M.toFunctor.obj T.generator) :
    quotientCarrier c ((mkHom c).app T.generator x) = Quotient.mk c.toSetoid x := by
  rw [← originalRecovery_map_apply]
  rw [recovered_mkHom]
  exact (Algebra.carrierEquiv (quotientIso c)).apply_symm_apply _

/-- Evaluation on the original generator agrees with the carrier quotient at every arity. -/
theorem quotient_evaluation (c : M.Congruence) {n} (t : T.operations.Op n)
    (x : Fin n → M.toFunctor.obj T.generator) :
    quotientCarrier c ((quotient c).action.act t
      (fun i => (mkHom c).app T.generator (x i))) =
      Quotient.mk c.toSetoid (M.action.act t x) := by
  have h := ((originalRecovery T).map (mkHom c)).map_act t x
  simp only [originalRecovery_map_apply] at h
  exact (congrArg (quotientCarrier c) h).symm.trans (quotientCarrier_mk c _)

theorem mk_surjective (c : M.Congruence) :
    Function.Surjective ((mkHom c).app T.generator) := by
  intro y
  obtain ⟨x, hx⟩ := Quotient.mk_surjective (quotientCarrier c y)
  refine ⟨x, (quotientCarrier c).injective ?_⟩
  rw [quotientCarrier_mk, hx]

@[simp] theorem mk_eq_mk (c : M.Congruence) (x y : M.toFunctor.obj T.generator) :
    (mkHom c).app T.generator x = (mkHom c).app T.generator y ↔ rel c x y := by
  rw [← (quotientCarrier c).injective.eq_iff, quotientCarrier_mk, quotientCarrier_mk]
  exact Quotient.eq

@[simp] theorem kernel_mk (c : M.Congruence) : kernel (mkHom c) = c :=
  Algebra.Congruence.ext (fun x y => (kernel_rel _ x y).trans (mk_eq_mk c x y))

def lift (c : M.Congruence) (f : M ⟶ N) (h : c ≤ kernel f) : quotient c ⟶ N :=
  (originalRecovery T).preimage
    ((quotientIso c).hom ≫ Algebra.Congruence.lift c ((originalRecovery T).map f) h)

@[simp] theorem mk_lift (c : M.Congruence) (f : M ⟶ N) (h : c ≤ kernel f) :
    mkHom c ≫ lift c f h = f := by
  apply (originalRecovery T).map_injective
  simp only [Functor.map_comp, recovered_mkHom, lift, Functor.map_preimage,
    Category.assoc, Iso.inv_hom_id_assoc, Algebra.Congruence.mk_lift]

@[simp] theorem lift_mk (c : M.Congruence) (f : M ⟶ N) (h : c ≤ kernel f)
    (x : M.toFunctor.obj T.generator) :
    (lift c f h).app T.generator ((mkHom c).app T.generator x) = f.app T.generator x :=
  congrArg (fun η => η.app T.generator x) (mk_lift c f h)

theorem lift_unique (c : M.Congruence) (f : M ⟶ N) (h : c ≤ kernel f)
    (g : quotient c ⟶ N) (hg : mkHom c ≫ g = f) : g = lift c f h := by
  apply hom_ext_generator
  intro y
  obtain ⟨x, rfl⟩ := mk_surjective c y
  exact (congrArg (fun η => η.app T.generator x) hg).trans (lift_mk c f h x).symm

def quotientKernelIso (f : M ⟶ N) (hf : Function.Surjective (f.app T.generator)) :
    quotient (kernel f) ≅ N :=
  (originalRecovery T).preimageIso
    (quotientIso (kernel f) ≪≫
      Algebra.Congruence.quotientKernelIso ((originalRecovery T).map f) (recovered_surjective f hf))

@[simp] theorem quotientKernelIso_comm (f : M ⟶ N)
    (hf : Function.Surjective (f.app T.generator)) :
    mkHom (kernel f) ≫ (quotientKernelIso f hf).hom = f := by
  apply (originalRecovery T).map_injective
  simp only [quotientKernelIso, Functor.preimageIso, Functor.map_comp,
    Functor.map_preimage, recovered_mkHom, Iso.trans_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rfl

def rangeModel (f : M ⟶ N) : Model T (Type w) :=
  (realization T).obj (Algebra.Subalgebra.algebra ((originalRecovery T).map f).range)

def rangeInclusion (f : M ⟶ N) : rangeModel f ⟶ N :=
  (originalRecovery T).preimage
    ((realizationIso _).hom ≫ Algebra.Subalgebra.subtype ((originalRecovery T).map f).range)

def quotientKernelRangeIso (f : M ⟶ N) : quotient (kernel f) ≅ rangeModel f :=
  (originalRecovery T).preimageIso
    (quotientIso (kernel f) ≪≫
      Algebra.Congruence.quotientKernelRangeIso ((originalRecovery T).map f) ≪≫
      (realizationIso _).symm)

theorem quotientKernelRangeIso_comm (f : M ⟶ N) :
    mkHom (kernel f) ≫ (quotientKernelRangeIso f).hom ≫ rangeInclusion f = f := by
  apply (originalRecovery T).map_injective
  simp only [Functor.map_comp, recovered_mkHom, quotientKernelRangeIso, rangeInclusion,
    Functor.preimageIso, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rfl

theorem quotientKernelRangeIso_mk (f : M ⟶ N) (x : M.toFunctor.obj T.generator) :
    (realizationCarrier (Algebra.Subalgebra.algebra ((originalRecovery T).map f).range)
      ((quotientKernelRangeIso f).hom.app T.generator
        ((mkHom (kernel f)).app T.generator x))).val = f.app T.generator x := by
  have h := congrArg (fun η => η.app T.generator x) (quotientKernelRangeIso_comm f)
  change (rangeInclusion f).app T.generator
    ((quotientKernelRangeIso f).hom.app T.generator
      ((mkHom (kernel f)).app T.generator x)) = _ at h
  rw [← originalRecovery_map_apply] at h
  simpa only [rangeInclusion, Functor.map_preimage, Algebra.Hom.comp_apply,
    realizationCarrier_apply,
    Algebra.Subalgebra.subtype, Action.Subalgebra.subtype] using h

theorem kernel_le_iff_factor (f : M ⟶ N) (hf : Function.Surjective (f.app T.generator))
    (g : M ⟶ P) : kernel f ≤ kernel g ↔ ∃ h : N ⟶ P, f ≫ h = g := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (Algebra.Congruence.kernel_le_iff_factor
      ((originalRecovery T).map f) (recovered_surjective f hf) ((originalRecovery T).map g)).1 h
    refine ⟨(originalRecovery T).preimage k, (originalRecovery T).map_injective ?_⟩
    simpa only [Functor.map_comp, Functor.map_preimage] using hk
  · rintro ⟨h, he⟩
    exact (Algebra.Congruence.kernel_le_iff_factor
      ((originalRecovery T).map f) (recovered_surjective f hf) ((originalRecovery T).map g)).2
      ⟨(originalRecovery T).map h, by rw [← Functor.map_comp, he]⟩

theorem kernel_eq_iff_iso (f : M ⟶ N) (g : M ⟶ P)
    (hf : Function.Surjective (f.app T.generator))
    (hg : Function.Surjective (g.app T.generator)) :
    kernel f = kernel g ↔ ∃ e : N ≅ P, f ≫ e.hom = g := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := (Algebra.Congruence.kernel_eq_iff_iso
      ((originalRecovery T).map f) ((originalRecovery T).map g)
      (recovered_surjective f hf) (recovered_surjective g hg)).1 h
    refine ⟨(originalRecovery T).preimageIso e, (originalRecovery T).map_injective ?_⟩
    simpa only [Functor.map_comp, Functor.preimageIso, Functor.map_preimage] using he
  · rintro ⟨e, he⟩
    exact (Algebra.Congruence.kernel_eq_iff_iso
      ((originalRecovery T).map f) ((originalRecovery T).map g)
      (recovered_surjective f hf) (recovered_surjective g hg)).2
      ⟨(originalRecovery T).mapIso e, by
        change (originalRecovery T).map f ≫ (originalRecovery T).map e.hom = _
        rw [← Functor.map_comp, he]⟩

theorem le_iff_factor (c d : M.Congruence) :
    c ≤ d ↔ ∃ f : quotient c ⟶ quotient d, mkHom c ≫ f = mkHom d := by
  constructor
  · intro h
    exact ⟨lift c (mkHom d) (by rwa [kernel_mk]), mk_lift _ _ _⟩
  · rintro ⟨f, hf⟩ x y hxy
    apply (mk_eq_mk d x y).1
    rw [← congrArg (fun η => η.app T.generator x) hf,
      ← congrArg (fun η => η.app T.generator y) hf]
    exact congrArg (f.app T.generator) ((mk_eq_mk c x y).2 hxy)

def Saturated (c : M.Congruence) (S : M.Subalgebra) : Prop :=
  ∀ ⦃x y : M.toFunctor.obj T.generator⦄, rel c x y → x ∈ S → y ∈ S

/-- Use the same saturation lattice on the original generator carrier. -/
instance (c : M.Congruence) :
    CompleteLattice {S : M.Subalgebra // Saturated c S} :=
  inferInstanceAs (CompleteLattice (Algebra.Congruence.SaturatedSubalgebra c))

def subalgebraCorrespondence (c : M.Congruence) :
    (quotient c).Subalgebra ≃o {S : M.Subalgebra // Saturated c S} :=
  (Algebra.Subalgebra.orderIso (quotientIso c)).trans
    (Algebra.Congruence.subalgebraCorrespondence c)

@[simp] theorem mem_subalgebraCorrespondence (c : M.Congruence)
    (S : (quotient c).Subalgebra) (x : M.toFunctor.obj T.generator) :
    x ∈ (subalgebraCorrespondence c S).val ↔ (mkHom c).app T.generator x ∈ S := by
  change (quotientIso c).inv.toFun (Algebra.Congruence.mkHom c |>.toFun x) ∈ S ↔ _
  rw [← originalRecovery_map_apply, recovered_mkHom]
  rfl

def congruenceCorrespondence (c : M.Congruence) :
    (quotient c).Congruence ≃o Set.Ici c :=
  (Algebra.Congruence.orderIso (quotientIso c)).trans
    (Algebra.Congruence.congruenceCorrespondence c)

@[simp] theorem congruenceCorrespondence_rel (c : M.Congruence)
    (d : (quotient c).Congruence) (x y : M.toFunctor.obj T.generator) :
    rel (congruenceCorrespondence c d).val x y ↔
      rel d ((mkHom c).app T.generator x) ((mkHom c).app T.generator y) := by
  change d.r ((quotientIso c).inv.toFun (Algebra.Congruence.mkHom c |>.toFun x))
    ((quotientIso c).inv.toFun (Algebra.Congruence.mkHom c |>.toFun y)) ↔ _
  rw [← originalRecovery_map_apply, ← originalRecovery_map_apply, recovered_mkHom]
  rfl

end Congruence

namespace Congruence
def relationModel (c : M.Congruence) : Model T (Type w) :=
  (realization T).obj (Algebra.Congruence.relationAlgebra c)

def relationIso (c : M.Congruence) :
    (relationModel c).algebra ≅ Algebra.Congruence.relationAlgebra c :=
  realizationIso _

def fst (c : M.Congruence) : relationModel c ⟶ M :=
  (originalRecovery T).preimage ((relationIso c).hom ≫ Algebra.Congruence.fst c)

def snd (c : M.Congruence) : relationModel c ⟶ M :=
  (originalRecovery T).preimage ((relationIso c).hom ≫ Algebra.Congruence.snd c)

def relationCarrier (c : M.Congruence) :
    (relationModel c).toFunctor.obj T.generator ≃
      {p : M.toFunctor.obj T.generator × M.toFunctor.obj T.generator // rel c p.1 p.2} :=
  Algebra.carrierEquiv (relationIso c)

@[simp] theorem relationCarrier_fst (c : M.Congruence)
    (r : (relationModel c).toFunctor.obj T.generator) :
    (relationCarrier c r).val.1 = (fst c).app T.generator r := by
  rw [← originalRecovery_map_apply]
  simp only [fst, Functor.map_preimage]
  rfl

@[simp] theorem relationCarrier_snd (c : M.Congruence)
    (r : (relationModel c).toFunctor.obj T.generator) :
    (relationCarrier c r).val.2 = (snd c).app T.generator r := by
  rw [← originalRecovery_map_apply]
  simp only [snd, Functor.map_preimage]
  rfl

theorem isKernelPair (c : M.Congruence) : IsKernelPair (mkHom c) (fst c) (snd c) := by
  apply IsPullback.of_map_of_faithful (originalRecovery T)
  exact (Algebra.Congruence.isKernelPair c).of_iso
    (relationIso c).symm (Iso.refl _) (Iso.refl _) (quotientIso c).symm
    (by simp [fst]) (by simp [snd]) (by simp) (by simp)

theorem isPushout (c : M.Congruence) : IsPushout (fst c) (snd c) (mkHom c) (mkHom c) := by
  apply IsPushout.of_map_of_faithful (originalRecovery T)
  exact (Algebra.Congruence.isPushout c).of_iso
    (relationIso c).symm (Iso.refl _) (Iso.refl _) (quotientIso c).symm
    (by simp [fst]) (by simp [snd]) (by simp) (by simp)

def effectiveRelation (c : M.Congruence) : EffectiveEquivalenceRelation (fst c) (snd c) where
  __ := (isKernelPair c).equivalenceRelation (mkHom c) (fst c) (snd c)
    (pullback.isLimit (snd c) (fst c))
  B := quotient c
  π := mkHom c
  isKernelPair := isKernelPair c
  isPushout := isPushout c

end Congruence

namespace InternalRelation
variable (p₁ p₂ : P ⟶ M)

def recovered (e : EquivalenceRelation p₁ p₂) :
    EquivalenceRelation ((originalRecovery T).map p₁) ((originalRecovery T).map p₂) :=
  RelationTransport.map (originalRecovery T) e

def congruence (e : EquivalenceRelation p₁ p₂) : M.Congruence :=
  Algebra.InternalRelation.congruence _ _ (recovered p₁ p₂ e)

@[simp] theorem congruence_rel (e : EquivalenceRelation p₁ p₂)
    (x y : M.toFunctor.obj T.generator) :
    Congruence.rel (congruence p₁ p₂ e) x y ↔
      ∃ r, p₁.app T.generator r = x ∧ p₂.app T.generator r = y := by
  change (∃ r, ((originalRecovery T).map p₁).toFun r = x ∧
    ((originalRecovery T).map p₂).toFun r = y) ↔ _
  simp only [originalRecovery_map_apply]
  rfl

def recoveryIso (e : EquivalenceRelation p₁ p₂) :
    P ≅ Congruence.relationModel (congruence p₁ p₂ e) :=
  (originalRecovery T).preimageIso
    (Algebra.InternalRelation.recoveryIso _ _ (recovered p₁ p₂ e) ≪≫
      (Congruence.relationIso (congruence p₁ p₂ e)).symm)

@[simp] theorem recoveryIso_fst (e : EquivalenceRelation p₁ p₂) :
    (recoveryIso p₁ p₂ e).hom ≫ Congruence.fst (congruence p₁ p₂ e) = p₁ := by
  apply (originalRecovery T).map_injective
  simp [recoveryIso, Functor.preimageIso, Congruence.fst,
    Category.assoc, congruence]

@[simp] theorem recoveryIso_snd (e : EquivalenceRelation p₁ p₂) :
    (recoveryIso p₁ p₂ e).hom ≫ Congruence.snd (congruence p₁ p₂ e) = p₂ := by
  apply (originalRecovery T).map_injective
  simp [recoveryIso, Functor.preimageIso, Congruence.snd,
    Category.assoc, congruence]

@[simp] theorem recoveryIso_inv_fst (e : EquivalenceRelation p₁ p₂) :
    (recoveryIso p₁ p₂ e).inv ≫ p₁ = Congruence.fst (congruence p₁ p₂ e) :=
  (recoveryIso p₁ p₂ e).inv_comp_eq.2 (recoveryIso_fst p₁ p₂ e).symm

@[simp] theorem recoveryIso_inv_snd (e : EquivalenceRelation p₁ p₂) :
    (recoveryIso p₁ p₂ e).inv ≫ p₂ = Congruence.snd (congruence p₁ p₂ e) :=
  (recoveryIso p₁ p₂ e).inv_comp_eq.2 (recoveryIso_snd p₁ p₂ e).symm

def effective (e : EquivalenceRelation p₁ p₂) : EffectiveEquivalenceRelation p₁ p₂ where
  __ := e
  B := Congruence.quotient (congruence p₁ p₂ e)
  π := Congruence.mkHom (congruence p₁ p₂ e)
  isKernelPair := (Congruence.isKernelPair (congruence p₁ p₂ e)).of_iso'
    (recoveryIso p₁ p₂ e) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)
  isPushout := (Congruence.isPushout (congruence p₁ p₂ e)).of_iso'
    (recoveryIso p₁ p₂ e) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

theorem congruence_recover (c : M.Congruence) :
    congruence (Congruence.fst c) (Congruence.snd c)
      (Congruence.effectiveRelation c).toEquivalenceRelation = c := by
  apply Algebra.Congruence.ext
  intro x y
  change Congruence.rel (congruence (Congruence.fst c) (Congruence.snd c)
    (Congruence.effectiveRelation c).toEquivalenceRelation) x y ↔ Congruence.rel c x y
  rw [congruence_rel]
  constructor
  · rintro ⟨r, hx, hy⟩
    have h := (Congruence.relationCarrier c r).property
    simpa only [Congruence.relationCarrier_fst, Congruence.relationCarrier_snd, hx, hy] using h
  · intro h
    let p : {p : M.toFunctor.obj T.generator × M.toFunctor.obj T.generator //
      Congruence.rel c p.1 p.2} := ⟨(x, y), h⟩
    refine ⟨(Congruence.relationCarrier c).symm p, ?_, ?_⟩
    · rw [← Congruence.relationCarrier_fst, Equiv.apply_symm_apply]
    · rw [← Congruence.relationCarrier_snd, Equiv.apply_symm_apply]

end InternalRelation
end Model
end SquareKit.Lawvere
