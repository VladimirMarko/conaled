import SquareKit.Lawvere.Quotients
import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.CategoryTheory.EquivalenceRelation

/-! Subobject classification and effective internal equivalence relations of operation algebras. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.Lawvere.Operations.Algebra
open CategoryTheory CategoryTheory.Limits
universe u w
variable {O : Operations.{u}} {A B C R : O.Algebra.{u,w}}

namespace Pullback

/-- A concrete pullback staying in the carrier universe. -/
def algebra (f : A ⟶ C) (g : B ⟶ C) : O.Algebra.{u,w} where
  Carrier := {p : A.Carrier × B.Carrier // f.toFun p.1 = g.toFun p.2}
  act t x :=
    ⟨(A.act t (fun i => (x i).1.1), B.act t (fun i => (x i).1.2)), by
      rw [f.map_act, g.map_act]
      exact congrArg (C.act t) (funext (fun i => (x i).property))⟩
  var_act i x := Subtype.ext (Prod.ext (A.var_act i _) (B.var_act i _))
  subst_act t σ x := Subtype.ext (Prod.ext (A.subst_act t σ _) (B.subst_act t σ _))

def fst (f : A ⟶ C) (g : B ⟶ C) : algebra f g ⟶ A :=
  ⟨fun p => p.1.1, fun _ _ => rfl⟩

def snd (f : A ⟶ C) (g : B ⟶ C) : algebra f g ⟶ B :=
  ⟨fun p => p.1.2, fun _ _ => rfl⟩

theorem condition (f : A ⟶ C) (g : B ⟶ C) : fst f g ≫ f = snd f g ≫ g :=
  Hom.ext (funext (fun p => p.property))

def cone (f : A ⟶ C) (g : B ⟶ C) : PullbackCone f g :=
  PullbackCone.mk (fst f g) (snd f g) (condition f g)

def lift (f : A ⟶ C) (g : B ⟶ C) (s : PullbackCone f g) : s.pt ⟶ algebra f g where
  toFun x := ⟨(s.fst.toFun x, s.snd.toFun x), congrArg (fun k => k.toFun x) s.condition⟩
  map_act t x := Subtype.ext (Prod.ext (s.fst.map_act t x) (s.snd.map_act t x))

def isLimit (f : A ⟶ C) (g : B ⟶ C) : IsLimit (cone f g) :=
  PullbackCone.IsLimit.mk _ (lift f g) (fun _ => rfl) (fun _ => rfl) (by
    intro s m h₁ h₂
    apply Hom.ext
    funext x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun k => k.toFun x) h₁) (congrArg (fun k => k.toFun x) h₂))

theorem isPullback (f : A ⟶ C) (g : B ⟶ C) : IsPullback (fst f g) (snd f g) f g :=
  IsPullback.of_isLimit (isLimit f g)

instance (f : A ⟶ C) (g : B ⟶ C) : HasPullback f g :=
  ⟨⟨⟨cone f g, isLimit f g⟩⟩⟩

end Pullback

instance : HasPullbacks O.Algebra.{u,w} := hasPullbacks_of_hasLimit_cospan _

/-- Monicity is detected without a free algebra in the carrier universe. -/
theorem mono_iff_injective (f : A ⟶ B) : Mono f ↔ Function.Injective f.toFun := by
  constructor
  · intro h
    let := h
    have he : Pullback.fst f f = Pullback.snd f f :=
      (cancel_mono f).mp (Pullback.condition f f)
    intro x y hxy
    exact congrArg (fun k => k.toFun ⟨(x, y), hxy⟩) he
  · intro hf
    constructor
    intro Z g h e
    apply Hom.ext
    funext x
    exact hf (congrArg (fun k => k.toFun x) e)

instance (S : A.Subalgebra) : Mono (Subalgebra.subtype S) :=
  (mono_iff_injective _).2 Subtype.val_injective

namespace Subalgebra

/-- Classify a categorical subobject by its carrier image. -/
def ofSubobject : Subobject A → A.Subalgebra :=
  Subobject.lift (fun {B} (f : B ⟶ A) _ => f.range) (by
    intro B C f g _ _ e h
    apply SetLike.ext
    intro x
    simp only [Hom.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e.hom.toFun y, congrArg (fun k => k.toFun y) h⟩
    · rintro ⟨y, rfl⟩
      refine ⟨e.inv.toFun y, ?_⟩
      have he : e.inv ≫ f = g := by rw [← h, Iso.inv_hom_id_assoc]
      exact congrArg (fun k => k.toFun y) he)

@[simp] theorem ofSubobject_mk (f : B ⟶ A) [Mono f] :
    ofSubobject (Subobject.mk f) = f.range := rfl

@[simp] theorem mem_ofSubobject_mk (f : B ⟶ A) [Mono f] (x : A.Carrier) :
    x ∈ ofSubobject (Subobject.mk f) ↔ ∃ y, f.toFun y = x :=
  f.mem_range x

/-- Every mono is isomorphic over its target to inclusion of its image. -/
noncomputable def subobjectOrderIso (A : O.Algebra.{u,w}) :
    A.Subalgebra ≃o Subobject A where
  toFun S := Subobject.mk (subtype S)
  invFun := ofSubobject
  left_inv S := by
    apply SetLike.ext
    intro x
    rw [mem_ofSubobject_mk]
    exact ⟨fun ⟨y, h⟩ => h ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  right_inv P := by
    induction P using Subobject.ind with
    | _ f =>
      exact (Subobject.mk_eq_mk_of_comm f (subtype f.range)
        (f.rangeIso ((mono_iff_injective f).1 inferInstance)) rfl).symm
  map_rel_iff' := by
    intro S T
    constructor
    · intro h x hx
      let f := Subobject.ofMkLEMk (subtype S) (subtype T) h
      have he : f ≫ subtype T = subtype S := Subobject.ofMkLEMk_comp h
      have hx' := (f.toFun ⟨x, hx⟩).property
      have he' : (f.toFun ⟨x, hx⟩).1 = x := congrArg (fun k => k.toFun ⟨x, hx⟩) he
      exact he' ▸ hx'
    · intro h
      exact Subobject.mk_le_mk_of_comm
        (Action.Subalgebra.inclusion (A := A.action) h) rfl

end Subalgebra

namespace Congruence

/-- The normalized relation object is the subalgebra of related pairs. -/
abbrev relationAlgebra (c : Congruence A) := Subalgebra.algebra c.relationSubalgebra

def fst (c : Congruence A) : c.relationAlgebra ⟶ A :=
  Subalgebra.subtype c.relationSubalgebra ≫ productFst A A

def snd (c : Congruence A) : c.relationAlgebra ⟶ A :=
  Subalgebra.subtype c.relationSubalgebra ≫ productSnd A A

def relationPullbackIso (c : Congruence A) :
    c.relationAlgebra ≅ Pullback.algebra c.mkHom c.mkHom where
  hom :=
    ⟨fun p => ⟨p.1, (c.mk_eq_mk _ _).2 p.property⟩, fun _ _ => rfl⟩
  inv :=
    ⟨fun p => ⟨p.1, (c.mk_eq_mk _ _).1 p.property⟩, fun _ _ => rfl⟩

theorem isKernelPair (c : Congruence A) : IsKernelPair c.mkHom c.fst c.snd :=
  (Pullback.isPullback c.mkHom c.mkHom).of_iso'
    c.relationPullbackIso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rfl) (by rfl) (by simp) (by simp)

noncomputable def equivalenceRelation (c : Congruence A) : EquivalenceRelation c.fst c.snd :=
  c.isKernelPair.equivalenceRelation c.mkHom c.fst c.snd (Pullback.isLimit c.snd c.fst)

private theorem cocone_legs_eq (c : Congruence A) (s : PushoutCocone c.fst c.snd) :
    s.inl = s.inr :=
  Hom.ext (funext (fun x =>
    congrArg (fun k => k.toFun ⟨(x, x), c.refl x⟩) s.condition))

private theorem cocone_kernel (c : Congruence A) (s : PushoutCocone c.fst c.snd) :
    c ≤ kernel s.inl := by
  intro x y hxy
  have h := congrArg (fun k => k.toFun ⟨(x, y), hxy⟩) s.condition
  change s.inl.toFun x = s.inr.toFun y at h
  change s.inl.toFun x = s.inl.toFun y
  rwa [← cocone_legs_eq c s] at h

def quotientCocone (c : Congruence A) : PushoutCocone c.fst c.snd :=
  PushoutCocone.mk c.mkHom c.mkHom c.isKernelPair.w

def quotientIsColimit (c : Congruence A) : IsColimit c.quotientCocone :=
  PushoutCocone.IsColimit.mk _
    (fun s => c.lift s.inl (cocone_kernel c s))
    (fun _ => rfl)
    (fun s => cocone_legs_eq c s)
    (fun _ m h _ => c.lift_unique _ _ m h)

theorem isPushout (c : Congruence A) : IsPushout c.fst c.snd c.mkHom c.mkHom :=
  IsPushout.of_isColimit c.quotientIsColimit

noncomputable def effectiveRelation (c : Congruence A) :
    EffectiveEquivalenceRelation c.fst c.snd where
  __ := c.equivalenceRelation
  B := c.quotient
  π := c.mkHom
  isKernelPair := c.isKernelPair
  isPushout := c.isPushout

end Congruence

namespace InternalRelation
variable (p₁ p₂ : R ⟶ A)

/-- The relation represented by an arbitrary internal equivalence relation. -/
def congruence (e : EquivalenceRelation p₁ p₂) : Congruence A := by
  classical
  refine
    { r := fun x y => ∃ r, p₁.toFun r = x ∧ p₂.toFun r = y
      iseqv := ⟨?_, ?_, ?_⟩
      compatible := ?_ }
  · intro x
    exact ⟨e.r.toFun x, congrArg (fun k => k.toFun x) e.reflexivity₁,
      congrArg (fun k => k.toFun x) e.reflexivity₂⟩
  · rintro x y ⟨r, hr₁, hr₂⟩
    exact ⟨e.s.toFun r,
      (congrArg (fun k => k.toFun r) e.symmetry₁).trans hr₂,
      (congrArg (fun k => k.toFun r) e.symmetry₂).trans hr₁⟩
  · rintro x y z ⟨r, hr₁, hr₂⟩ ⟨s, hs₁, hs₂⟩
    let l : Pullback.algebra p₂ p₁ ⟶ e.c.pt := e.isLimit.lift (Pullback.cone p₂ p₁)
    have hl₁ : l ≫ e.c.fst = Pullback.fst p₂ p₁ :=
      e.isLimit.fac (Pullback.cone p₂ p₁) WalkingCospan.left
    have hl₂ : l ≫ e.c.snd = Pullback.snd p₂ p₁ :=
      e.isLimit.fac (Pullback.cone p₂ p₁) WalkingCospan.right
    let v : (Pullback.algebra p₂ p₁).Carrier := ⟨(r, s), hr₂.trans hs₁.symm⟩
    refine ⟨e.t.toFun (l.toFun v), ?_, ?_⟩
    · exact (congrArg (fun k => k.toFun (l.toFun v)) e.transitivity₁).trans
        ((congrArg p₁.toFun (congrArg (fun k => k.toFun v) hl₁)).trans hr₁)
    · exact (congrArg (fun k => k.toFun (l.toFun v)) e.transitivity₂).trans
        ((congrArg p₂.toFun (congrArg (fun k => k.toFun v) hl₂)).trans hs₂)
  · intro n t x y hxy
    let rs : Fin n → R.Carrier := fun i => (hxy i).choose
    refine ⟨R.act t rs, ?_, ?_⟩
    · exact (p₁.map_act t rs).trans
        (congrArg (A.act t) (funext (fun i => (hxy i).choose_spec.1)))
    · exact (p₂.map_act t rs).trans
        (congrArg (A.act t) (funext (fun i => (hxy i).choose_spec.2)))

theorem pair_mono (e : EquivalenceRelation p₁ p₂) : Mono (pair p₁ p₂) where
  right_cancellation f g h := e.right_cancellation f g
    (Hom.ext (funext (fun x => congrArg Prod.fst (congrArg (fun k => k.toFun x) h))))
    (Hom.ext (funext (fun x => congrArg Prod.snd (congrArg (fun k => k.toFun x) h))))

def normalize (e : EquivalenceRelation p₁ p₂) :
    R ⟶ (congruence p₁ p₂ e).relationAlgebra where
  toFun r := ⟨(p₁.toFun r, p₂.toFun r), r, rfl, rfl⟩
  map_act t x := Subtype.ext (Prod.ext (p₁.map_act t x) (p₂.map_act t x))

/-- Recovery of the entire relation object, over both projections. -/
noncomputable def recoveryIso (e : EquivalenceRelation p₁ p₂) :
    R ≅ (congruence p₁ p₂ e).relationAlgebra :=
  (normalize p₁ p₂ e).isoOfBijective
    ⟨fun _ _ h => ((mono_iff_injective _).1 (pair_mono p₁ p₂ e)) (congrArg Subtype.val h),
      fun p => by
        obtain ⟨r, h₁, h₂⟩ := p.property
        exact ⟨r, Subtype.ext (Prod.ext h₁ h₂)⟩⟩

@[simp] theorem recoveryIso_fst (e : EquivalenceRelation p₁ p₂) :
    (recoveryIso p₁ p₂ e).hom ≫ (congruence p₁ p₂ e).fst = p₁ := rfl

@[simp] theorem recoveryIso_snd (e : EquivalenceRelation p₁ p₂) :
    (recoveryIso p₁ p₂ e).hom ≫ (congruence p₁ p₂ e).snd = p₂ := rfl

@[simp] theorem recoveryIso_inv_fst (e : EquivalenceRelation p₁ p₂) :
    (recoveryIso p₁ p₂ e).inv ≫ p₁ = (congruence p₁ p₂ e).fst :=
  (recoveryIso p₁ p₂ e).inv_comp_eq.2 (recoveryIso_fst p₁ p₂ e).symm

@[simp] theorem recoveryIso_inv_snd (e : EquivalenceRelation p₁ p₂) :
    (recoveryIso p₁ p₂ e).inv ≫ p₂ = (congruence p₁ p₂ e).snd :=
  (recoveryIso p₁ p₂ e).inv_comp_eq.2 (recoveryIso_snd p₁ p₂ e).symm

/-- Every internal equivalence relation is effective, including arbitrary presentations of it. -/
noncomputable def effective (e : EquivalenceRelation p₁ p₂) :
    EffectiveEquivalenceRelation p₁ p₂ where
  __ := e
  B := (congruence p₁ p₂ e).quotient
  π := (congruence p₁ p₂ e).mkHom
  isKernelPair := (congruence p₁ p₂ e).isKernelPair.of_iso'
    (recoveryIso p₁ p₂ e) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)
  isPushout := (congruence p₁ p₂ e).isPushout.of_iso'
    (recoveryIso p₁ p₂ e) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

theorem congruence_recover (c : Congruence A) :
    congruence c.fst c.snd c.equivalenceRelation = c := by
  apply Congruence.ext
  intro x y
  exact ⟨fun ⟨r, h₁, h₂⟩ => h₁ ▸ h₂ ▸ r.property, fun h => ⟨⟨(x, y), h⟩, rfl, rfl⟩⟩

end InternalRelation
end SquareKit.Lawvere.Operations.Algebra
