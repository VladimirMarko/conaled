import SquareKit.SmoothOrdinaryCover
import SquareKit.WeilTensor
import SquareKit.FormalOpenLift

/-! Base change and ordinary overlaps for a fixed Weil probe. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.WeilTensor
open CategoryTheory Limits SmoothPresentationSite EuclideanOpen FormalOpen
variable {B : Code} (b : SmoothAlgebra.Nilpotent.Augmentation (Carrier B))
  {U V T : Domain}

def change (f : U ⟶ V) : thickening U B b ⟶ thickening V B b :=
  BinaryFan.IsLimit.lift (product B V b) (base b U ≫ ordinary.map f) (fiber b U)

@[reassoc] theorem change_base (f : U ⟶ V) :
    change b f ≫ base b V = base b U ≫ ordinary.map f :=
  BinaryFan.IsLimit.lift_fst (product B V b) _ _

@[reassoc] theorem change_fiber (f : U ⟶ V) :
    change b f ≫ fiber b V = fiber b U :=
  BinaryFan.IsLimit.lift_snd (product B V b) _ _

theorem ext {X : Formal} {l r : X ⟶ thickening U B b}
    (h : l ≫ base b U = r ≫ base b U) (k : l ≫ fiber b U = r ≫ fiber b U) : l = r :=
  BinaryFan.IsLimit.hom_ext (product B U b) h k

theorem change_comp (f : U ⟶ V) (g : V ⟶ T) :
    change b (f ≫ g) = change b f ≫ change b g := by
  apply ext b
  · rw [Category.assoc,change_base,change_base,change_base_assoc,ordinary.map_comp]
  · rw [Category.assoc,change_fiber,change_fiber,change_fiber]

theorem change_id (U : Domain) : change b (𝟙 U) = 𝟙 _ := by
  apply ext b
  · rw [change_base,ordinary.map_id,Category.comp_id,Category.id_comp]
  · rw [change_fiber,Category.id_comp]

theorem site_pullback (f : U ⟶ V) :
    IsPullback (underlying.map (change b f)) (underlying.map (base b U))
      (underlying.map (base b V)) (underlying.map (ordinary.map f)) := by
  have h₁ := congrArg underlying.map (change_base b f)
  have h₂ := congrArg underlying.map (change_fiber b f)
  simp only [Functor.map_comp] at h₁ h₂
  apply IsPullback.mk' h₁
  · intro X l r e h
    apply BinaryFan.IsLimit.hom_ext (siteProduct b U) h
    change l ≫ underlying.map (fiber b U) = r ≫ underlying.map (fiber b U)
    rw [← h₂,← Category.assoc,e,Category.assoc]
  · intro X l r h
    let k := BinaryFan.IsLimit.lift (siteProduct b U) r (l ≫ underlying.map (fiber b V))
    have hk : k ≫ underlying.map (base b U) = r :=
      BinaryFan.IsLimit.lift_fst (siteProduct b U) _ _
    have hp : k ≫ underlying.map (fiber b U) = l ≫ underlying.map (fiber b V) :=
      BinaryFan.IsLimit.lift_snd (siteProduct b U) _ _
    refine ⟨k,BinaryFan.IsLimit.hom_ext (siteProduct b V) ?_ ?_,hk⟩
    · change (k ≫ underlying.map (change b f)) ≫ underlying.map (base b V) = l ≫ underlying.map (base b V)
      rw [Category.assoc,h₁,← Category.assoc,hk,h]
    · change (k ≫ underlying.map (change b f)) ≫ underlying.map (fiber b V) = l ≫ underlying.map (fiber b V)
      rw [Category.assoc,h₂,hp]

theorem change_pullback (f : U ⟶ V) :
    IsPullback (change b f) (base b U) (base b V) (ordinary.map f) := by
  apply IsPullback.of_map_of_faithful underlying
  exact site_pullback b f

theorem covering (U : Domain) {ι : Type} (g : ι → SmoothAlgebra.freeAlgebra U.dimension)
    (hc : Covers U g) :
    Sieve.ofArrows (fun i => underlying.obj (thickening (subdomain U (g i)) B b))
      (fun i => underlying.map (change b (subInclusion U (g i)))) ∈
        SmoothOpenSite.topology (underlying.obj (thickening U B b)) := by
  rw [Sieve.ofArrows_eq_pullback_of_isPullback
    (fun i => toSite.map (subInclusion U (g i))) (fun i => site_pullback b (subInclusion U (g i)))]
  exact SmoothOpenSite.topology.pullback_stable _ (EuclideanOpen.covering U g hc)

theorem overlaps (U : Domain) (g h : SmoothAlgebra.freeAlgebra U.dimension) :
    IsPullback (change b (overlapLeft U g h)) (change b (overlapRight U g h))
      (change b (subInclusion U g)) (change b (subInclusion U h)) := by
  apply IsPullback.of_right _ _ (change_pullback b (subInclusion U g)).flip
  · rw [change_base,change_base]
    exact (change_pullback b (overlapRight U g h)).flip.paste_horiz (overlap_pullback U g h)
  · rw [← change_comp,← change_comp,overlap_square]

open SmoothAlgebra TensorProduct
variable {W Z : Type} [CommRing W] [Algebra ℝ W] [CommRing Z] [Algebra ℝ Z]
  (U : Domain) (c : Nilpotent.Augmentation W) (p : FormalOpen.Coordinates W)
  (d : Nilpotent.Augmentation Z) (q : FormalOpen.Coordinates Z)

abbrev over := thickening U p.presentation (transfer c p.equiv)

def vary (φ : W →ₐ[ℝ] Z) : over U d q ⟶ over U c p :=
  BinaryFan.IsLimit.lift (product _ U (transfer c p.equiv))
    (base (transfer d q.equiv) U) (fiber (transfer d q.equiv) U ≫ p.pull c q d φ)

theorem vary_base (φ : W →ₐ[ℝ] Z) :
    vary U c p d q φ ≫ base (transfer c p.equiv) U = base (transfer d q.equiv) U :=
  BinaryFan.IsLimit.lift_fst (product _ U (transfer c p.equiv)) _ _

theorem vary_fiber (φ : W →ₐ[ℝ] Z) :
    vary U c p d q φ ≫ fiber (transfer c p.equiv) U =
      fiber (transfer d q.equiv) U ≫ p.pull c q d φ :=
  BinaryFan.IsLimit.lift_snd (product _ U (transfer c p.equiv)) _ _

variable [Module.Finite ℝ W] [Module.Finite ℝ Z]

def family : (over U c p ⟶ ordinary.obj (full 1)) ≃ Carrier (code U) ⊗[ℝ] W :=
  (lineEquiv _).trans (equivalence U c p).symm.toEquiv

theorem vary_tensor (φ : W →ₐ[ℝ] Z) (x : Carrier (code U) ⊗[ℝ] W) :
    smoothMap (underlying.map (vary U c p d q φ)).unop (equivalence U c p x) =
      equivalence U d q (TensorPullback.extend (Carrier (code U)) φ x) := by
  let k : Carrier (SumCode.sum (code U) p.presentation) →ₐ[ℝ]
      Carrier (SumCode.sum (code U) q.presentation) := (smoothMap (underlying.map (vary U c p d q φ)).unop).toAlgHom
  have eq : k.comp (equivalence U c p).toAlgHom =
      (equivalence U d q).toAlgHom.comp
        ((TensorPullback.extend (Carrier (code U)) φ).restrictScalars ℝ) := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro s
      change k (equivalence U c p (s ⊗ₜ[ℝ] 1)) = equivalence U d q (s ⊗ₜ[ℝ] φ 1)
      rw [map_one,parameter,parameter]
      exact congrArg (fun r : over U d q ⟶ ordinary.obj U => smoothMap (underlying.map r).unop s)
        (vary_base U c p d q φ)
    · apply AlgHom.ext
      intro y
      change k (equivalence U c p (1 ⊗ₜ[ℝ] y)) = equivalence U d q (1 ⊗ₜ[ℝ] φ y)
      rw [coefficient,coefficient]
      have j := congrArg (fun r : over U d q ⟶ p.chart c =>
        smoothMap (underlying.map r).unop (p.equiv.symm y)) (vary_fiber U c p d q φ)
      change k (SumCode.inr (code U) _ (p.equiv.symm y)) =
        SumCode.inr (code U) _ (q.equiv.symm (φ (p.equiv (p.equiv.symm y)))) at j
      rwa [AlgEquiv.apply_symm_apply] at j
  exact DFunLike.congr_fun eq x

theorem family_vary (φ : W →ₐ[ℝ] Z) (x : over U c p ⟶ ordinary.obj (full 1)) :
    family U d q (vary U c p d q φ ≫ x) =
      TensorPullback.extend (Carrier (code U)) φ (family U c p x) := by
  apply (equivalence U d q).injective
  rw [← vary_tensor]
  change equivalence U d q ((equivalence U d q).symm _) =
    smoothMap _ (equivalence U c p ((equivalence U c p).symm _))
  erw [AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
  exact line_comp _ _

/-- An arbitrary substitution may move the smooth coordinates in nilpotent
directions. Only its restriction to the zero section is forced. -/
theorem restricted {X Y : Formal} (k : X ⟶ Y) :
    adj.counit.app X ≫ k ≫ projection Y = ordinary.map (reduction.map k) := by
  have h : ordinary.map (reduction.map k) ≫ adj.counit.app Y =
      adj.counit.app X ≫ k := adj.counit.naturality k
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun r => r ≫ projection Y) h.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun r => ordinary.map (reduction.map k) ≫ r) (zero_base Y)).trans
          (Category.comp_id _))))

theorem reduced_of_over {X Y : Formal} (k : X ⟶ Y) (g : X.base ⟶ Y.base)
    (h : k ≫ projection Y = projection X ≫ ordinary.map g) : reduction.map k = g := by
  apply FormalOpen.fullyFaithful.map_injective
  exact (restricted k).symm.trans
    ((congrArg (fun r => adj.counit.app X ≫ r) h).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun r => r ≫ ordinary.map g) (zero_base X)).trans
          (Category.id_comp _))))

end SquareKit.WeilTensor
