import SquareKit.SmoothOpenDuality

/-! Dual evaluation on open sets via the Fréchet derivative at an interior point. -/
noncomputable section
namespace SquareKit.SmoothChartJets
open SmoothAlgebra OpenFunctions
open scoped ContDiff Topology
attribute [local instance] DualExtension.smoothStructure
variable {n m : ℕ} {U : Set (Fin n → ℝ)} {V : Set (Fin m → ℝ)}

def read (x : U) (v : Fin n → ℝ) (a : carrierAlgebra U) : DualNumber ℝ :=
  ⟨a.val x,fderiv ℝ (extendZero U a.val) x.val v⟩

theorem smooth (o : IsOpen U) (x : U) (a : carrierAlgebra U) :
    DifferentiableAt ℝ (extendZero U a.val) x.val :=
  ((smooth_iff o a.val).mp a.property x.val x.property).differentiableAt (by simp)

theorem coefficient (o : IsOpen U) (x : U) (v : Fin n → ℝ) (a : carrierAlgebra U)
    (g : (Fin n → ℝ) → ℝ) (e : ∀ t : U, a.val t = g t.val) :
    (read x v a).snd = fderiv ℝ g x.val v := by
  have h : extendZero U a.val =ᶠ[𝓝 x.val] g := by
    filter_upwards [o.mem_nhds x.property] with t ht
    exact (extendZero_mem _ (⟨t,ht⟩ : U)).trans (e _)
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v) h.fderiv_eq

def jet (o : IsOpen U) (x : U) (v : Fin n → ℝ) :
    Hom (carrierAlgebra U) (DualNumber ℝ) where
  toFun := read x v
  map_act := by
    intro k f a
    apply TrivSqZeroExt.ext
    · rfl
    let g := fun t i => extendZero U (a i).val t
    have dg : DifferentiableAt ℝ g x.val :=
      differentiableAt_pi.mpr fun i => smooth o x (a i)
    have df := f.property.differentiable (by simp) (g x.val)
    rw [coefficient o x v _ (f.val ∘ g) (by
      intro t
      change f.val (fun i => (a i).val t) = f.val (g t.val)
      simp [g])]
    rw [fderiv_comp _ df dg,ContinuousLinearMap.comp_apply,linear_coordinates]
    have gx : g x.val = fun i => (a i).val x := funext fun _ => extendZero_mem _ x
    rw [gx]
    have hd : fderiv ℝ g x.val v = fun i => (read x v (a i)).snd := by
      rw [fderiv_pi (fun i => smooth o x (a i))]
      rfl
    rw [hd]
    rfl

theorem pullback (o : IsOpen U) (p : IsOpen V) (f : Map U V) (x : U) (v : Fin n → ℝ) :
    Hom.comp (jet o x v) (Map.pullback f) =
      jet p (f x) (fderiv ℝ f.representative x.val v) := by
  apply Hom.ext
  intro a
  apply TrivSqZeroExt.ext
  · rfl
  change (read x v (Map.pullback f a)).snd = (read (f x) _ a).snd
  rw [coefficient o x v _ (extendZero V a.val ∘ f.representative) (by
    intro t
    rw [Function.comp_apply,Map.representative_mem,extendZero_mem]
    rfl)]
  have df := (f.smooth_representative.contDiffAt (o.mem_nhds x.property)).differentiableAt (by simp)
  have da : DifferentiableAt ℝ (extendZero V a.val) (f.representative x.val) := by
    rw [Map.representative_mem]
    exact smooth p _ _
  rw [fderiv_comp _ da df,ContinuousLinearMap.comp_apply,Map.representative_mem]
  rfl

open Localization
variable (q : freeAlgebra n)

def chart (x : locus q) (v : Fin n → ℝ) : Hom (Principal q) (DualNumber ℝ) :=
  Hom.comp (jet (locus_open q) x v) (toOpen q)

theorem coordinates (x : locus q) (v : Fin n → ℝ) (i : Fin n) :
    chart q x v (principalBase q (generator i)) = (⟨x.val i,v i⟩ : DualNumber ℝ) := by
  apply TrivSqZeroExt.ext
  · exact toOpen_base q (generator i) x
  change (read x v (toOpen q (principalBase q (generator i)))).snd = v i
  erw [coefficient (locus_open q) x v _ (fun t => t i) (toOpen_base q (generator i))]
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v) (hasFDerivAt_apply i x.val).fderiv

theorem forced (x : locus q) (v : Fin n → ℝ) (h : Hom (Principal q) (DualNumber ℝ))
    (e : ∀ i, h (principalBase q (generator i)) = (⟨x.val i,v i⟩ : DualNumber ℝ)) :
    h = chart q x v := by
  apply (pointEquiv q).injective
  apply Subtype.ext
  exact funext fun i => (e i).trans (coordinates q x v i).symm

theorem formal (x : locus q) (v : Fin n → ℝ) :
    (dualPoints q).symm ⟨(x.val,v),x.property⟩ = chart q x v := by
  apply forced
  intro i
  have e := (dualPoints q).apply_symm_apply ⟨(x.val,v),x.property⟩
  exact TrivSqZeroExt.ext (congrArg (fun p => p.val.1 i) e) (congrArg (fun p => p.val.2 i) e)

theorem transport {r : freeAlgebra m} (f : OpenMap q r) (x : locus q) (v : Fin n → ℝ) :
    Hom.comp (chart q x v) (Localization.pullback f) =
      chart r (f x) (fderiv ℝ f.representative x.val v) := by
  apply Hom.ext
  intro a
  have e : toOpen q (Localization.pullback f a) = Map.pullback f (toOpen r a) :=
    OpenFunctions.ext fun y => pullback_apply f a y
  change jet (locus_open q) x v (toOpen q (Localization.pullback f a)) = _
  rw [e]
  exact congrArg (fun u => Hom.toFun u (toOpen r a))
    (pullback (locus_open q) (locus_open r) f x v)

end SquareKit.SmoothChartJets
