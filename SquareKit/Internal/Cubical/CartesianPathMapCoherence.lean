import SquareKit.Internal.Cubical.CartesianEquivalenceExtension

/-! Native maps preserve selected path concatenation and reversal up to whole 2-paths.
The comparison fills dependent path families to compare squares with three common edges. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.PathMapCoherence
open CategoryTheory
universe u
def endpointIso {Ξ : Context.{u}} {A : Family Ξ}
    {a b c d : Term A} (h : a = c) (k : b = d) :
    homogeneousPath A a b ≅ homogeneousPath A c d where
  hom := {
    app := fun _ => TypeCat.ofHom (fun p => ⟨p.val, fun {y} f =>
      ⟨(p.property f).1.trans (congrArg (fun t => t.val y) h),
       (p.property f).2.trans (congrArg (fun t => t.val y) k)⟩⟩)
    naturality := fun _ _ _ => rfl }
  inv := {
    app := fun _ => TypeCat.ofHom (fun p => ⟨p.val, fun {y} f =>
      ⟨(p.property f).1.trans (congrArg (fun t => t.val y) h.symm),
       (p.property f).2.trans (congrArg (fun t => t.val y) k.symm)⟩⟩)
    naturality := fun _ _ _ => rfl }

end SquareKit.Cubical.Cartesian.PathMapCoherence

set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.DependentLineEndpoint
open CategoryTheory SquareKit.Cubical.Cartesian
universe u
variable {Γ : Context.{u}} {A : Family (total (interval Γ))}
    (l r : Term A)
noncomputable def tube :
    PartialSection (reindex A (NativeSquare.vertical Γ))
      ((NativeSquare.sides Γ).reindex (projection (interval (total (interval Γ))))) where
  val x _ := by
    classical
    exact if (Subcontext.intervalFace Γ false).Holds
      ((projection (interval (total (interval Γ)))).mapElements.obj x) then
      (Term.reindex l (NativeSquare.vertical Γ)).val x
    else (Term.reindex r (NativeSquare.vertical Γ)).val x
  natural {x y} f hx := by
    classical
    let px := (projection (interval (total (interval Γ)))).mapElements.obj x
    let py := (projection (interval (total (interval Γ)))).mapElements.obj y
    let pf := (projection (interval (total (interval Γ)))).mapElements.map f
    by_cases h₀ : (Subcontext.intervalFace Γ false).Holds px
    · have hy := (Subcontext.intervalFace Γ false).natural pf h₀
      change (reindex A (NativeSquare.vertical Γ)).map f
        (if (Subcontext.intervalFace Γ false).Holds px then _ else _) =
        (if (Subcontext.intervalFace Γ false).Holds py then _ else _)
      rw [ite_eq_left h₀, ite_eq_left hy]
      exact (Term.reindex l (NativeSquare.vertical Γ)).property f
    · have h₁ : (Subcontext.intervalFace Γ true).Holds px := hx.resolve_left h₀
      have hy₁ := (Subcontext.intervalFace Γ true).natural pf h₁
      have hy₀ : ¬ (Subcontext.intervalFace Γ false).Holds py :=
        fun h => NativeSquare.endpoints_disjoint py h hy₁
      change (reindex A (NativeSquare.vertical Γ)).map f
        (if (Subcontext.intervalFace Γ false).Holds px then _ else _) =
        (if (Subcontext.intervalFace Γ false).Holds py then _ else _)
      rw [ite_eq_right h₀, ite_eq_right hy₀]
      exact (Term.reindex r (NativeSquare.vertical Γ)).property f

theorem tube_left (x : (total (interval (total (interval Γ)))).Elements)
    (h : (Subcontext.intervalFace Γ false).Holds
      ((projection (interval (total (interval Γ)))).mapElements.obj x)) :
    (tube l r).val x (Or.inl h) = (Term.reindex l (NativeSquare.vertical Γ)).val x := by
  classical
  exact ite_eq_left h
theorem tube_right (x : (total (interval (total (interval Γ)))).Elements)
    (h : (Subcontext.intervalFace Γ true).Holds
      ((projection (interval (total (interval Γ)))).mapElements.obj x)) :
    (tube l r).val x (Or.inr h) = (Term.reindex r (NativeSquare.vertical Γ)).val x := by
  classical
  exact ite_eq_right (fun h₀ => NativeSquare.endpoints_disjoint _ h₀ h)

variable (ε : Bool) (b : Term (reindex A (endpointSub Γ ε)))
    (hl : Term.reindex l (endpointSub Γ ε) = b)
    (hr : Term.reindex r (endpointSub Γ ε) = b)
noncomputable def box : OpenBox (reindex A (NativeSquare.vertical Γ))
    (NativeSquare.sides Γ) (endpoint (total (interval Γ)) ε) where
  tube := tube l r
  base := Term.reindex b (projection (interval Γ))
  boundary x hx := by
    rcases hx with hx | hx
    · rw [tube_left l r _ hx]
      have he := (NativeSquare.endpoint_iff false x).mp hx
      rcases x with @⟨I, γ, i⟩
      change i = ⟨Cube.endpoint I.unop false⟩ at he
      subst i
      exact congrArg (fun t => t.val (Γ.elementsMk I γ)) hl
    · rw [tube_right l r _ hx]
      have he := (NativeSquare.endpoint_iff true x).mp hx
      rcases x with @⟨I, γ, i⟩
      change i = ⟨Cube.endpoint I.unop true⟩ at he
      subst i
      exact congrArg (fun t => t.val (Γ.elementsMk I γ)) hr
variable (F : Filling A) (hF : F.Lawful)
noncomputable def filling := F.fill (NativeSquare.vertical Γ) (NativeSquare.sides Γ)
  (endpoint (total (interval Γ)) ε) (box l r ε b hl hr)
noncomputable def opposite := Term.reindex (filling l r ε b hl hr F)
  (endpointSub (total (interval Γ)) (!ε))
include hF in
theorem opposite_left : Term.reindex (opposite l r ε b hl hr F) (endpointSub Γ false) =
    Term.reindex l (endpointSub Γ (!ε)) := by
  apply Term.ext
  intro x
  let z := (endpointSub (total (interval Γ)) (!ε)).mapElements.obj
    ((endpointSub Γ false).mapElements.obj x)
  exact ((hF.fills _ _ _ (box l r ε b hl hr)).2 z (Or.inl rfl)).trans
    (tube_left l r z rfl)
include hF in
theorem opposite_right : Term.reindex (opposite l r ε b hl hr F) (endpointSub Γ true) =
    Term.reindex r (endpointSub Γ (!ε)) := by
  apply Term.ext
  intro x
  let z := (endpointSub (total (interval Γ)) (!ε)).mapElements.obj
    ((endpointSub Γ true).mapElements.obj x)
  exact ((hF.fills _ _ _ (box l r ε b hl hr)).2 z (Or.inr rfl)).trans
    (tube_right l r z rfl)
noncomputable def comparison : Term (homogeneousPath (reindex A (endpointSub Γ (!ε)))
    (Term.reindex l (endpointSub Γ (!ε))) (Term.reindex r (endpointSub Γ (!ε)))) :=
  pathLam (opposite l r ε b hl hr F)
    (opposite_left l r ε b hl hr F hF) (opposite_right l r ε b hl hr F hF)
end SquareKit.Cubical.Cartesian.DependentLineEndpoint

namespace SquareKit.Cubical.Cartesian.SquareOutputComparison
open CategoryTheory SquareKit.Cubical.Cartesian
universe u
variable {Γ : Context.{u}} {A : Family Γ}
    (l r : Term (intervalCoefficient A))
    (q : Term (reindex A (NativeSquare.squareBase Γ)))
    (hl : Term.reindex q (intervalSub (endpointSub Γ false)) = l)
    (hr : Term.reindex q (intervalSub (endpointSub Γ true)) = r)
def line : Term (homogeneousPath (intervalCoefficient A) l r) :=
  pathLam (Term.reindex q (swapIntervals Γ)) hl hr
def output (β : Bool) : Term (homogeneousPath A
    (Term.reindex l (endpointSub Γ β)) (Term.reindex r (endpointSub Γ β))) :=
  pathLam (NativeSquare.slice q β)
    (congrArg (fun t => Term.reindex t (endpointSub Γ β)) hl)
    (congrArg (fun t => Term.reindex t (endpointSub Γ β)) hr)
theorem line_output (β : Bool) :
    homogeneousReindex (line l r q hl hr) (endpointSub Γ β) = output l r q hl hr β := by
  apply pathApp_injective
  exact pathApp_reindex (line l r q hl hr) (endpointSub Γ β)
variable (q' : Term (reindex A (NativeSquare.squareBase Γ)))
    (hl' : Term.reindex q' (intervalSub (endpointSub Γ false)) = l)
    (hr' : Term.reindex q' (intervalSub (endpointSub Γ true)) = r)
    (ε : Bool)
    (hs : Term.reindex q (endpointSub (total (interval Γ)) ε) =
      Term.reindex q' (endpointSub (total (interval Γ)) ε))
include hs in
theorem source_eq :
    Term.reindex (line l r q hl hr) (endpointSub Γ ε) =
      Term.reindex (line l r q' hl' hr') (endpointSub Γ ε) := by
  apply Term.map_injective_of_iso (EquivalenceFamilies.homogeneousReindexIso
    (intervalCoefficient A) l r (endpointSub Γ ε))
  apply pathApp_injective
  change pathApp (homogeneousReindex (line l r q hl hr) (endpointSub Γ ε)) =
    pathApp (homogeneousReindex (line l r q' hl' hr') (endpointSub Γ ε))
  exact (pathApp_reindex (line l r q hl hr) (endpointSub Γ ε)).trans
    (hs.trans (pathApp_reindex (line l r q' hl' hr') (endpointSub Γ ε)).symm)

variable (F : Filling A) (hF : F.Lawful)
noncomputable def comparison :=
  let FB := F.reindex (projection (interval Γ))
  let hFB := hF.reindex (projection (interval Γ))
  let FP := pathFilling (FB.reindex (projection (interval (total (interval Γ)))))
    (hFB.reindex _) l r
  let hFP := pathFilling_lawful (FB.reindex (projection (interval (total (interval Γ)))))
    (hFB.reindex _) l r
  let H := DependentLineEndpoint.comparison (line l r q hl hr) (line l r q' hl' hr') ε
    (Term.reindex (line l r q hl hr) (endpointSub Γ ε)) rfl
    (source_eq l r q hl hr q' hl' hr' ε hs).symm FP hFP
  homogeneousPathMap (EquivalenceFamilies.homogeneousReindexIso
    (intervalCoefficient A) l r (endpointSub Γ (!ε))).hom H
noncomputable def outputs : Term (homogeneousPath
    (homogeneousPath A (Term.reindex l (endpointSub Γ (!ε))) (Term.reindex r (endpointSub Γ (!ε))))
    (output l r q hl hr (!ε)) (output l r q' hl' hr' (!ε))) :=
  Term.map (eqToHom (congrArg₂ (homogeneousPath _)
    (line_output l r q hl hr (!ε)) (line_output l r q' hl' hr' (!ε))))
    (comparison l r q hl hr q' hl' hr' ε hs F hF)
end SquareKit.Cubical.Cartesian.SquareOutputComparison

namespace SquareKit.Cubical.Cartesian.PathMapCoherence
open CategoryTheory SquareKit.Cubical.Cartesian
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
    (f : A ⟶ B) {a b c : Term A}
    (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
noncomputable def concat : Term (homogeneousPath
    (homogeneousPath B (Term.map f a) (Term.map f c))
    (homogeneousPathMap f (homogeneousConcat FA hFA p q))
    (homogeneousConcat FB hFB (homogeneousPathMap f p) (homogeneousPathMap f q))) := by
  let π := projection (interval Γ)
  let k := Functor.whiskerLeft π.mapElements f
  let p' := homogeneousPathMap f p
  let q' := homogeneousPathMap f q
  let l := Term.reindex a π
  let l' := Term.reindex (Term.map f a) π
  let h := (pathApp_one p).trans (pathApp_zero q).symm
  let h' := (pathApp_one p').trans (pathApp_zero q').symm
  let z := NativeSquare.fill FA false l (pathApp q) (pathApp p) (pathApp_zero p) h
  let z₀ := Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f) z
  let z₁ := NativeSquare.fill FB false l' (pathApp q') (pathApp p') (pathApp_zero p') h'
  have hl₀ : Term.reindex z₀ (intervalSub (endpointSub Γ false)) = l' :=
    congrArg (Term.map k) (NativeSquare.fill_left FA hFA false l (pathApp q) (pathApp p) (pathApp_zero p) h)
  have hr₀ : Term.reindex z₀ (intervalSub (endpointSub Γ true)) = pathApp q' :=
    congrArg (Term.map k) (NativeSquare.fill_right FA hFA false l (pathApp q) (pathApp p) (pathApp_zero p) h)
  have hs₀ : Term.reindex z₀ (endpointSub (total (interval Γ)) false) = pathApp p' :=
    congrArg (Term.map k) (NativeSquare.fill_source FA hFA false l (pathApp q) (pathApp p) (pathApp_zero p) h)
  have hl₁ := NativeSquare.fill_left FB hFB false l' (pathApp q') (pathApp p') (pathApp_zero p') h'
  have hr₁ := NativeSquare.fill_right FB hFB false l' (pathApp q') (pathApp p') (pathApp_zero p') h'
  have hs₁ := NativeSquare.fill_source FB hFB false l' (pathApp q') (pathApp p') (pathApp_zero p') h'
  let H := SquareOutputComparison.outputs l' (pathApp q') z₀ hl₀ hr₀ z₁ hl₁ hr₁ false
    (hs₀.trans hs₁.symm) FB hFB
  let j := PathMapCoherence.endpointIso (show Term.reindex l' (endpointSub Γ true) = Term.map f a from rfl)
    (pathApp_one q')
  let K := homogeneousPathMap j.hom H
  have h₀ : Term.map j.hom (SquareOutputComparison.output l' (pathApp q') z₀ hl₀ hr₀ true) =
      homogeneousPathMap f (homogeneousConcat FA hFA p q) := by
    apply pathApp_injective
    rfl
  have h₁ : Term.map j.hom (SquareOutputComparison.output l' (pathApp q') z₁ hl₁ hr₁ true) =
      homogeneousConcat FB hFB p' q' := by
    apply pathApp_injective
    rfl
  exact Term.map (PathMapCoherence.endpointIso h₀ h₁).hom K
noncomputable def reverse : Term (homogeneousPath
    (homogeneousPath B (Term.map f b) (Term.map f a))
    (homogeneousPathMap f (homogeneousReverse FA hFA p))
    (homogeneousReverse FB hFB (homogeneousPathMap f p))) := by
  let π := projection (interval Γ)
  let k := Functor.whiskerLeft π.mapElements f
  let p' := homogeneousPathMap f p
  let l := Term.reindex b π
  let l' := Term.reindex (Term.map f b) π
  let h := (pathApp_one p).symm
  let h' := (pathApp_one p').symm
  let z := NativeSquare.fill FA true l (pathApp p) l rfl h
  let z₀ := Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f) z
  let z₁ := NativeSquare.fill FB true l' (pathApp p') l' rfl h'
  have hl₀ : Term.reindex z₀ (intervalSub (endpointSub Γ false)) = l' :=
    congrArg (Term.map k) (NativeSquare.fill_left FA hFA true l (pathApp p) l rfl h)
  have hr₀ : Term.reindex z₀ (intervalSub (endpointSub Γ true)) = pathApp p' :=
    congrArg (Term.map k) (NativeSquare.fill_right FA hFA true l (pathApp p) l rfl h)
  have hs₀ : Term.reindex z₀ (endpointSub (total (interval Γ)) true) = l' :=
    congrArg (Term.map k) (NativeSquare.fill_source FA hFA true l (pathApp p) l rfl h)
  have hl₁ := NativeSquare.fill_left FB hFB true l' (pathApp p') l' rfl h'
  have hr₁ := NativeSquare.fill_right FB hFB true l' (pathApp p') l' rfl h'
  have hs₁ := NativeSquare.fill_source FB hFB true l' (pathApp p') l' rfl h'
  let H := SquareOutputComparison.outputs l' (pathApp p') z₀ hl₀ hr₀ z₁ hl₁ hr₁ true
    (hs₀.trans hs₁.symm) FB hFB
  let j := PathMapCoherence.endpointIso (show Term.reindex l' (endpointSub Γ false) = Term.map f b from rfl)
    (pathApp_zero p')
  let K := homogeneousPathMap j.hom H
  have h₀ : Term.map j.hom (SquareOutputComparison.output l' (pathApp p') z₀ hl₀ hr₀ false) =
      homogeneousPathMap f (homogeneousReverse FA hFA p) := by
    apply pathApp_injective
    rfl
  have h₁ : Term.map j.hom (SquareOutputComparison.output l' (pathApp p') z₁ hl₁ hr₁ false) =
      homogeneousReverse FB hFB p' := by
    apply pathApp_injective
    rfl
  exact Term.map (PathMapCoherence.endpointIso h₀ h₁).hom K
end SquareKit.Cubical.Cartesian.PathMapCoherence

namespace SquareKit.Cubical.Cartesian
open CategoryTheory
universe u
namespace MaxConnection
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
variable {a b : Term A} (p : Term (homogeneousPath A a b))
abbrev line := total (interval Γ)
abbrev square := total (interval (line (Γ := Γ)))
abbrev cubeBase := projection (interval (square (Γ := Γ))) ≫ NativeSquare.squareBase Γ
abbrev faceY := NativeSquare.sides (line (Γ := Γ))
abbrev faceX := (faceY (Γ := Γ)).reindex (swapIntervals Γ)
abbrev faces := (faceY (Γ := Γ)).join (faceX (Γ := Γ))
abbrev swapXY := intervalSub (swapIntervals Γ)
noncomputable def seed : Term (reindex A (NativeSquare.squareBase Γ)) :=
  NativeSquare.fill F true (pathApp p) (Term.reindex b (projection (interval Γ))) (Term.reindex b (projection (interval Γ))) (pathApp_one p).symm rfl
noncomputable def tubeY : PartialSection (reindex A (cubeBase (Γ := Γ)))
    ((faceY (Γ := Γ)).reindex (projection (interval (square (Γ := Γ))))) :=
  NativeSquare.tube (A := intervalCoefficient A)
    (Term.reindex (seed F p) (swapIntervals Γ)) (Term.reindex b (NativeSquare.squareBase Γ))
noncomputable def tubeX : PartialSection (reindex A (cubeBase (Γ := Γ)))
    ((faceX (Γ := Γ)).reindex (projection (interval (square (Γ := Γ))))) :=
  (tubeY F p).reindex (swapXY (Γ := Γ))
include hF in
theorem seed_one : Term.reindex (seed F p) (endpointSub (line (Γ := Γ)) true) =
    Term.reindex b (projection (interval Γ)) :=
  NativeSquare.fill_source F hF true (pathApp p) (Term.reindex b (projection (interval Γ))) (Term.reindex b (projection (interval Γ))) (pathApp_one p).symm rfl

include hF in
theorem compatible : (tubeY F p).Compatible (tubeX F p) := by
  intro z hy hx
  rcases Or.symm hy with hy | hy <;> rcases Or.symm hx with hx | hx
  · exact (NativeSquare.tube_right (A := intervalCoefficient A) (Term.reindex (seed F p) (swapIntervals Γ)) (Term.reindex b (NativeSquare.squareBase Γ)) z hy).trans
      (NativeSquare.tube_right (A := intervalCoefficient A) (Term.reindex (seed F p) (swapIntervals Γ)) (Term.reindex b (NativeSquare.squareBase Γ)) ((swapXY (Γ := Γ)).mapElements.obj z) hx).symm
  · rw [show (tubeY F p).val z (Or.inr hy) = _ from NativeSquare.tube_right (A := intervalCoefficient A) (Term.reindex (seed F p) (swapIntervals Γ)) (Term.reindex b (NativeSquare.squareBase Γ)) z hy]
    change _ = (tubeY F p).val ((swapXY (Γ := Γ)).mapElements.obj z) (Or.inl hx)
    rw [show (tubeY F p).val ((swapXY (Γ := Γ)).mapElements.obj z) (Or.inl hx) = _ from
      NativeSquare.tube_left (A := intervalCoefficient A) (Term.reindex (seed F p) (swapIntervals Γ)) (Term.reindex b (NativeSquare.squareBase Γ)) ((swapXY (Γ := Γ)).mapElements.obj z) hx]
    have he := (NativeSquare.endpoint_iff true _).mp hy
    rcases z with @⟨I, ⟨⟨γ,x⟩,y⟩,k⟩
    change y = ⟨Cube.endpoint I.unop true⟩ at he
    subst y
    exact (congrArg (fun t => t.val (extendObj (interval Γ) (Γ.elementsMk I γ) k)) (seed_one F hF p)).symm
  · change (tubeY F p).val z (Or.inl hy) = (tubeY F p).val ((swapXY (Γ := Γ)).mapElements.obj z) (Or.inr hx)
    rw [show (tubeY F p).val z (Or.inl hy) = _ from NativeSquare.tube_left (A := intervalCoefficient A) (Term.reindex (seed F p) (swapIntervals Γ)) (Term.reindex b (NativeSquare.squareBase Γ)) z hy,
      show (tubeY F p).val ((swapXY (Γ := Γ)).mapElements.obj z) (Or.inr hx) = _ from
        NativeSquare.tube_right (A := intervalCoefficient A) (Term.reindex (seed F p) (swapIntervals Γ)) (Term.reindex b (NativeSquare.squareBase Γ)) ((swapXY (Γ := Γ)).mapElements.obj z) hx]
    have he := (NativeSquare.endpoint_iff true _).mp hx
    rcases z with @⟨I, ⟨⟨γ,x⟩,y⟩,k⟩
    change x = ⟨Cube.endpoint I.unop true⟩ at he
    subst x
    exact congrArg (fun t => t.val (extendObj (interval Γ) (Γ.elementsMk I γ) k)) (seed_one F hF p)
  · change (tubeY F p).val z (Or.inl hy) = (tubeY F p).val ((swapXY (Γ := Γ)).mapElements.obj z) (Or.inl hx)
    rw [show (tubeY F p).val z (Or.inl hy) = _ from NativeSquare.tube_left (A := intervalCoefficient A) (Term.reindex (seed F p) (swapIntervals Γ)) (Term.reindex b (NativeSquare.squareBase Γ)) z hy,
      show (tubeY F p).val ((swapXY (Γ := Γ)).mapElements.obj z) (Or.inl hx) = _ from
        NativeSquare.tube_left (A := intervalCoefficient A) (Term.reindex (seed F p) (swapIntervals Γ)) (Term.reindex b (NativeSquare.squareBase Γ)) ((swapXY (Γ := Γ)).mapElements.obj z) hx]
    have hey := (NativeSquare.endpoint_iff false _).mp hy
    have hex := (NativeSquare.endpoint_iff false _).mp hx
    rcases z with @⟨I, ⟨⟨γ,x⟩,y⟩,k⟩
    change y = ⟨Cube.endpoint I.unop false⟩ at hey
    change x = ⟨Cube.endpoint I.unop false⟩ at hex
    subst x
    subst y
    rfl

noncomputable def tube : PartialSection (reindex A (cubeBase (Γ := Γ)))
    ((faces (Γ := Γ)).reindex (projection (interval (square (Γ := Γ))))) :=
  (tubeY F p).glue (tubeX F p) (compatible F hF p)

include hF in
theorem tubeY_source (z : (square (Γ := Γ)).Elements) (h : (faceY (Γ := Γ)).Holds z) :
    (tubeY F p).val ((endpointSub (square (Γ := Γ)) true).mapElements.obj z) h =
      (Term.reindex b (NativeSquare.squareBase Γ)).val z := by
  rcases Or.symm h with h | h
  · exact NativeSquare.tube_right (A := intervalCoefficient A) _ _ ((endpointSub (square (Γ := Γ)) true).mapElements.obj z) h
  · rw [show (tubeY F p).val ((endpointSub (square (Γ := Γ)) true).mapElements.obj z) (Or.inl h) = _ from
      NativeSquare.tube_left (A := intervalCoefficient A)
        (Term.reindex (seed F p) (swapIntervals Γ)) (Term.reindex b (NativeSquare.squareBase Γ)) ((endpointSub (square (Γ := Γ)) true).mapElements.obj z) h]
    exact congrArg (fun t => t.val ((projection (interval (line (Γ := Γ)))).mapElements.obj z))
      (NativeSquare.fill_right F hF true (pathApp p) (Term.reindex b (projection (interval Γ))) (Term.reindex b (projection (interval Γ))) (pathApp_one p).symm rfl)

noncomputable def box : OpenBox (reindex A (cubeBase (Γ := Γ))) (faces (Γ := Γ))
    (endpoint (square (Γ := Γ)) true) where
  tube := tube F hF p
  base := Term.reindex b (NativeSquare.squareBase Γ)
  boundary z h := by
    rcases h with h | h
    · exact (glueValue_left (tubeY F p) (tubeX F p) _ (Or.inl h) h).trans (tubeY_source F hF p z h)
    · exact (glueValue_right (tubeY F p) (tubeX F p) (compatible F hF p) _ (Or.inr h) h).trans
        (tubeY_source F hF p ((swapIntervals Γ).mapElements.obj z) h)

noncomputable def filling : Term (reindex A (cubeBase (Γ := Γ))) :=
  F.fill (cubeBase (Γ := Γ)) (faces (Γ := Γ)) (endpoint (square (Γ := Γ)) true) (box F hF p)
noncomputable def squareTerm : Term (reindex A (NativeSquare.squareBase Γ)) :=
  Term.reindex (filling F hF p) (endpointSub (square (Γ := Γ)) false)

include hF in
theorem filling_on_faceY (z : (total (interval (square (Γ := Γ)))).Elements)
    (h : (faceY (Γ := Γ)).Holds ((projection (interval (square (Γ := Γ)))).mapElements.obj z)) :
    (filling F hF p).val z = (tubeY F p).val z h :=
  ((hF.fills _ _ _ (box F hF p)).2 z (Or.inl h)).trans
    (glueValue_left (tubeY F p) (tubeX F p) z (Or.inl h) h)
include hF in
theorem filling_on_faceX (z : (total (interval (square (Γ := Γ)))).Elements)
    (h : (faceX (Γ := Γ)).Holds ((projection (interval (square (Γ := Γ)))).mapElements.obj z)) :
    (filling F hF p).val z = (tubeX F p).val z h :=
  ((hF.fills _ _ _ (box F hF p)).2 z (Or.inr h)).trans
    (glueValue_right (tubeY F p) (tubeX F p) (compatible F hF p) z (Or.inr h) h)

include hF in
theorem top : Term.reindex (squareTerm F hF p) (endpointSub (line (Γ := Γ)) true) =
    Term.reindex b (projection (interval Γ)) := by
  apply Term.ext
  intro x
  let z := (endpointSub (square (Γ := Γ)) false).mapElements.obj
    ((endpointSub (line (Γ := Γ)) true).mapElements.obj x)
  exact (filling_on_faceY F hF p z (Or.inr rfl)).trans
    (NativeSquare.tube_right (A := intervalCoefficient A) _ _ z rfl)

include hF in
theorem bottom : Term.reindex (squareTerm F hF p) (endpointSub (line (Γ := Γ)) false) = pathApp p := by
  apply Term.ext
  intro x
  let z := (endpointSub (square (Γ := Γ)) false).mapElements.obj
    ((endpointSub (line (Γ := Γ)) false).mapElements.obj x)
  exact (filling_on_faceY F hF p z (Or.inl rfl)).trans
    ((NativeSquare.tube_left (A := intervalCoefficient A) _ _ z rfl).trans
      (congrArg (fun t => t.val x)
        (NativeSquare.fill_left F hF true (pathApp p) (Term.reindex b (projection (interval Γ))) (Term.reindex b (projection (interval Γ))) (pathApp_one p).symm rfl)))

include hF in
theorem right : Term.reindex (squareTerm F hF p) (intervalSub (endpointSub Γ true)) =
    Term.reindex b (projection (interval Γ)) := by
  apply Term.ext
  intro x
  let z := (endpointSub (square (Γ := Γ)) false).mapElements.obj
    ((intervalSub (endpointSub Γ true)).mapElements.obj x)
  exact (filling_on_faceX F hF p z (Or.inr rfl)).trans
    (NativeSquare.tube_right (A := intervalCoefficient A) _ _ ((swapXY (Γ := Γ)).mapElements.obj z) rfl)

include hF in
theorem left : Term.reindex (squareTerm F hF p) (intervalSub (endpointSub Γ false)) = pathApp p := by
  apply Term.ext
  intro x
  let z := (endpointSub (square (Γ := Γ)) false).mapElements.obj
    ((intervalSub (endpointSub Γ false)).mapElements.obj x)
  exact (filling_on_faceX F hF p z (Or.inl rfl)).trans
    ((NativeSquare.tube_left (A := intervalCoefficient A) _ _ ((swapXY (Γ := Γ)).mapElements.obj z) rfl).trans
      (congrArg (fun t => t.val x)
        (NativeSquare.fill_left F hF true (pathApp p) (Term.reindex b (projection (interval Γ))) (Term.reindex b (projection (interval Γ))) (pathApp_one p).symm rfl)))
end MaxConnection
namespace SquareOutputComparison
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b : Term A} (p q : Term (homogeneousPath A a b))
    (z : Term (reindex A (NativeSquare.squareBase Γ)))
    (hb : Term.reindex z (endpointSub (total (interval Γ)) false) = pathApp p)
    (ht : Term.reindex z (endpointSub (total (interval Γ)) true) = Term.reindex b (projection (interval Γ)))
    (hl : Term.reindex z (intervalSub (endpointSub Γ false)) = pathApp q)
    (hr : Term.reindex z (intervalSub (endpointSub Γ true)) = Term.reindex b (projection (interval Γ)))
noncomputable def rectify : Term (homogeneousPath (homogeneousPath A a b) p q) := by
  let z' := MaxConnection.squareTerm F hF q
  let H := outputs (pathApp q) (Term.reindex b (projection (interval Γ)))
    z hl hr z' (MaxConnection.left F hF q) (MaxConnection.right F hF q)
    true (ht.trans (MaxConnection.top F hF q).symm) F hF
  let j := PathMapCoherence.endpointIso (pathApp_zero q)
    (show Term.reindex (Term.reindex b (projection (interval Γ))) (endpointSub Γ false) = b from rfl)
  let K := homogeneousPathMap j.hom H
  have hp : Term.map j.hom (output (pathApp q) (Term.reindex b (projection (interval Γ))) z hl hr false) = p := by
    apply pathApp_injective
    exact hb
  have hq : Term.map j.hom (output (pathApp q) (Term.reindex b (projection (interval Γ))) z'
      (MaxConnection.left F hF q) (MaxConnection.right F hF q) false) = q := by
    apply pathApp_injective
    exact MaxConnection.bottom F hF q
  exact Term.map (PathMapCoherence.endpointIso hp hq).hom K
end SquareOutputComparison
namespace FiberPathRectification
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
def first (b : Term B) : Homotopy.fiber f b ⟶ A where
  app _ := TypeCat.ofHom Sigma.fst
  naturality _ _ _ := rfl
variable {a b : Term A} (p : Term (homogeneousPath B (Term.map f a) (Term.map f b)))
    (H : Term (homogeneousPath (Homotopy.fiber f (Term.map f b))
      (Homotopy.fiberIntro f (Term.map f b) a p)
      (Homotopy.fiberIntro f (Term.map f b) b (homogeneousRefl (Term.map f b)))))
def projected := homogeneousPathMap (first f (Term.map f b)) H
def square := pathApp (Homotopy.fiberPathOver f (Term.map f b)
  (projection (interval Γ)) (pathApp H))
theorem bottom : Term.reindex (square f p H) (endpointSub (total (interval Γ)) false) =
    pathApp (homogeneousPathMap f (projected f p H)) :=
  pathApp_zero (Homotopy.fiberPathOver f (Term.map f b) (projection (interval Γ)) (pathApp H))
theorem top : Term.reindex (square f p H) (endpointSub (total (interval Γ)) true) =
    Term.reindex (Term.map f b) (projection (interval Γ)) :=
  pathApp_one (Homotopy.fiberPathOver f (Term.map f b) (projection (interval Γ)) (pathApp H))
theorem left : Term.reindex (square f p H) (intervalSub (endpointSub Γ false)) = pathApp p := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  let y := Γ.elementsMk I γ
  have h := congrArg (fun z => z.val y) (pathApp_zero H)
  have hh := congrArg (fun z : (Homotopy.fiber f (Term.map f b)).obj y =>
    (show B.obj y from z.2.val.val (𝟙 (extendObj A y z.1)) r)) h
  exact hh.trans (piInverseValue_map
    (A := interval (total A)) (B := intervalCoefficient (reindex B (projection A)))
    (pair (𝟙 Γ) a) (p.val y).val (𝟙 y) r)
theorem right : Term.reindex (square f p H) (intervalSub (endpointSub Γ true)) =
    Term.reindex (Term.map f b) (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  let y := Γ.elementsMk I γ
  have h := congrArg (fun z => z.val y) (pathApp_one H)
  have hh := congrArg (fun z : (Homotopy.fiber f (Term.map f b)).obj y =>
    (show B.obj y from z.2.val.val (𝟙 (extendObj A y z.1)) r)) h
  exact hh.trans (piInverseValue_map
    (A := interval (total A)) (B := intervalCoefficient (reindex B (projection A)))
    (pair (𝟙 Γ) b) ((homogeneousRefl (Term.map f b)).val y).val (𝟙 y) r)
noncomputable def comparison (F : Filling B) (hF : F.Lawful) :
    Term (homogeneousPath (homogeneousPath B (Term.map f a) (Term.map f b))
      (homogeneousPathMap f (projected f p H)) p) :=
  SquareOutputComparison.rectify F hF (homogeneousPathMap f (projected f p H)) p
    (square f p H) (bottom f p H) (top f p H) (left f p H) (right f p H)
end FiberPathRectification
end SquareKit.Cubical.Cartesian
