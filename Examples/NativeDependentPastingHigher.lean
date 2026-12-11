import SquareKit.Internal.Cubical.NativePastingFaithfulness
import SquareKit.Internal.Cubical.CocycleHigherNonzero

/-! A nontrivial second-path observation survives the actual four-cell paste.
The control uses the native output and the proved reflection map. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.NativeDependentPastingHigher
open CategoryTheory SquareKit.Cubical SquareKit.Cubical.Presheaf
open SquareKit.Cubical.CategoryCocycles
noncomputable section
universe u
variable {Ξ : Context.{u}} {X : Family Ξ} {a b : Term X}
def ev {x : Ξ.Elements} (p : (homogeneousPath X a b).obj x) (r : (interval Ξ).obj x) : X.obj x :=
  p.val.val (𝟙 x) r
theorem ev_map {x y : Ξ.Elements} (f : x ⟶ y)
    (p : (homogeneousPath X a b).obj x) (r : (interval Ξ).obj x) :
    X.map f (ev p r) = ev ((homogeneousPath X a b).map f p) ((interval Ξ).map f r) := by
  exact (p.val.naturality (𝟙 x) f r).trans
    (congrArg (fun k : x ⟶ y => p.val.val k ((interval Ξ).map f r))
      ((Category.id_comp f).trans (Category.comp_id f).symm))
@[simp] theorem ev_zero {x : Ξ.Elements} (p : (homogeneousPath X a b).obj x) :
    ev p ((endpoint Ξ false).val x) = a.val x := (p.property (𝟙 x)).1
@[simp] theorem ev_one {x : Ξ.Elements} (p : (homogeneousPath X a b).obj x) :
    ev p ((endpoint Ξ true).val x) = b.val x := (p.property (𝟙 x)).2
abbrev Γ := terminal.{0}
abbrev A := cocycleFamily Γ
abbrev z := zeroTerm Γ
def forget (X : Family Γ) (a b : Term X) : normalizedIdentity X a b ⟶ homogeneousPath X a b :=
  (normalizedIdentityIso X a b).inv ≫ identityPath X a b
def firstForget := forget A z z
def point : Term (homogeneousPath A z z) := Term.map firstForget (firstIdentityPoint Γ)
def secondForget : secondIdentityFamily Γ ⟶ homogeneousPath (homogeneousPath A z z) point point :=
  forget (firstIdentityFamily Γ) (firstIdentityPoint Γ) (firstIdentityPoint Γ) ≫
    HomotopyLevels.pathMap firstForget (firstIdentityPoint Γ) (firstIdentityPoint Γ)
def higher := Term.map secondForget (secondIdentity Γ)
def zero := Term.map secondForget (secondZero Γ)
theorem point_ev (x : Γ.Elements) (r : (interval Γ).obj x) : ev (point.val x) r = z.val x := by
  exact LocalIdentity.eval_refl z x r
def value {x : Γ.Elements} (p : (homogeneousPath (homogeneousPath A z z) point point).obj x)
    (r s : (interval Γ).obj x) := ev (ev p r) s
theorem forget_value (t : Term (secondIdentityFamily Γ)) (x : Γ.Elements) (r s : (interval Γ).obj x) :
    value ((Term.map secondForget t).val x) r s = secondValue t x r s := rfl
abbrev L := homogeneousPath (homogeneousPath A z z) point point
variable {h k : Term L} (W : Term (homogeneousPath L h k))
def triple (x : Γ.Elements) (r s t : (interval Γ).obj x) := value (ev (W.val x) r) s t
theorem value_map {x y : Γ.Elements} (f : x ⟶ y) (p : L.obj x) (r s : (interval Γ).obj x) :
    A.map f (value p r s) = value (L.map f p) ((interval Γ).map f r) ((interval Γ).map f s) :=
  (ev_map f (ev p r) s).trans (congrArg (fun v => ev v ((interval Γ).map f s)) (ev_map f p r))
theorem triple_map {x y : Γ.Elements} (f : x ⟶ y) (r s t : (interval Γ).obj x) :
    A.map f (triple W x r s t) = triple W y ((interval Γ).map f r) ((interval Γ).map f s) ((interval Γ).map f t) :=
  (value_map f (ev (W.val x) r) s t).trans
    (congrArg (fun v => value v ((interval Γ).map f s) ((interval Γ).map f t))
      ((ev_map f (W.val x) r).trans
        (congrArg (fun p => ev p ((interval Γ).map f r)) (W.property f))))
def cube := triple W (terminalPoint ⟨3⟩) ⟨cubeAxis 0⟩ ⟨cubeAxis 1⟩ ⟨cubeAxis 2⟩
theorem cube_face (j : Fin 3) (e : Bool) :
    (cube W).pullback (Over.map (face3 j e)) =
      triple W (terminalPoint ⟨2⟩) (faceAxis j e 0) (faceAxis j e 1) (faceAxis j e 2) :=
  triple_map W (faceRestriction j e) ⟨cubeAxis 0⟩ ⟨cubeAxis 1⟩ ⟨cubeAxis 2⟩
theorem cube_start : (cube W).pullback (Over.map (face3 0 false)) =
    value (h.val (terminalPoint ⟨2⟩)) ⟨squareAxis 0⟩ ⟨squareAxis 1⟩ := by
  rw [cube_face]
  simp only [faceAxis_zero_zero, faceAxis_zero_one, faceAxis_zero_two, triple, ev_zero]
  rfl
theorem cube_finish : (cube W).pullback (Over.map (face3 0 true)) =
    value (k.val (terminalPoint ⟨2⟩)) ⟨squareAxis 0⟩ ⟨squareAxis 1⟩ := by
  rw [cube_face]
  simp only [faceAxis_zero_zero, faceAxis_zero_one, faceAxis_zero_two, triple, ev_one]
  rfl
theorem cube_side₁ (e : Bool) : (cube W).pullback (Over.map (face3 1 e)) = zeroCocycle (Over (⟨2⟩ : Cube)) := by
  rw [cube_face]
  cases e <;> simp only [faceAxis_one_zero, faceAxis_one_one, faceAxis_one_two, triple, value, ev_zero, ev_one]
  all_goals rfl
theorem cube_side₂ (e : Bool) : (cube W).pullback (Over.map (face3 2 e)) = zeroCocycle (Over (⟨2⟩ : Cube)) := by
  rw [cube_face]
  cases e <;> simp only [faceAxis_two_zero, faceAxis_two_one, faceAxis_two_two, triple, value, ev_zero, ev_one]
  all_goals rfl
def squareHomotopy : SquareHomotopy
    (value (h.val (terminalPoint ⟨2⟩)) ⟨squareAxis 0⟩ ⟨squareAxis 1⟩)
    (value (k.val (terminalPoint ⟨2⟩)) ⟨squareAxis 0⟩ ⟨squareAxis 1⟩) :=
  ⟨cube W, cube_start W, cube_finish W, cube_side₁ W, cube_side₂ W⟩
theorem no_erasure : IsEmpty (Term (homogeneousPath L higher zero)) := ⟨by
  intro W
  have h := (squareHomotopy W).observation
  change observeSquare (secondSquare (secondIdentity Γ)) = observeSquare (secondSquare (secondZero Γ)) at h
  exact Int.one_ne_zero (secondObservation_selected.symm.trans (h.trans secondObservation_zero))⟩
attribute [local irreducible] homogeneousConcat homogeneousRefl NativeFourCellPasting.paste higher zero point
def pastedHigher := NativeFourCellPasting.paste (cocycleFilling Γ) (cocycleFilling_lawful Γ)
  higher (homogeneousRefl point) point
def pastedZero := NativeFourCellPasting.paste (cocycleFilling Γ) (cocycleFilling_lawful Γ)
  zero (homogeneousRefl point) point
theorem actual_paste_no_erasure : IsEmpty (Term (homogeneousPath _ pastedHigher pastedZero)) :=
  ⟨fun W => no_erasure.false (NativePastingFaithfulness.reflectPaste
    (cocycleFilling Γ) (cocycleFilling_lawful Γ) higher zero (homogeneousRefl point) point W)⟩

end
end Examples.NativeDependentPastingHigher
