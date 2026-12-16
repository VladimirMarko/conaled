import Applications.Matroid.ThreeTermDecomposition
import Examples.MatroidThreeTerm

/-! # Relative signs survive projectivization of separated triples -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidSeparated
open Applications.Matroid Applications.Matroid.FieldPlucker MatroidThreeTerm Set

/-- One identity block and an equally large block of zero rows. -/
def rows {r : ℕ} (a : Bool) (z : Bool × Fin r) (i : Fin r) : ℚ :=
  if z.1 = a ∧ z.2 = i then 1 else 0

theorem minor_identity (r : ℕ) (a : Bool) :
    minor (rows a) (fun i : Fin r ↦ (a,i)) = 1 := by
  have he : Matrix.of (fun i : Fin r ↦ fun j ↦ rows a (a,i) j) = 1 := by
    ext i j
    simp [rows,Matrix.one_apply]
  exact (congrArg Matrix.det he).trans Matrix.det_one

theorem minor_block (a : Bool) : minor (rows a) (block a) = 1 := minor_identity 3 a

def system (r : ℕ) (a : Bool) : PluckerCoordinates ℚ (Bool × Fin r) r :=
  maximalMinors (rows a) ⟨fun i ↦ (a,i), by rw [minor_identity r a]; exact one_ne_zero⟩

theorem system_strong (r : ℕ) (a : Bool) : (system r a).Strong := maximalMinors_strong _ _

def triple := system 3

theorem strong (a : Bool) : (triple a).Strong := system_strong 3 a

theorem label_of_base {r : ℕ} {a : Bool} {B : Set (Bool × Fin r)} (hb : (system r a).IsBase B)
    {z : Bool × Fin r} (hz : z ∈ B) : z.1 = a := by
  obtain ⟨x,rfl,hx⟩ := hb
  obtain ⟨i,rfl⟩ := hz
  by_contra h
  apply hx
  change minor (rows a) x = 0
  unfold minor
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  simp [rows,h]

theorem distance {r : ℕ} {a b : Bool} {B D : Set (Bool × Fin r)}
    (hb : (system r a).IsBase B) (hd : (system r b).IsBase D) (h : a ≠ b) :
    (B \ D).ncard = r := by
  have he : B \ D = B := Subset.antisymm sdiff_subset fun z hz ↦
    ⟨hz,fun hzd ↦ h ((label_of_base hb hz).symm.trans (label_of_base hd hzd))⟩
  rw [he,hb.ncard]

theorem separated_system {r : ℕ} (hr : 3 ≤ r) : PluckerCoordinates.Separated (system r) := by
  intro a b B D hb hd hle
  by_contra h
  rw [distance hb hd h] at hle
  omega

theorem separated : PluckerCoordinates.Separated triple := separated_system le_rfl

def signs (a : Bool) : ℚˣ := if a then -1 else 1

theorem signed_threeTerm : (separated.scale signs).glue.ThreeTerm :=
  (separated.scale signs).threeTerm fun a ↦ ((strong a).scale (signs a)).weak.2

theorem signed_components :
    components (separated.scale signs).glue = range (fun a ↦ (triple a).scale (signs a)) :=
  components_glue _ (fun a ↦ (strong a).scale (signs a))

theorem same_support (B : Set Label) :
    (separated.scale signs).glue.IsBase B ↔ separated.glue.IsBase B := by
  simp only [PluckerCoordinates.Separated.glue_isBase_iff, PluckerCoordinates.scale_isBase]

theorem distinct_classes : ¬ (separated.scale signs).glue.ScalarEquivalent separated.glue := by
  rw [separated.scalarEquivalent_scale_iff]
  rintro ⟨w,hw⟩
  have he := congrArg (fun u : ℚˣ ↦ (u : ℚ)) ((hw false).trans (hw true).symm)
  norm_num [signs] at he

theorem empty_basis (p : PluckerCoordinates ℚ Empty 0) :
    ∃ h : PluckerCoordinates.Separated (fun _ : Unit ↦ p), h.glue = p := by
  have h : PluckerCoordinates.Separated (fun _ : Unit ↦ p) :=
    fun _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _
  exact ⟨h,h.glue_of_subsingleton ()⟩

end Examples.MatroidSeparated
