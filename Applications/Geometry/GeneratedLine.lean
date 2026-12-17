import Applications.Geometry.BandLineDescent

/-! # Frames, coefficients and maps of indexed line sections -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open CategoryTheory TopologicalSpace Opposite BandScalarSheaf
universe u v
namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {L M : Line O}
  {ι : Type v} (f : L ⟶ M) (s : ι → L.Sections ⊤) (t : ι → M.Sections ⊤)
  (ht : M.Generates t) (hf : ∀ i, f.hom.app (op ⊤) (s i) = t i)

include ht hf in
theorem locally_frame_preimage (x : X) :
    ∃ (W : Opens X), x ∈ W ∧ ∃ (_e : Frame L.action W) (d : Frame M.action W)
      (a : L.Sections W), f.hom.app (op W) a = d.equiv W le_rfl 1 := by
  obtain ⟨i, U, hU, hx, ⟨d, hd⟩⟩ := ht x
  obtain ⟨V, hV, hxV, ⟨e⟩⟩ := L.exists_frame x hx
  refine ⟨V, hxV, e, d.restrict hV, L.action.restrict le_top (s i), ?_⟩
  rw [f.naturality, hf]
  have he := d.naturality hV le_rfl (1 : O.1.obj (op U))
  rw [hd, Action.restrict_restrict, (O.1.map (homOfLE hV).op).map_one] at he
  exact he

/-- Only the target family needs to generate. -/
def isoOfGeneratingImage : L ≅ M := by
  choose W hx e d a ha using locally_frame_preimage f s t ht hf
  have hb : ∀ x V (h : V ≤ W x), Function.Bijective (f.hom.app (op V)) := by
    intro x V h
    apply bijective_of_frame_preimage f ((e x).restrict h) ((d x).restrict h)
      (L.action.restrict h (a x))
    rw [f.naturality, ha x, (d x).naturality, (O.1.map (homOfLE h).op).map_one]
    rfl
  let E := LocalHom.isoOfLocallyBijective (U := W) f hb (fun x => ⟨x, hx x⟩)
  exact { hom := E.hom, inv := E.inv, hom_inv_id := E.hom_inv_id, inv_hom_id := E.inv_hom_id }

/-- A pivot gives a frame on its maximal frame locus. The sections
only need to generate when these opens are used as a cover. -/
def pivotOpen (j : ι) := L.frameLocus (s j)

def pivotFrame (j : ι) : Frame L.action (pivotOpen s j) :=
  (L.frameLocus_isFrameSection (s j)).choose

theorem pivotFrame_one (j : ι) :
    (pivotFrame s j).equiv (pivotOpen s j) le_rfl 1 =
      L.action.restrict (show pivotOpen s j ≤ ⊤ from le_top) (s j) :=
  (L.frameLocus_isFrameSection (s j)).choose_spec

def pivotCoefficient (j i : ι) : O.1.obj (op (pivotOpen s j)) :=
  ((pivotFrame s j).equiv (pivotOpen s j) le_rfl).symm
    (L.action.restrict le_top (s i))

theorem pivotCoefficient_self (j : ι) : pivotCoefficient s j j = 1 := by
  unfold pivotCoefficient
  rw [← pivotFrame_one s j, Equiv.symm_apply_apply]

theorem pivotFrame_one_restrict (j : ι) {V : Opens X} (h : V ≤ pivotOpen s j) :
    (pivotFrame s j).equiv V h 1 = L.action.restrict (show V ≤ ⊤ from le_top) (s j) := by
  have he := (pivotFrame s j).naturality h le_rfl (1 : O.1.obj (op (pivotOpen s j)))
  rw [pivotFrame_one s, Action.restrict_restrict, (O.1.map (homOfLE h).op).map_one] at he
  exact he.symm

theorem pivotCoefficient_restrict (j i : ι) {V : Opens X} (h : V ≤ pivotOpen s j) :
    O.1.map (homOfLE h).op (pivotCoefficient s j i) =
      ((pivotFrame s j).equiv V h).symm (L.action.restrict le_top (s i)) := by
  unfold pivotCoefficient
  rw [← Frame.symm_naturality, Action.restrict_restrict]

theorem pivotCoefficient_overlap_unit (j k : ι) {V : Opens X}
    (hj : V ≤ pivotOpen s j) (hk : V ≤ pivotOpen s k) :
    IsUnit (O.1.map (homOfLE hj).op (pivotCoefficient s j k)) := by
  rw [pivotCoefficient_restrict s]
  apply (L.isFrameSection_iff_unit ((pivotFrame s j).restrict hj) _).mp
  exact (L.le_frameLocus_iff (s k) V).mp hk

theorem pivotCoefficient_change (j k i : ι) {V : Opens X}
    (hj : V ≤ pivotOpen s j) (hk : V ≤ pivotOpen s k) :
    O.1.map (homOfLE hj).op (pivotCoefficient s j i) =
      O.1.map (homOfLE hj).op (pivotCoefficient s j k) *
        O.1.map (homOfLE hk).op (pivotCoefficient s k i) := by
  rw [pivotCoefficient_restrict s, pivotCoefficient_restrict s, pivotCoefficient_restrict s]
  have he := pivotFrame_one_restrict s k hk
  have h := Frame.coefficient_change ((pivotFrame s j).restrict hj)
    ((pivotFrame s k).restrict hk) V le_rfl (L.action.restrict le_top (s i))
  rw [Frame.transitionUnit_val] at h
  change ((pivotFrame s j).equiv V hj).symm _ =
    ((pivotFrame s j).equiv V hj).symm ((pivotFrame s k).equiv V hk 1) * _ at h
  rw [he] at h
  exact h

theorem pivotCoefficient_in_frame (j i : ι) {V : Opens X} (h : V ≤ pivotOpen s j)
    (e : Frame L.action V)
    (he : e.equiv V le_rfl 1 = L.action.restrict (show V ≤ ⊤ from le_top) (s j)) :
    O.1.map (homOfLE h).op (pivotCoefficient s j i) =
      (e.equiv V le_rfl).symm (L.action.restrict le_top (s i)) := by
  rw [pivotCoefficient_restrict s]
  have hf : (𝟙 L : L ⟶ L).hom.app (op V)
      (((pivotFrame s j).restrict h).equiv V le_rfl 1) = e.equiv V le_rfl 1 := by
    change (pivotFrame s j).equiv V h 1 = e.equiv V le_rfl 1
    rw [pivotFrame_one_restrict s, he]
  exact (Line.frameCoefficient_map (𝟙 L) ((pivotFrame s j).restrict h) e hf _).symm

include hf in
theorem pivotCoefficient_map (j i : ι) {V : Opens X}
    (hA : V ≤ pivotOpen s j) (hB : V ≤ pivotOpen t j) :
    O.1.map (homOfLE hA).op (pivotCoefficient s j i) = O.1.map (homOfLE hB).op (pivotCoefficient t j i) := by
  rw [pivotCoefficient_restrict s, pivotCoefficient_restrict t]
  have hm : f.hom.app (op V) ((pivotFrame s j).equiv V hA 1) =
      (pivotFrame t j).equiv V hB 1 := by
    rw [pivotFrame_one_restrict s, pivotFrame_one_restrict t, f.naturality, hf]
  have h := Line.frameCoefficient_map f ((pivotFrame s j).restrict hA)
    ((pivotFrame t j).restrict hB) hm (L.action.restrict le_top (s i))
  rw [f.naturality, hf] at h
  exact h.symm

end BandLine.Line
