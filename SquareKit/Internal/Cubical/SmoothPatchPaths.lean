import SquareKit.Internal.Cubical.SmoothWitnessComparison
import SquareKit.Internal.Cubical.SmoothLocalComposition

/-! Forgetting patches on paths between specified local codes has a strict
section. The other composite is homotopic to identity with endpoints fixed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.PatchCode
open CategoryTheory Limits IndexedTree Decoding LineTransport Witness
universe u
variable {W P : Ordinary.{u+1}} (c : Bool → (W ⟶ V))

abbrev dropped := fun n => c n ≫ drop

private theorem projection_exists :
    ∃ f : (paths c).total ⟶ (paths (dropped c)).total,
      f ≫ (paths (dropped c)).display = (paths c).display ∧
      (paths (dropped c)).line f = (LineTransport.generic c).post drop :=
  (paths (dropped c)).line_exists (paths c).display ((LineTransport.generic c).post drop)
    (fun _ _ => rfl) (by
      intro n
      exact (congrArg (· ≫ drop) (end_eq c n)).trans (Category.assoc _ _ _))

def pathProjection := (projection_exists c).choose

theorem projection_over :
    pathProjection c ≫ (paths (dropped c)).display = (paths c).display :=
  (projection_exists c).choose_spec.1

theorem projection_line :
    (paths (dropped c)).line (pathProjection c) = (LineTransport.generic c).post drop :=
  (projection_exists c).choose_spec.2

theorem project (x : P ⟶ (paths c).total) :
    (paths (dropped c)).line (x ≫ pathProjection c) = ((paths c).line x).post drop := by
  rw [Vertical.Along.line_pre, projection_line]
  change ((LineTransport.generic c).reindex x).post drop = _
  rw [LineTransport.generic, ← Vertical.Along.line_pre, Category.comp_id]

/-- Encode a lift of the generic filled line. Projecting it recovers
the original element of the filled path display by equality. -/
theorem section_exists :
    ∃ s : (paths (dropped c)).total ⟶ (paths c).total,
      s ≫ (paths c).display = (paths (dropped c)).display ∧ s ≫ pathProjection c = 𝟙 _ := by
  let d := dropped c
  let i := (paths d).display
  have e (j) : (i ≫ c j) ≫ drop = (LineTransport.generic d).atEnd j :=
    (Category.assoc _ _ _).trans (end_eq d j).symm
  obtain ⟨L, h, z, o⟩ := lift_line (LineTransport.generic d) (e false) (e true)
  obtain ⟨s, w, l⟩ := (paths c).line_exists i L (fun _ _ => rfl)
    (by intro j; cases j; exact z; exact o)
  refine ⟨s, w, (paths d).line_ext ?_ ?_⟩
  · rw [Category.assoc, projection_over, w, Category.id_comp]
  · rw [project, l]
    exact Line.ext h

/-- Lifts of the same filled line are joined in the fixed-endpoint path
display. Compare the deformation to the second lift with its self-deformation,
so the endpoint histories agree even if they are nonconstant. -/
theorem compare_paths {x y : P ⟶ (paths c).total} {i : P ⟶ W}
    (hx : x ≫ (paths c).display = i) (hy : y ≫ (paths c).display = i)
    (e : x ≫ pathProjection c = y ≫ pathProjection c) :
    Joined (paths c).display i x y := by
  let a := ((paths c).line x).traceMap
  let b := ((paths c).line y).traceMap
  have h : a ≫ drop = b ≫ drop := congrArg Line.traceMap
    ((project c x).symm.trans ((congrArg (paths (dropped c)).line e).trans (project c y)))
  have ends (j) : Vertical.insert P j ≫ a = i ≫ c j :=
    ((paths c).line_end x j).trans (congrArg (· ≫ c j) hx)
  have same (j) : Vertical.insert P j ≫ a = Vertical.insert P j ≫ b :=
    (ends j).trans (((paths c).line_end y j).trans (congrArg (· ≫ c j) hy)).symm
  have k (j) : (vertical a b h).reindex (Vertical.insert P j) =
      (vertical b b rfl).reindex (Vertical.insert P j) := by
    rw [vertical_pre _ _ _ _ (congrArg (· ≫ drop) (same j)), vertical_pre _ _ _ _ rfl]
    have self {u v : P ⟶ V} (p : u = v) (q : u ≫ drop = v ≫ drop) :
        vertical u v q = vertical v v rfl := by subst u; rfl
    exact self (same j) _
  obtain ⟨H, v, l, r, f⟩ := parallel (i := i ≫ toUnit W) localComposition_lawful
    (vertical a b h) (vertical b b rfl) (fun _ _ => rfl) (fun _ _ => rfl) k
    ((vertical_finish a b h).trans (vertical_finish b b rfl).symm)
  refine encode (paths c) hx hy H v (l.trans (vertical_start a b h))
    (r.trans (vertical_start b b rfl)) ?_
  intro j
  rw [f, vertical_start, ends]

/-- Every strict section gives an inverse over the parameter. -/
theorem inverse_of_section {s : (paths (dropped c)).total ⟶ (paths c).total}
    (w : s ≫ (paths c).display = (paths (dropped c)).display)
    (r : s ≫ pathProjection c = 𝟙 _) :
    ∃ v : VerticalInverse (paths c).display (paths (dropped c)).display (pathProjection c),
      v.inv = s := by
  have u : (pathProjection c ≫ s) ≫ (paths c).display = (paths c).display := by
    rw [Category.assoc, w, projection_over]
  have e : (pathProjection c ≫ s) ≫ pathProjection c = 𝟙 _ ≫ pathProjection c := by
    rw [Category.assoc, r, Category.comp_id, Category.id_comp]
  obtain ⟨H, h, z, o⟩ := compare_paths c u (Category.id_comp _) e
  exact ⟨⟨projection_over c, s, w, H, h, z, o, Line.const (𝟙 _), fun _ _ => rfl, r.symm, rfl⟩, rfl⟩

theorem path_equivalence :
    ∃ v : VerticalInverse (paths c).display (paths (dropped c)).display (pathProjection c),
      v.inv ≫ pathProjection c = 𝟙 _ := by
  obtain ⟨s, w, r⟩ := section_exists c
  obtain ⟨v, e⟩ := inverse_of_section c w r
  exact ⟨v, by rw [e, r]⟩

end SquareKit.Cubical.SmoothModes.Mixed.PatchCode
