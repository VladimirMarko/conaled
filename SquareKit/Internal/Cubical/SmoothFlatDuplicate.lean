import SquareKit.Internal.Cubical.SmoothEquivParameter
import SquareKit.Internal.Cubical.SmoothInverseChange
import SquareKit.Internal.Cubical.SmoothDescendedTriangle

/-! Duplicate and the two recoveries of the counit on a Flat display. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory IndexedTree Presheaf Points StageFilling
universe u
variable {A K : Context.{u}} (p : A ⟶ K)

abbrev duplicate := unitAction p

theorem duplicate_over : duplicate p ≫ display (projectionMap p) = projectionMap p :=
  (action_over _).trans (Category.comp_id _)

theorem duplicate_box :
    includeLeaf (delta p) ≫ duplicate p =
      raw.map (includeLeaf (delta p)) ≫ box (projectionMap p) :=
  mapTrees_leaf _

variable {p} {F : Composition (delta p)} (hF : F.Lawful)

abbrev outer := imageOps (lawful (imageOps hF).lawful)

variable (p)

def etaEnds : Bool → (raw.obj (image p) ⟶ space (projectionMap p)) :=
  Bool.rec (eval (image p) ≫ duplicate p) (box (projectionMap p))

theorem etaMotive : Vertical.Along (display (projectionMap p))
    (raw.map (projectionMap p)) (etaEnds p) := by
  constructor
  intro i
  cases i
  · change (eval (image p) ≫ duplicate p) ≫ display (projectionMap p) = _
    erw [Category.assoc, duplicate_over, eval_over]
  · exact leaf_over _

theorem reflexivity :
    ∃ z : δ A ⟶ (etaMotive p).total, z ≫ (etaMotive p).display = delta (j p) ∧
      (etaMotive p).line z = Line.const (delta (j p) ≫ box (projectionMap p)) := by
  apply Vertical.Along.line_exists
  · intro X I s r
    exact congrArg (fun f => atLabel f s)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (leaf_over (raw.map (projectionMap p)))))
  · intro i
    cases i
    · exact (duplicate_box p).symm.trans
        ((congrArg (· ≫ duplicate p) (raw_eval (includeLeaf (delta p))).symm).trans
          (Category.assoc _ _ _))
    · rfl

variable {p}

theorem idempotence (H : Line (raw.obj (image p)) (space (projectionMap p)))
    (h : H.Above (display (projectionMap p)) (Line.const (raw.map (projectionMap p))))
    (s : H.atEnd false = eval (image p) ≫ duplicate p)
    (t : H.atEnd true = box (projectionMap p)) :
    ∃ v : VerticalInverse (display (projectionMap p)) (projectionMap p) (exit (imageOps hF)),
      v.inv = duplicate p ∧ v.left.reindex (box (projectionMap p)) = H ∧
      v.right.reindex (includeLeaf (delta p)) = Line.const (includeLeaf (delta p)) := by
  obtain ⟨R, hr, r₀, r₁, r⟩ := left_triangle hF
  have a : (exit (imageOps hF) ≫ duplicate p) ≫ display (projectionMap p) =
      display (projectionMap p) := by
    erw [Category.assoc, duplicate_over, exit_over]
  obtain ⟨L, hl, l₀, l₁, l⟩ := LocalLifting.line (LocalLifting.leaf (raw.map (projectionMap p))) (outer hF).patch
    (outer hF).lawful a (Category.id_comp _)
    H (by erw [leaf_over]; exact h)
    (by erw [← Category.assoc, exit_box]; exact s) (t.trans (Category.comp_id _).symm)
  exact ⟨⟨exit_over _, duplicate p, duplicate_over p, L, hl, l₀, l₁, R, hr, r₀, r₁⟩, rfl, l, r⟩

/-- The function classified by the equivalence term is the outer counit.
The first recovery restricts to the specified dependent section. -/
theorem equivalence (t : δ (V p) ⟶ (etaMotive p).total)
    (ht : t ≫ (etaMotive p).display = 𝟙 _) :
    ∃ (v : VerticalInverse (display (projectionMap p)) (projectionMap p) (exit (imageOps hF)))
      (z : δ K ⟶ EquivalenceSpace.total (display (projectionMap p)) (projectionMap p)),
      EquivalenceSpace.Represents (display (projectionMap p)) (projectionMap p) (𝟙 _) z
        (display (projectionMap p)) (projectionMap p) (exit (imageOps hF)) (𝟙 _) (𝟙 _) ∧
      v.inv = duplicate p ∧ v.left.reindex (box (projectionMap p)) = (etaMotive p).line t ∧
      v.right.reindex (includeLeaf (delta p)) = Line.const (includeLeaf (delta p)) := by
  have h : ((etaMotive p).line t).Above (display (projectionMap p))
      (Line.const (t ≫ (etaMotive p).display ≫ raw.map (projectionMap p))) :=
    (etaMotive p).line_above t
  have k (i) := (etaMotive p).line_end t i
  erw [← Category.assoc, ht, Category.id_comp] at h
  have l (i) : ((etaMotive p).line t).atEnd i = etaEnds p i := by
    erw [k, ht, Category.id_comp]
  obtain ⟨v, i, a, r⟩ := idempotence hF _ h (l false) (l true)
  obtain ⟨z, hz⟩ := EquivalenceSpace.represents v (imageOps hF).lawful (outer hF).lawful
  exact ⟨v, z, hz, i, a, r⟩

end SquareKit.Cubical.SmoothModes.Flat
