import Applications.Matroid.BoundedField
import Examples.MatroidSeparated

/-! # A sharp relation bound in every rank from three on -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidBounded
open Applications.Matroid Applications.Matroid.FieldPlucker Applications.Matroid.Coefficients
open MatroidSeparated Set

variable {r n : ℕ}

/-- Two disjoint blocks of size r. -/
def blocks (hr : 3 ≤ r) := (separated_system hr).glue

theorem through_rank (hr : 3 ≤ r) : (blocks hr).Bounded r := by
  apply (bounded_iff_threeTerm_gap _ hr).mpr
  refine ⟨(separated_system hr).threeTerm (fun a ↦ (system_strong r a).weak.2),?_⟩
  intro B D hb hd hlt
  obtain ⟨a,ha⟩ := ((separated_system hr).glue_isBase_iff _).mp hb
  obtain ⟨b,hb'⟩ := ((separated_system hr).glue_isBase_iff _).mp hd
  have he : b = a := by
    by_contra h
    exact hlt.ne (distance hb' ha h)
  subst b
  exact ((separated_system hr).basisPath_glue_iff (system_strong r a).exchange ha D).mpr hb'

def side (r : ℕ) (a : Bool) (i : Fin r) : Bool × Fin r := (a,i)

theorem side_supported (r : ℕ) (a : Bool) : system r a (side r a) ≠ 0 := by
  change minor (rows a) (fun i : Fin r ↦ (a,i)) ≠ 0
  rw [minor_identity]
  exact one_ne_zero

theorem supported (hr : 3 ≤ r) (a : Bool) : blocks hr (side r a) ≠ 0 := by
  unfold blocks
  rw [(separated_system hr).glue_eq (side_supported r a)]
  exact side_supported r a

/-- The first failed relation is explicit. Move the first label of the
false block to the front of the true block, leaving the other labels behind. -/
theorem next_failure (hr : 3 ≤ n+1) :
    let v := side (n+1) false
    let w := side (n+1) true
    let x : Fin (n+2) → Bool × Fin (n+1) := Fin.cons (v 0) w
    let y := v ∘ (0 : Fin (n+1)).succAbove
    (range x \ range y).ncard = n+2 ∧ ¬ NullFamily ((blocks hr).relationTerms x y) := by
  have hb := ((system _ false).isBase_range _).mpr (side_supported (n+1) false)
  have hd := ((system _ true).isBase_range _).mpr (side_supported (n+1) true)
  refine (through_rank hr).componentGap.failure (supported hr false) (supported hr true)
    (distance hd hb (by decide)) ?_ 0 ?_
  · intro path
    have h := ((separated_system hr).basisPath_glue_iff
      (system_strong _ false).exchange hb _).mp path
    exact (by decide : true ≠ false) (separated_system hr hd h (by simp))
  · rintro ⟨i,hi⟩
    exact (by decide : true ≠ false) (congrArg Prod.fst hi)

theorem triples : (blocks (by decide : 3 ≤ 3)).Bounded 3 ∧
    ¬ (blocks (by decide : 3 ≤ 3)).Bounded 4 := by
  refine ⟨through_rank _,fun h ↦ ?_⟩
  have hf := next_failure (n := 2) (by decide)
  exact hf.2 (h _ _ hf.1.le)

end Examples.MatroidBounded
