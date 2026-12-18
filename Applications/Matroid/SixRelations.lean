import Applications.Matroid.ShortPairing
import Applications.Matroid.ShortPlucker

/-! # Signed four-term relations on six labels -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.SixRelations
open Coefficients ShortNull
variable {K E : Type*} [Field K]

def minor3 (p : PluckerCoordinates K E 3) (i j k : E) := p ![i,j,k]

theorem first_swap (p : PluckerCoordinates K E 3) (i j k : E) :
    minor3 p j i k = -minor3 p i j k := by
  have h := p.swap ![i,j,k] 0 1 (by decide)
  rw [show ![i,j,k] ∘ ⇑(Equiv.swap (0 : Fin 3) 1) = ![j,i,k] by funext x; fin_cases x <;> rfl,
    field_epsilon,neg_one_mul] at h
  exact h

theorem rotate (p : PluckerCoordinates K E 3) (i j k : E) :
    minor3 p k i j = minor3 p i j k := by
  have h := p.swap ![i,j,k] 1 2 (by decide)
  rw [show ![i,j,k] ∘ ⇑(Equiv.swap (1 : Fin 3) 2) = ![i,k,j] by funext x; fin_cases x <;> rfl,
    field_epsilon,neg_one_mul] at h
  rw [first_swap p i k j,minor3,h,neg_neg]
  rfl

/-- All four contributions, with signs inherited from the tuple relation. -/
theorem four (P : PluckerCoordinates (ShortNull K) E 3) (hp : P.Strong)
    (a b c d i j : E) :
    let t := minor3 (P.map (forget K))
    Generated ((-t b c d * t a i j) ::ₘ (t a c d * t b i j) ::ₘ
      (-t a b d * t c i j) ::ₘ (t a b c * t d i j) ::ₘ 0) := by
  let x := ![a,b,c,d]
  let y := ![i,j]
  let p := P.map (forget K)
  have h : Generated (Finset.univ.val.map (p.relationTerms x y)) := by
    rw [show p.relationTerms x y = forget K ∘ P.relationTerms x y from
      funext (P.relationTerms_map _ x y),← Multiset.map_map]
    exact (Multiset.map_id (α := K) _).symm ▸ (show Generated (F := K) _ from hp x y)
  have he : p.relationTerms x y =
      ![-minor3 p b c d * minor3 p a i j,minor3 p a c d * minor3 p b i j,
        -minor3 p a b d * minor3 p c i j,minor3 p a b c * minor3 p d i j] := by
    funext u
    fin_cases u <;> simp only [PluckerCoordinates.relationTerms,field_epsilon]
    all_goals
      norm_num [Fin.val_zero,Fin.val_one]
      unfold minor3
      congr 2
    all_goals funext l; fin_cases l <;> rfl
  rw [he,show (Finset.univ : Finset (Fin 4)).val = 0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 0 by decide,
    Multiset.map_cons,Multiset.map_cons,Multiset.map_cons,Multiset.map_cons,
    Multiset.map_zero] at h
  exact h

end Applications.Matroid.SixRelations
