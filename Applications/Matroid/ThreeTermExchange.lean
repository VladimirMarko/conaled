import Applications.Matroid.GrassmannPlucker
import Applications.Matroid.LocalBasisExchange

/-! # Three-term exchange within basis components over tracts -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PluckerCoordinates
open Set Coefficients
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r : ℕ} {p : PluckerCoordinates F E r}

theorem IsBase.finite {B : Set E} (hb : p.IsBase B) : B.Finite := by
  obtain ⟨x,rfl,_⟩ := hb
  exact finite_range x

/-- The relation exchanging a specified label has one more label outside
the short tuple than the target basis has outside the source. -/
theorem exchange_index_size {n : ℕ} {v w : Fin (n+1) → E}
    (hv : Function.Injective v) (i : Fin (n+1)) (hi : v i ∉ range w) :
    (range (Fin.cons (v i) w) \ range (v ∘ i.succAbove)).ncard =
      (range w \ range v).ncard + 1 := by
  rw [Fin.range_cons, range_delete hv]
  have he : insert (v i) (range w) \ (range v \ {v i}) =
      insert (v i) (range w \ range v) := by
    ext
    simp only [mem_insert_iff,mem_sdiff,mem_singleton_iff]
    grind
  rw [he,ncard_insert_of_notMem (fun h ↦ hi h.1) (finite_range w).sdiff]

/-- The relation exchanging a specified label between bases at distance
two has exactly three labels outside the shorter tuple. -/
theorem ThreeTerm.localExchange (hp : p.ThreeTerm) : LocalExchange p.IsBase := by
  cases r with
  | zero =>
    rintro _ _ ⟨x,rfl,_⟩ _ _ _ _ ⟨⟨i,_⟩,_⟩
    exact Fin.elim0 i
  | succ n =>
    rintro _ _ ⟨v,rfl,hv⟩ ⟨w,rfl,hw⟩ _ hd _ ⟨⟨i,rfl⟩,hi⟩
    apply p.exchange_of_null hv hw i hi
    apply hp
    rw [exchange_index_size (p.injective_of_ne_zero hv) i hi,hd]

theorem ThreeTerm.basisPath (hp : p.ThreeTerm) {B D : Set E}
    (hb : p.IsBase B) (hd : p.IsBase D) (hle : (D \ B).ncard ≤ 2) :
    BasisPath p.IsBase B D :=
  hp.localExchange.path_of_sdiff_le_two hb hd hb.finite hd.finite
    (hb.ncard.trans hd.ncard.symm) hle

theorem weak_iff_threeTerm_basisPath (p : PluckerCoordinates F E r) :
    p.Weak ↔ p.ThreeTerm ∧ ∀ B D, p.IsBase B → p.IsBase D → BasisPath p.IsBase B D :=
  ⟨fun hp ↦ ⟨hp.2,fun _ _ hb hd ↦ BasisPath.of_exchange hp.1 hb hd hb.finite⟩,
    fun ⟨hp,h⟩ ↦ ⟨fun B D hb hd ↦ hp.localExchange.exchange (h B D hb hd), hp⟩⟩

theorem ThreeTerm.weak_of_rank_le_two (hp : p.ThreeTerm) (hr : r ≤ 2) : p.Weak :=
  (weak_iff_threeTerm_basisPath p).mpr ⟨hp,fun _ _ hb hd ↦
    hp.basisPath hb hd ((ncard_le_ncard sdiff_subset hd.finite).trans (hd.ncard.trans_le hr))⟩

end Applications.Matroid.PluckerCoordinates
