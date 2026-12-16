import Applications.Matroid.MaskedProjection

/-! # Splitting coordinate bases along a projection -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set Module Function
open scoped symmDiff
variable {k E : Type*} [Field k] {R : Submodule k (E → k)} {S T : Set E}

theorem injective_read_iff :
    Injective (readCoordinates R S) ↔ ∀ x ∈ R, (∀ i ∈ S, x i = 0) → x = 0 := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  exact ⟨fun h x hx hz ↦ congrArg Subtype.val (h ⟨x,hx⟩ (funext fun i ↦ hz i i.property)),
    fun h x hx ↦ Subtype.ext (h x.val x.property fun i hi ↦ congrFun hx ⟨i,hi⟩)⟩

theorem read_subset_of_support (h : Surjective (readCoordinates R T))
    (hs : ∀ x ∈ R, support x ⊆ S) : T ⊆ S := by
  obtain ⟨x,hx⟩ := h 1
  intro i hi
  exact hs x.val x.property (show x.val i ≠ 0 by
    have he : x.val i = 1 := congrFun hx ⟨i,hi⟩
    rw [he]; exact one_ne_zero)

local notation "P" => eraseCoordinates k S
local notation "K" => R ⊓ LinearMap.ker P
local notation "B" => R.map P

theorem injective_read_inside (h : Injective (readCoordinates R (S ∆ T))) :
    Injective (readCoordinates K (S \ T)) := by
  rw [injective_read_iff] at h ⊢
  intro x hx hz
  apply h x hx.1
  rintro i (hi|hi)
  · exact hz i hi
  exact notMem_support.mp fun hn ↦ hi.2 ((mem_ker_eraseCoordinates S).mp hx.2 hn)

private theorem injective_read_outside (h : Injective (readCoordinates R (S ∆ T)))
    (ha : Surjective (readCoordinates K (S \ T))) :
    Injective (readCoordinates B (T \ S)) := by
  rw [injective_read_iff] at h ⊢
  rintro _ ⟨x,hx,rfl⟩ hz
  obtain ⟨y,hy⟩ := ha (fun i ↦ x i)
  have he : x - y.val = 0 := by
    apply h _ (R.sub_mem hx y.property.1)
    rintro i (hi|hi)
    · exact sub_eq_zero.mpr (congrFun hy ⟨i,hi⟩).symm
    have hxz : x i = 0 := by simpa [eraseCoordinates,hi.2] using hz i hi
    have hyz : y.val i = 0 := notMem_support.mp fun hn ↦
      hi.2 ((mem_ker_eraseCoordinates S).mp y.property.2 hn)
    simp [hxz,hyz]
  rw [sub_eq_zero.mp he]
  exact y.property.2

private theorem injective_read_union (ha : Injective (readCoordinates K (S \ T)))
    (hb : Injective (readCoordinates B (T \ S))) : Injective (readCoordinates R (S ∆ T)) := by
  rw [injective_read_iff] at ha hb ⊢
  intro x hx hz
  have he : P x = 0 := by
    apply hb _ ⟨x,hx,rfl⟩
    intro i hi
    simpa [eraseCoordinates,hi.2] using hz i (Or.inr hi)
  exact ha x ⟨hx,he⟩ fun i hi ↦ hz i (Or.inl hi)

theorem ncard_of_bijective_read [Finite S] (h : Bijective (readCoordinates R S)) :
    S.ncard = finrank k R := by
  let := Fintype.ofFinite S
  have hd := (LinearEquiv.ofBijective _ h).finrank_eq
  rwa [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,eq_comm] at hd

/-- Coordinate bases using the fewest labels in S split into independent
coordinate bases of the kernel and projected space. -/
theorem bijective_read_split [Finite E] :
    (Bijective (readCoordinates R (S ∆ T)) ∧ (S \ T).ncard = finrank k ↥(K)) ↔
    Bijective (readCoordinates K (S \ T)) ∧
    Bijective (readCoordinates B (T \ S)) := by
  have hd := finrank_map_add_inf_ker R (eraseCoordinates k S)
  have he : (S ∆ T).ncard = (S \ T).ncard + (T \ S).ncard :=
    ncard_union_eq (by rw [disjoint_left]; grind)
  constructor
  · rintro ⟨h,hs⟩
    have ha := bijective_of_read _ _ hs (injective_read_inside h.1)
    have := ncard_of_bijective_read h
    exact ⟨ha,bijective_of_read _ _ (by omega) (injective_read_outside h.1 ha.2)⟩
  rintro ⟨ha,hb⟩
  have hx := ncard_of_bijective_read ha
  have hy := ncard_of_bijective_read hb
  exact ⟨bijective_of_read _ _ (by omega) (injective_read_union ha.1 hb.1),hx⟩

end Applications.Matroid.FieldPlucker
