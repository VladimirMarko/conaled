import Applications.Matroid.Coefficients

/-! # Ordinary closure of short null sums on an idyll

Keep the same group with zero and generate the null ideal by sums with
at most three nonzero terms. No cancellation across null sums is used.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients

def ShortNull (F : Type*) := F

namespace ShortNull
variable {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Band F]

instance : CommGroupWithZero (ShortNull F) := inferInstanceAs (CommGroupWithZero F)

/-- Short sums already include zero padding and all scalar multiples.
Only closure under addition remains. -/
inductive Generated : Multiset F → Prop
  | short {s} : IsNull s → nonzeroCount s ≤ 3 → Generated s
  | add {s t} : Generated s → Generated t → Generated (s + t)

instance : NullRelation (ShortNull F) := ⟨Generated (F := F)⟩

namespace Generated

theorem sound {s : Multiset F} (h : Generated s) : IsNull s := by
  induction h with
  | short h _ => exact h
  | add _ _ ih jh => exact Band.add ih jh

private theorem erase_zero [DecidableEq F] {s : Multiset F} (h : Generated s) (hz : 0 ∈ s) :
    Generated (s.erase 0) := by
  induction h with
  | @short s h hn =>
    rw [← Multiset.cons_erase hz,null_zero_cons] at h
    rw [← Multiset.cons_erase hz,nonzeroCount_cons] at hn
    exact short h (by simpa using hn)
  | @add s t h k ih jh =>
    rcases Multiset.mem_add.mp hz with hs | ht
    · rw [Multiset.erase_add_left_pos t hs]
      exact add (ih hs) k
    rw [Multiset.erase_add_right_pos s ht]
    exact add h (jh ht)

theorem zero_cons (s : Multiset F) : Generated (0 ::ₘ s) ↔ Generated s := by
  classical
  constructor
  · intro h
    simpa using h.erase_zero (by simp)
  intro h
  simpa using add (short (null_zero (F := F)) (by simp)) h

theorem scale (a : F) {s : Multiset F} (h : Generated s) :
    Generated (s.map (a * ·)) := by
  induction h with
  | @short s h hn =>
    apply short (Band.scale a h)
    by_cases ha : a = 0
    · simp only [ha,zero_mul,nonzeroCount_zero_map,Nat.zero_le]
    rwa [nonzeroCount_map _ (fun x ↦ by simp [ha])]
  | add _ _ ih jh => rw [Multiset.map_add]; exact add ih jh

omit [Band F] in
/-- A nonempty sum built by addition has a nonempty short null subsum. -/
theorem subsum {s : Multiset F} (h : Generated s) (hs : s ≠ 0) :
    ∃ t ≤ s, t ≠ 0 ∧ IsNull t ∧ nonzeroCount t ≤ 3 := by
  induction h with
  | short h hn => exact ⟨_,le_rfl,hs,h,hn⟩
  | @add s t _ _ ih jh =>
    by_cases he : s = 0
    · subst s
      simp only [zero_add] at hs ⊢
      exact jh hs
    obtain ⟨u,hu,h⟩ := ih he
    exact ⟨_,hu.trans (Multiset.le_add_right s t),h⟩

end Generated

private theorem partner (a : F) : ∃! b, Generated (a ::ₘ b ::ₘ 0) := by
  classical
  obtain ⟨b,hb,h⟩ := Band.unique_partner a
  refine ⟨b,Generated.short hb ?_,fun c hc ↦ h c hc.sound⟩
  simp only [nonzeroCount_cons,nonzeroCount_zero]
  split_ifs <;> decide

instance : Band (ShortNull F) where
  empty := Generated.short (s := (0 : Multiset F)) null_empty (by simp)
  zero_cons := Generated.zero_cons (F := F)
  add := Generated.add (F := F)
  scale := Generated.scale (F := F)
  unique_partner := partner (F := F)

instance : Tract (ShortNull F) := tractOfBand _

/-- The identity on elements preserves every generated sum. -/
def forget (F : Type*) [CommGroupWithZero F] [NullRelation F] [Band F] :
    Hom (ShortNull F) F where
  toMonoidWithZeroHom := MonoidWithZeroHom.id F
  map_null {s} h := (Multiset.map_id (α := F) s).symm ▸ Generated.sound (F := F) h

/-- The ordinary closure reflects and preserves short relations exactly. -/
theorem short_iff (s : Multiset (ShortNull F)) (h : nonzeroCount s ≤ 3) :
    IsNull s ↔ IsNull (s.map (forget F)) := by
  refine ⟨(forget F).map_null,fun hs ↦ Generated.short (F := F) ?_ h⟩
  exact (Multiset.map_id (α := F) s) ▸ hs

variable [CommMonoidWithZero G] [NullRelation G] [Band G]

/-- Preservation of relations with at most three nonzero terms. -/
def Preserves (f : F →*₀ G) : Prop :=
  ∀ s : Multiset F, IsNull s → nonzeroCount s ≤ 3 → IsNull (s.map f)

omit [Band F] in
theorem map_generated (f : F →*₀ G) (hf : Preserves f) {s : Multiset F}
    (h : Generated s) : IsNull (s.map f) := by
  induction h with
  | short h hn => exact hf _ h hn
  | add _ _ ih jh => rw [Multiset.map_add]; exact Band.add ih jh

/-- Full coefficient maps from the short-generated idyll are precisely
multiplicative maps preserving the original short relations. -/
def homEquiv : Hom (ShortNull F) G ≃ {f : F →*₀ G // Preserves f} where
  toFun f := ⟨f.toMonoidWithZeroHom, fun _ h hn ↦ f.map_null (Generated.short h hn)⟩
  invFun f := { toMonoidWithZeroHom := f.val, map_null := map_generated f.val f.property }
  left_inv _ := rfl
  right_inv _ := rfl

end ShortNull
end Applications.Matroid.Coefficients
