module

public import Applications.Matroid.SubsetOrder

/-! # Correctness of subset order search -/
@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.SubsetOrder
variable {E : Type*} {n : ℕ} (p : E ≃ Fin n) (step : List E → ℕ → ℕ)

structure Law : Prop where
  perm : ∀ {xs ys}, xs.Perm ys → ∀ a, step xs a = step ys a
  mono : ∀ xs a b, a ≤ b → step xs a ≤ step xs b

structure Optimal (xs : List E) (r : Entry E) : Prop where
  perm : r.order.Perm xs
  exact_value : r.value = score step r.order
  least : ∀ ys, ys.Perm xs → r.value ≤ score step ys

theorem fold_spec (a : Entry E) (xs : List (Entry E)) :
    let b := xs.foldl prefer a
    b ∈ a :: xs ∧ ∀ z ∈ a :: xs, b.value ≤ z.value := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨hm,hl⟩ := ih (prefer a x)
    have he := hl _ List.mem_cons_self
    constructor
    · rcases List.mem_cons.mp hm with h|h
      · rw [h]; unfold prefer; split <;> simp
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact he.trans (by unfold prefer; split <;> omega)
    rcases List.mem_cons.mp hz with rfl|hz
    · exact he.trans (by unfold prefer; split <;> omega)
    exact hl _ (List.mem_cons_of_mem _ hz)

theorem cons_erase {m : ℕ} {x : E} (hx : x ∈ members p m) :
    (x :: members p (erase p m x)).Perm (members p m) := by
  have hd := List.nodup_cons.mpr ⟨show x ∉ members p (erase p m x) by simp [mem_erase],nodup p _⟩
  apply (List.perm_ext_iff_of_nodup hd (nodup p _)).mpr
  intro y
  rw [List.mem_cons,mem_erase]
  by_cases h : y = x
  · simp [h,hx]
  simp [h]

/-- Factor the desired step into a shared subset charge and one
charge on the chosen head and remaining set. -/
structure Charges (extra : Extra E) (total : List E → ℕ → ℕ) : Prop where
  common : Law step
  each : ∀ x, Law (extra x)
  combine : ∀ x xs t, total (x :: xs) t = step (x :: xs) (extra x xs t)

variable {step} {extra : Extra E} {total : List E → ℕ → ℕ}

theorem Law.charges (law : Law step) : Charges step free step :=
  ⟨law,fun _ ↦ ⟨fun _ _ ↦ rfl,fun _ _ _ h ↦ h⟩,fun _ _ _ ↦ rfl⟩

theorem charged_row (law : Charges step extra total) (t : Array (Entry E)) (m : ℕ)
    (ih : ∀ j < m, Optimal total (members p j) (t.getD j empty)) :
    Optimal total (members p m) (row p step t m extra) := by
  unfold row
  cases he : members p m with
  | nil =>
    refine ⟨.refl _,rfl,fun _ _ ↦ Nat.zero_le _⟩
  | cons x xs =>
    let f := fun y ↦ candidate p t m y extra
    let best := (xs.map f).foldl prefer (f x)
    obtain ⟨hm,hl⟩ := fold_spec (f x) (xs.map f)
    have hb : best ∈ (members p m).map f := by rw [he,List.map_cons]; exact hm
    obtain ⟨y,hy,hyb⟩ := List.mem_map.mp hb
    have h := ih _ (erase_lt p hy)
    have hd : best.order.Perm (x :: xs) := by
      rw [← hyb,← he]
      exact (h.perm.cons y).trans (cons_erase p hy)
    change Optimal total (x :: xs) ⟨step (x :: xs) best.value,best.order⟩
    refine ⟨hd,?_,?_⟩
    · change step _ best.value = score _ best.order
      rw [← law.common.perm hd,← hyb]
      simp only [f,candidate,score,law.combine,h.exact_value]
    rintro (_|⟨z,zs⟩) hp
    · simp at hp
    have hz : z ∈ members p m := by rw [he]; exact hp.mem_iff.mp List.mem_cons_self
    have hs := ih _ (erase_lt p hz)
    have hz' : f z ∈ f x :: xs.map f := by
      rw [← List.map_cons,← he]
      exact List.mem_map_of_mem hz
    have ht : zs.Perm (members p (erase p m z)) := by
      rw [← he] at hp
      exact (hp.trans (cons_erase p hz).symm).cons_inv
    rw [score,law.combine,law.common.perm hp]
    apply law.common.mono
    refine (hl _ hz').trans ?_
    simp only [f,candidate]
    rw [(law.each z).perm (hs.perm.trans ht.symm)]
    exact (law.each z).mono _ _ _ (hs.least _ ht)

theorem row_optimal (law : Law step) (t : Array (Entry E)) (m : ℕ)
    (ih : ∀ j < m, Optimal step (members p j) (t.getD j empty)) :
    Optimal step (members p m) (row p step t m) :=
  charged_row p law.charges t m ih

end Applications.Matroid.SubsetOrder
