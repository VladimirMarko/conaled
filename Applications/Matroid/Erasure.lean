import Applications.Matroid.ComputedDual

/-! # Reconstructing codewords from unerased symbols -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.ColumnReduction.Erasure
open FieldPlucker Function Set

variable {k E : Type*} [Field k] {r n : ℕ} (C : Submodule k (E → k))
  (xs : List E) (y : E → k)

/-- All codewords that agree with the observations off the erasure list. -/
def completions : Set (E → k) := {x | x ∈ C ∧ ∀ e ∉ xs, x e = y e}

theorem mem_iff_sub {x : E → k} (hx : x ∈ completions C xs y) (z : E → k) :
    z ∈ completions C xs y ↔ z - x ∈ shorten C (labels xs) := by
  constructor
  · intro hz
    refine ⟨C.sub_mem hz.1 hx.1,?_⟩
    intro e he
    by_contra hn
    exact he (sub_eq_zero.mpr ((hz.2 e hn).trans (hx.2 e hn).symm))
  intro h
  refine ⟨sub_add_cancel z x ▸ C.add_mem h.1 hx.1,?_⟩
  intro e he
  exact (sub_eq_zero.mp (notMem_support.mp (mt (@h.2 e) he))).trans (hx.2 e he)

/-- Translation by one completion identifies the entire fiber. -/
def translate {x : E → k} (hx : x ∈ completions C xs y) :
    shorten C (labels xs) ≃ completions C xs y where
  toFun a := ⟨a.val + x,(mem_iff_sub C xs y hx _).mpr (by simp)⟩
  invFun z := ⟨z.val - x,(mem_iff_sub C xs y hx _).mp z.property⟩
  left_inv _ := Subtype.ext (add_sub_cancel_right _ _)
  right_inv _ := Subtype.ext (sub_add_cancel _ _)

variable [DecidableEq k] [DecidableEq E] [Fintype E] (p : E ≃ Fin n) (v : E → Fin r → k)

theorem dimension :
    Module.finrank k (shorten (dependencySpace v) (labels xs)) = (freeLabels p v xs).length := by
  rw [← computedDual_shorten p v xs,rowSpace_finrank _ (computedDual_full p v xs)]

theorem card_completions {x : E → k} (hx : x ∈ completions (dependencySpace v) xs y) :
    Nat.card (completions (dependencySpace v) xs y) =
      Nat.card k ^ (freeLabels p v xs).length := by
  rw [← Nat.card_congr (translate _ _ _ hx),Module.natCard_eq_pow_finrank (K := k),dimension xs p v]

def known (e : E) : k := if e ∈ xs then 0 else y e

omit [DecidableEq k] [Fintype E] in
theorem known_eq : known xs y = eraseCoordinates k (labels xs) y := by
  funext e
  by_cases he : e ∈ xs <;> simp [known,eraseCoordinates,he]

def target : Fin r → k := -columnMap v (known xs y)

omit [DecidableEq k] in
theorem span_of_completion {x : E → k} (hx : x ∈ completions (dependencySpace v) xs y) :
    target xs y v ∈ Submodule.span k (v '' labels xs) := by
  have he : target xs y v = ∑ e, (x e - known xs y e) • v e := by
    have h : columnMap v x = 0 := hx.1
    rw [target,← zero_sub (columnMap v _),← h,← map_sub]
    funext i
    change ∑ e, v e i * (x e - known xs y e) = _
    simp [Finset.sum_apply,mul_comm]
  rw [he]
  apply Submodule.sum_mem
  intro e _
  by_cases h : e ∈ xs
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem v (show e ∈ labels xs from h)))
  simp [known,h,hx.2 e h]

theorem complete (h : target xs y v ∈ Submodule.span k (v '' labels xs)) :
    known xs y + coordinates p v xs (target xs y v) ∈ completions (dependencySpace v) xs y := by
  obtain ⟨he,hs⟩ := coordinates_spec p v xs h
  constructor
  · change columnMap v _ = 0
    rw [map_add,he,target,add_neg_cancel]
  intro e hn
  have ht := hs.trans (orderedBasis_span v xs).1
  have hz := notMem_support.mp (mt (@ht e) hn)
  simp [known,hz,hn]

omit [DecidableEq E] [DecidableEq k] in
theorem unique_iff {x : E → k} (hx : x ∈ completions (dependencySpace v) xs y) :
    (∀ z ∈ completions (dependencySpace v) xs y, z = x) ↔ LinearIndepOn k v (labels xs) := by
  rw [linearIndepOn_iff_dependency]
  constructor
  · intro h a ha hs
    have hz := h (a + x) ((mem_iff_sub _ _ _ hx _).mpr
      (by rw [add_sub_cancel_right]; exact ⟨ha,hs⟩))
    exact add_right_cancel (hz.trans (zero_add x).symm)
  intro h z hz
  have hd := (mem_iff_sub _ _ _ hx z).mp hz
  exact sub_eq_zero.mp (h _ hd.1 hd.2)

/-- In case of ambiguity keep two distinct witnesses. -/
inductive Result (W : Type*) where
  | impossible
  | unique (x : W)
  | ambiguous (x z : W)

def Result.Correct {W : Type*} (S : Set W) : Result W → Prop
  | .impossible => ∀ x, x ∉ S
  | .unique x => x ∈ S ∧ ∀ z ∈ S, z = x
  | .ambiguous x z => x ∈ S ∧ z ∈ S ∧ x ≠ z

/-- Store the scan once. Only one additional column needs reduction to
exhibit ambiguity, irrespective of the number of free variables. -/
def decode : Result (E → k) :=
  let s := recover p v xs
  let a := s.run (target xs y v)
  if a.residual.get = 0 then
    let x := known xs y + a.read p
    let pivots := s.pivots.map Prod.fst
    match xs.find? (fun e ↦ decide (e ∉ pivots)) with
    | none => .unique x
    | some e =>
      let b := s.run (v e)
      .ambiguous x (Pi.single e 1 - b.read p + x)
  else .impossible

theorem decode_correct :
    (decode xs y p v).Correct (completions (dependencySpace v) xs y) := by
  unfold decode
  dsimp only
  split
  · rename_i h
    have hx := complete xs y p v ((recover_kernel p v xs _).mp h)
    split
    · rename_i hn
      refine ⟨hx,(unique_iff xs y v hx).mpr ((orderedBasis_indep v xs).mono ?_)⟩
      intro e he
      rw [mem_labels,← recover_pivots p v xs,List.mem_reverse]
      simpa using List.find?_eq_none.mp hn e he
    rename_i e he
    have hm := List.mem_of_find?_eq_some he
    have hn : e ∉ orderedBasis v xs := by
      rw [← recover_pivots p v xs,List.mem_reverse]
      simpa using List.find?_some he
    refine ⟨hx,(mem_iff_sub _ _ _ hx _).mpr ?_,?_⟩
    · unfold coordinates
      rw [add_sub_cancel_right]
      exact fundamental_mem p v xs hm
    have hs := (coordinates_spec p v xs (Submodule.subset_span
      (mem_image_of_mem v (show e ∈ labels xs from hm)))).2
    have hz := notMem_support.mp (mt (@hs e) hn)
    intro eq
    have heq : Pi.single e 1 - coordinates p v xs (v e) = 0 :=
      add_right_cancel (eq.symm.trans (zero_add _).symm)
    simpa [hz] using congrFun heq e
  rename_i hn
  exact fun _ hx ↦ hn ((recover_kernel p v xs _).mpr (span_of_completion xs y v hx))

theorem decode_generator (ys : List E) (hy : ∀ e, e ∈ ys) :
    (decode xs y p (readDual p (computedDual p v ys))).Correct (completions (rowSpace v) xs y) := by
  rw [← computedDual_check p v ys hy]
  exact decode_correct _ _ _ _

/-- Even the chosen witnesses ignore the supplied values at erased positions. -/
theorem decode_congr {z : E → k} (h : ∀ e ∉ xs, y e = z e) :
    decode xs y p v = decode xs z p v := by
  have he : known xs y = known xs z := by
    funext e
    by_cases he : e ∈ xs <;> simp [known,he,h]
  simp only [decode,target,he]
  rfl

theorem consistent_iff :
    (completions (dependencySpace v) xs y).Nonempty ↔
      ((recover p v xs).run (target xs y v)).residual.get = 0 := by
  rw [recover_kernel]
  exact ⟨fun ⟨_,hx⟩ ↦ span_of_completion xs y v hx,fun h ↦ ⟨_,complete xs y p v h⟩⟩

end Applications.Matroid.ColumnReduction.Erasure
