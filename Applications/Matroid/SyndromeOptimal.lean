import Applications.Matroid.SyndromePaths

/-! # Global optimality of the binary decoder -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.SyndromeDecoder
open Set Function ColumnReduction FieldPlucker
variable {E : Type*} [Fintype E] {n r : ℕ} (p : E ≃ Fin n) (v : E → Fin r → Bit)
  (cost : E → Bit → ℤ)

structure Invariant (xs : List E) (table : List (Node E r)) : Prop where
  sound : Sound v cost xs table
  dominates : Dominates v cost xs table
  unique : (table.map Node.syndrome).Nodup

theorem start : Invariant v cost [] [initial] := by
  constructor
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    refine ⟨0,Submodule.zero_mem _,?_⟩
    simp [Records,contribution,initial,price,funext_iff,Vector.get]
  · intro w _
    refine ⟨initial,List.mem_singleton_self _,?_⟩
    simp [contribution,initial,price,funext_iff,Vector.get]
    exact fun i ↦ (congrFun (map_zero (columnMap v)) i).symm
  exact List.nodup_singleton _

variable {xs es : List E} {e : E} {table : List (Node E r)}

omit [Fintype E] in
theorem next_cut (hd : (e :: es).Nodup) (hc : labels (e :: es) = (labels xs)ᶜ) :
    e ∉ xs ∧ labels es = (labels (e :: xs))ᶜ := by
  have he : e ∈ labels (e :: es) := List.mem_cons_self
  rw [hc] at he
  refine ⟨he,?_⟩
  rw [labels_cons] at hc ⊢
  have hn := (List.nodup_cons.mp hd).1
  ext j
  by_cases hj : j = e
  · simp [hj,hn]
  simpa [hj] using Set.ext_iff.mp hc j

theorem advance_all (hd : es.Nodup) (hc : labels es = (labels xs)ᶜ)
    (h : Invariant v cost xs table) :
    Invariant v cost (es.reverse ++ xs) ((prepare p v es).foldl (step cost) table) := by
  induction es generalizing xs table with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨he,ht⟩ := next_cut hd hc
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,prepare,List.foldl_cons]
    exact ih (List.nodup_cons.mp hd).2 ht
      ⟨sound_step p v cost he ht h.sound,dominates_step p v cost he ht h.dominates,winners_nodup _⟩

theorem run_invariant (hd : es.Nodup) (hc : ∀ e, e ∈ es) :
    Invariant v cost es.reverse (run cost (prepare p v es)) := by
  have h : labels es = (labels ([] : List E))ᶜ := by ext; simp [hc]
  simpa only [List.append_nil,run] using advance_all p v cost hd h (start v cost)

omit [Fintype E] in
theorem backtrack_get (w : E → Bit) (x : E) (hx : x ∈ xs) :
    (backtrack p (xs.map (fun e ↦ (e,w e)))).get (p x) = w x := by
  suffices ∀ u : Vector Bit n, (xs.foldl (fun a e ↦ a.set (p e).val (w e) (p e).isLt) u).get
      (p x) = w x by simpa [backtrack,List.foldl_map] using this (Vector.replicate n 0)
  suffices ∀ u : Vector Bit n, x ∈ xs ∨ u.get (p x) = w x →
      (xs.foldl (fun a e ↦ a.set (p e).val (w e) (p e).isLt) u).get (p x) = w x from
    fun u ↦ this u (Or.inl hx)
  clear hx
  induction xs with
  | nil => simp
  | cons e xs ih =>
    intro u hu
    rw [List.foldl_cons]
    apply ih
    by_cases h : x = e
    · subst e; right; exact Vector.getElem_set_self _
    simp only [List.mem_cons,h,false_or] at hu
    exact hu.imp_right fun he ↦ by
      exact (Vector.getElem_set_ne _ (p x).isLt (fun h' ↦ h (p.injective (Fin.ext h'.symm)))).trans he

theorem price_full (hd : xs.Nodup) (hc : ∀ e, e ∈ xs) (w : E → Bit) :
    price cost xs w = ∑ e, cost e (w e) := by
  classical
  rw [price,← List.sum_toFinset _ hd,show xs.toFinset = Finset.univ by ext; simp [hc]]

theorem final_table (hc : ∀ e, e ∈ xs) (h : Invariant v cost xs table) :
    ∃ x, table = [x] ∧ ∃ w ∈ dependencySpace v, Records v cost xs w x ∧
      ∀ u ∈ dependencySpace v, x.score ≤ price cost xs u := by
  have he (w : E → Bit) (hw : w ∈ dependencySpace v) :
      contribution v (labels xs) w = 0 := by
    rw [contribution,show labels xs = univ by ext; simp [hc],indicator_univ]
    exact hw
  have hz (x : Node E r) (hx : x ∈ table) : x.syndrome.get = 0 := by
    obtain ⟨w,hw,hx⟩ := h.sound _ hx
    exact hx.1.trans (he w hw)
  have hu (x y : Node E r) (hx : x ∈ table) (hy : y ∈ table) : x = y :=
    List.inj_on_of_nodup_map h.unique hx hy (Vector.ext fun j hj ↦
      congrFun ((hz x hx).trans (hz y hy).symm) ⟨j,hj⟩)
  obtain ⟨x,hx,_⟩ := h.dominates 0 (Submodule.zero_mem _)
  obtain ⟨w,hw,hr⟩ := h.sound x hx
  refine ⟨x,?_,w,hw,hr,?_⟩
  · have hn := List.Nodup.of_map Node.syndrome h.unique
    cases table with
    | nil => contradiction
    | cons y ys =>
      obtain rfl := hu y x List.mem_cons_self hx
      cases ys with
      | nil => rfl
      | cons z zs =>
        have heq := hu y z List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
        exact ((List.nodup_cons.mp hn).1 (List.mem_cons.mpr (.inl heq))).elim
  intro u hmem
  obtain ⟨y,hy,_,hle⟩ := h.dominates u hmem
  exact (hu y x hy hx) ▸ hle

/-- The single winning node always exists, even at length zero.
Costs can be negative and the checks can be redundant. -/
theorem decode_optimal (hd : es.Nodup) (hc : ∀ e, e ∈ es) :
    let w := (decode p v cost es).get ∘ p
    w ∈ dependencySpace v ∧ ∀ u ∈ dependencySpace v,
      ∑ e, cost e (w e) ≤ ∑ e, cost e (u e) := by
  intro w
  have hrev : ∀ e, e ∈ es.reverse := by simpa using hc
  have hd' : es.reverse.Nodup := List.nodup_reverse.mpr hd
  obtain ⟨x,hx,u,hu,hr,hm⟩ := final_table v cost hrev (run_invariant p v cost hd hc)
  have he : w = u := by
    funext e
    simp only [w,decode,hx,result,hr.2.2,Function.comp_apply]
    exact backtrack_get p u e (hrev e)
  rw [he]
  refine ⟨hu,fun y hy ↦ ?_⟩
  rw [← price_full cost hd' hrev,← price_full cost hd' hrev,← hr.2.1]
  exact hm y hy

end Applications.Matroid.SyndromeDecoder
