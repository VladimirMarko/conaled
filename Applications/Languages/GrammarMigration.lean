import Applications.Languages.FiniteGrammar

/-! Decide which outputs are possible at a saved code, even after changing
the set of productions. Pair residuals reached by the same input. -/
namespace FiniteGrammar
namespace Migration
variable {A B O P Y : Type}

def prefixes (g : Grammar A) := g.flatMap fun p => p.1.inits

def limit (g : Grammar A) := g.foldr (fun p n => max p.1.length n) 0

theorem empty_after {g : Grammar A} {u : Word} (hu : u ∉ prefixes g) :
    after g u = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨p,hp,e⟩ := List.mem_filterMap.mp ha
  by_cases h : u <+: p.1
  · exact hu (List.mem_flatMap.mpr ⟨_,hp,(List.mem_inits _ _).mpr h⟩)
  simp [strip,h] at e

theorem short {g : Grammar A} {u : Word} (hu : u ∈ prefixes g) :
    u.length ≤ limit g := by
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hu
  have le := ((List.mem_inits _ _).mp h).length_le
  apply le.trans
  clear hu
  induction g with
  | nil => contradiction
  | cons q g ih =>
    rcases List.mem_cons.mp hp with rfl|h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

def probes (g : Grammar A) (h : Grammar B) :=
  List.replicate (max (limit g) (limit h) + 1) false :: (prefixes g ++ prefixes h).dedup

theorem covers (g : Grammar A) (h : Grammar B) (u : Word) :
    ∃ v ∈ probes g h, after g v = after g u ∧ after h v = after h u := by
  by_cases e : u ∈ prefixes g ++ prefixes h
  · exact ⟨u,List.mem_cons_of_mem _ (List.mem_dedup.mpr e),rfl,rfl⟩
  simp only [List.mem_append,not_or] at e
  refine ⟨_,List.mem_cons_self,?_,?_⟩
  · rw [empty_after e.1,empty_after]
    intro h
    have := short h
    simp only [List.length_replicate] at this
    omega
  · rw [empty_after e.2,empty_after]
    intro k
    have := short k
    simp only [List.length_replicate] at this
    omega

variable [DecidableEq O] [DecidableEq Y]
variable (g : Grammar A) (old : List A → O) (h : Grammar B) (need : Grammar B → Y)

def options (n : Nat) :=
  (((probes g h).filter fun u => code g old u == n).map fun u => need (after h u)).dedup

theorem mem_options (n : Nat) (y : Y) :
    y ∈ options g old h need n ↔ ∃ u, code g old u = n ∧ need (after h u) = y := by
  simp only [options,List.mem_dedup,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨u,⟨_,c⟩,a⟩
    exact ⟨u,c,a⟩
  · rintro ⟨u,rfl,rfl⟩
    obtain ⟨v,hv,e,f⟩ := covers g h u
    exact ⟨v,⟨hv,by rw [code,code,← sig_after,← sig_after,e]⟩,by rw [f]⟩

theorem singleton (n : Nat) (y : Y) :
    options g old h need n = [y] ↔
      (∃ u, code g old u = n) ∧ ∀ u, code g old u = n → need (after h u) = y := by
  constructor
  · intro e
    obtain ⟨u,hu,_⟩ := (mem_options g old h need n y).mp (by simp [e])
    refine ⟨⟨u,hu⟩,fun v hv => ?_⟩
    have a := (mem_options g old h need n _).mpr ⟨v,hv,rfl⟩
    simpa [e] using a
  · rintro ⟨⟨u,hu⟩,all⟩
    have elem := (mem_options g old h need n y).mpr ⟨u,hu,all u hu⟩
    have only : ∀ z ∈ options g old h need n, z = y := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := (mem_options g old h need n z).mp hz
      exact all v hv
    have nd : (options g old h need n).Nodup := List.nodup_dedup _
    generalize options g old h need n = xs at elem only nd ⊢
    cases xs with
    | nil => contradiction
    | cons a l =>
      have r := only a List.mem_cons_self
      subst a
      cases l with
      | nil => rfl
      | cons b l =>
        exact False.elim ((List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl
          (only b (by simp)).symm)))

/-- The compiled residual, for a caller allowed to resume input. -/
def live [DecidableEq P] (view : List B → P) (r : Grammar B) :=
  (classes h view).idxOf (signature h view r)

theorem live_after [DecidableEq P] (view : List B → P) (u : Word) :
    live h view (after h u) = code h view u := by
  rw [live,sig_after,code]

def sample (n : Nat) (y : Y) :=
  ((probes g h).find? fun u =>
    decide (code g old u = n ∧ need (after h u) = y)).getD []

theorem sample_ok {n : Nat} {y : Y} (hy : y ∈ options g old h need n) :
    let u := sample g old h need n y
    code g old u = n ∧ need (after h u) = y := by
  simp only [options,List.mem_dedup,List.mem_map,List.mem_filter,beq_iff_eq] at hy
  obtain ⟨u,⟨hu,a⟩,b⟩ := hy
  unfold sample
  cases e : (probes g h).find? _ with
  | none => exact False.elim ((List.find?_eq_none.mp e) u hu (decide_eq_true ⟨a,b⟩))
  | some v =>
    have ok := List.find?_some e
    exact of_decide_eq_true ok

variable [DecidableEq P] (view : List B → P)

def distinguish (u v : Word) :=
  ((suite h).find? fun w =>
    decide (view (answers h (u ++ w)) ≠ view (answers h (v ++ w)))).getD []

theorem distinguishes {u v : Word} (ne : code h view u ≠ code h view v) :
    let w := distinguish h view u v
    view (answers h (u ++ w)) ≠ view (answers h (v ++ w)) := by
  unfold distinguish
  cases e : (suite h).find? _ with
  | none =>
    have eq : profile h view u = profile h view v := by
      apply List.map_inj_left.mpr
      intro w hw
      exact of_not_not fun diff => (List.find?_eq_none.mp e) w hw (decide_eq_true diff)
    exact False.elim (ne (congrArg (classes h view).idxOf eq))
  | some w =>
    have ok := List.find?_some e
    exact of_decide_eq_true ok

def conflict (n i j : Nat) :=
  let u := sample g old h (live h view) n i
  let v := sample g old h (live h view) n j
  (u,v,distinguish h view u v)

theorem collision {n i j : Nat}
    (hi : i ∈ options g old h (live h view) n)
    (hj : j ∈ options g old h (live h view) n) (ne : i ≠ j) :
    let (u,v,w) := conflict g old h view n i j
    code g old u = n ∧ code g old v = n ∧
      view (answers h (u ++ w)) ≠ view (answers h (v ++ w)) := by
  obtain ⟨a,b⟩ := sample_ok _ _ _ _ hi
  obtain ⟨c,d⟩ := sample_ok _ _ _ _ hj
  rw [live_after] at b d
  exact ⟨a,c,distinguishes h view (by rwa [b,d])⟩

end Migration
end FiniteGrammar
