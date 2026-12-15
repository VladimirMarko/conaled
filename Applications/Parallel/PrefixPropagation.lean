import Applications.Parallel.PrefixQueue

/-! Only a gate with a pending notification may violate its local
equation. Recompute in rank order so an earlier gate can never wake
up again in this pass. -/
namespace Applications.Parallel.PrefixDAG.Sparse
open Search Slots

variable {M : Type} [Monoid M]

structure Ready (g : Graph) (seed : Nat → Measure M) (fuel : Nat)
    (t : Store M) (q : List Nat) : Prop where
  sorted : Sorted q
  bounds : ∀ i ∈ q, i < g.size ∧ g.size ≤ i + fuel
  clean : ∀ ⦃i c⦄, g[i]? = some c → i ∉ q → PositiveTrie.get t i = eval seed t c

variable [DecidableEq M] (g : Graph) (seed : Nat → Measure M)

def updateAt (read : Nat → Option Gate) (seed : Nat → Measure M)
    (t : Store M) (i : Nat) : Store M × Bool :=
  match read i with
  | none => (t,false)
  | some c =>
    let v := eval seed t c
    if Same (PositiveTrie.get t i) v then (t,false)
    else (PositiveTrie.set t i v,true)

abbrev update := updateAt (fun i => g[i]?) seed

def wake (d : Users) (i : Nat) (q : List Nat) (active : Bool) :=
  if active then notify q (PositiveTrie.get d (i+2)) else (q,0)

structure Event where
  gate : Nat
  changed : Bool
  comparisons : Nat
  deriving Repr

def runAt (read :
    Nat → Option Gate) (seed : Nat → Measure M) (d : Users) (force : Bool) : Nat → Store M → List Nat → Store M × List Event
  | 0, t, _ | _, t, [] => (t,[])
  | fuel+1, t, i :: q =>
    let u := updateAt read seed t i
    let z := wake d i q (force || u.2)
    let r := runAt read seed d force fuel u.1 z.1
    (r.1,⟨i,u.2,z.2⟩ :: r.2)

abbrev run := runAt (fun i => g[i]?) seed

variable {g seed} {d : Users} {fuel i : Nat} {t : Store M} {q : List Nat}

theorem Ready.advance (h : Ready g seed (fuel+1) t (i :: q))
    (hg : Ranked g) (hd : Exact g d) (force : Bool) :
    let u := update g seed t i
    Ready g seed fuel u.1 (wake d i q (force || u.2)).1 := by
  have lim := h.bounds i (by simp)
  obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp h.sorted
  have hit := Array.getElem?_eq_getElem lim.1
  have next (j : Nat) (m : j ∈ q) : j < g.size ∧ g.size ≤ j + fuel := by
    have := lt j m
    have := h.bounds j (by simp [m])
    omega
  have later (j : Nat) (m : j ∈ PositiveTrie.get d (i+2)) :
      j < g.size ∧ g.size ≤ j + fuel := by
    have := hd.later hg m
    omega
  have tail (active : Bool) : Sorted (wake d i q active).1 ∧
      ∀ j ∈ (wake d i q active).1, j < g.size ∧ g.size ≤ j + fuel := by
    cases active with
    | false => exact ⟨sorted,next⟩
    | true =>
      refine ⟨Sorted.notify sorted _,fun j m => ?_⟩
      exact ((mem_notify j q _).mp m).elim (later j) (next j)
  dsimp only
  refine ⟨(tail _).1,(tail _).2,?_⟩
  intro j c e miss
  simp only [update,updateAt,hit] at miss ⊢
  split <;> rename_i cond <;> simp only [cond,ite_true,ite_false] at miss
  · by_cases eq : i = j
    · subst j
      rw [hit] at e
      cases e
      exact cond.eq
    · apply h.clean e
      simp only [List.mem_cons,Ne.symm eq,false_or]
      cases force <;> simp [wake,mem_notify] at miss <;> tauto
  · simp only [Bool.or_true,wake,ite_true,mem_notify,not_or] at miss
    have ne : ¬ Uses c (i+2) := fun u => miss.1 ((hd _ _).mpr ⟨_,e,u⟩)
    rw [PositiveTrie.get_set,eval_set _ _ _ _ _ ne]
    split
    · subst j
      rw [hit] at e
      cases e
      rfl
    · next neq => exact h.clean e (by simp [Ne.symm neq,miss.2])

theorem Ready.finish (h : Ready g seed fuel t q) (hg : Ranked g) (hd : Exact g d)
    (force : Bool) :
    Fixed seed (run g seed d force fuel t q).1 g ∧
    (run g seed d force fuel t q).2.length ≤ fuel := by
  induction fuel generalizing t q with
  | zero =>
    have nil : q = [] := by
      cases q with
      | nil => rfl
      | cons j js => have := h.bounds j (by simp); omega
    subst q
    exact ⟨fun _ _ e => h.clean e (by simp),le_rfl⟩
  | succ k ih =>
    cases q with
    | nil => exact ⟨fun _ _ e => h.clean e (by simp),Nat.zero_le _⟩
    | cons j js =>
      have sub := ih (h.advance hg hd force)
      exact ⟨sub.1,Nat.succ_le_succ sub.2⟩

end Applications.Parallel.PrefixDAG.Sparse
