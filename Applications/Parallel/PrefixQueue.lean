import Applications.Parallel.PrefixUsers

/-! A small sorted frontier. Each comparison counts one examined
pending address. The ordering permits removing each gate at most once. -/
namespace Applications.Parallel.PrefixDAG.Sparse

def enqueue (i : Nat) : List Nat → List Nat × Nat
  | [] => ([i],0)
  | j :: js =>
    if i < j then (i :: j :: js,1)
    else if i = j then (j :: js,1)
    else
      let u := enqueue i js
      (j :: u.1,u.2+1)

def notify (q : List Nat) : List Nat → List Nat × Nat
  | [] => (q,0)
  | i :: is =>
    let t := enqueue i q
    let u := notify t.1 is
    (u.1,t.2+u.2)

theorem mem_enqueue (i k : Nat) (q : List Nat) :
    k ∈ (enqueue i q).1 ↔ k = i ∨ k ∈ q := by
  induction q with
  | nil => simp [enqueue]
  | cons j js ih =>
    rw [enqueue]
    split_ifs <;> simp only [List.mem_cons,ih] <;> grind

theorem mem_notify (k : Nat) (q xs : List Nat) :
    k ∈ (notify q xs).1 ↔ k ∈ xs ∨ k ∈ q := by
  induction xs generalizing q with
  | nil => simp [notify]
  | cons j js ih =>
    simp only [notify,ih,mem_enqueue,List.mem_cons]
    tauto

def Sorted (q : List Nat) := q.Pairwise (· < ·)

theorem Sorted.enqueue {q : List Nat} (h : Sorted q) (i : Nat) :
    Sorted (Sparse.enqueue i q).1 := by
  induction q with
  | nil => simp [Sorted,Sparse.enqueue]
  | cons j js ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp h
    rw [Sparse.enqueue]
    split
    · next small =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,h⟩
      intro k mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact small
      · exact small.trans (lt k m)
    split
    · exact h
    · rename_i ge ne
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro k mem
      rcases (mem_enqueue i k js).mp mem with rfl|m
      · omega
      · exact lt k m

theorem Sorted.notify {q : List Nat} (h : Sorted q) (xs : List Nat) :
    Sorted (Sparse.notify q xs).1 := by
  induction xs generalizing q with
  | nil => exact h
  | cons i is ih => exact ih (h.enqueue i)

end Applications.Parallel.PrefixDAG.Sparse
