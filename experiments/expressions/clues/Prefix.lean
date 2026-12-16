import Resume

namespace Cut

def Initial (n : Nat) (x y : Stream) := ∀ i < n, x i = y i

def Limited (n : Nat) (f : Stream → Bool) :=
  ∀ x y, Initial n x y → f x = f y

theorem clear_iff {n : Nat} {s t : List Stream} :
    Clear s t n ↔ ∀ f, Limited n f → s.map f = t.map f := by
  constructor
  · intro h f lim
    induction s generalizing t with
    | nil => simpa using h.1.symm
    | cons x s ih =>
      cases t with
      | nil => have := h.1; contradiction
      | cons y t =>
        have eq (i : Nat) (hi : i < n) : x i = y i ∧ diff s t i = false := by
          simpa [diff,readBit] using h.2 i hi
        exact congrArg₂ List.cons (lim x y fun i hi => (eq i hi).1)
          (ih ⟨Nat.succ.inj h.1,fun i hi => (eq i hi).2⟩)
  · intro all
    refine ⟨?_,?_⟩
    · simpa using congrArg List.length (all (fun _ => false) (fun _ _ _ => rfl))
    · intro i hi
      simp [diff,all (readBit i) (fun _ _ h => h i hi)]

theorem complete_at {s t : List Stream} {n : Nat} (ok : Clear s t n)
    (determined : ∀ x ∈ s, ∀ y ∈ t, Initial n x y → x = y) : s = t := by
  induction s generalizing t with
  | nil => simpa using ok.1.symm
  | cons x s ih =>
    cases t with
    | nil => have := ok.1; contradiction
    | cons y t =>
      have eq (i : Nat) (hi : i < n) : x i = y i ∧ diff s t i = false := by
        simpa [diff,readBit] using ok.2 i hi
      exact congrArg₂ List.cons
        (determined _ List.mem_cons_self _ List.mem_cons_self fun i hi => (eq i hi).1)
        (ih ⟨Nat.succ.inj ok.1,fun i hi => (eq i hi).2⟩
          fun _ hx _ hy => determined _ (List.mem_cons_of_mem _ hx) _ (List.mem_cons_of_mem _ hy))

/-- For each fixed finite transcript of equal column pairs, an equal
and an unequal continuation are possible on any inhabited input word. -/
def pad (n : Nat) (x : Stream) : Stream := fun i => if i < n then x i else false

def delayed (n : Nat) (x : Stream) : Stream := fun i => if i = n then true else pad n x i

theorem ambiguous (n : Nat) (x : Stream) (s : List Stream) :
    let a := pad n x :: s
    let b := delayed n x :: s
    (∀ f, Limited n f → a.map f = (x :: s).map f ∧ b.map f = (x :: s).map f) ∧
    Clear a a n ∧ Clear a b n ∧ diff a b n = true := by
  intro a b
  have same (f : Stream → Bool) (h : Limited n f) :
      a.map f = (x :: s).map f ∧ b.map f = (x :: s).map f := by
    have left := h (pad n x) x (fun i hi => by simp [pad,hi])
    have right := h (delayed n x) x (fun i hi => by simp [delayed,pad,hi,ne_of_lt hi])
    simp [a,b,left,right]
  exact ⟨same,clear_iff.mpr (fun _ _ => rfl),clear_iff.mpr
    (fun f h => (same f h).1.trans (same f h).2.symm),by simp [diff,a,b,readBit,pad,delayed]⟩

end Cut
