import Applications.Languages.Machines

/-! A competing linear cache. State i is the incoming state of letter i.
After a substitution, stop when the outgoing state agrees with the old one. -/
namespace Incremental.Ordered
open LanguageDerivatives
namespace Suffix
variable {A S : Type} [DecidableEq S] {n : Nat} (m : Machine A S)

structure Result (S : Type) (n : Nat) where
  states : Vector S (n+1)
  stop : Nat
  converged : Bool

def fill (warm : Bool) (w : Vector A n) : Nat → Nat → Vector S (n+1) → Result S n
  | 0,i,v => ⟨v,i,false⟩
  | fuel+1,i,v =>
    if h : i < n then
      let s := m.next v[i] w[i]
      if warm && s == v[i+1] then ⟨v,i+1,true⟩
      else fill warm w fuel (i+1) (v.set (i+1) s)
    else ⟨v,i,false⟩

def Link (w : Vector A n) (v : Vector S (n+1)) (j : Fin n) :=
  m.next v[j.val] w[j.val] = v[j.val+1]

def Valid (s : S) (w : Vector A n) (v : Vector S (n+1)) :=
  v[0] = s ∧ ∀ j, Link m w v j

theorem fill_spec (warm : Bool) (w : Vector A n) (fuel i : Nat) (v : Vector S (n+1))
    (bound : i + fuel = n)
    (ok : ∀ j : Fin n, j.val < i ∨ (warm = true ∧ i < j.val) → Link m w v j) :
    let z := fill m warm w fuel i v
    Valid m v[0] w z.states ∧ i ≤ z.stop ∧ z.stop ≤ n := by
  induction fuel generalizing i v with
  | zero =>
    exact ⟨⟨rfl,fun j => ok j (.inl (by omega))⟩,le_rfl,by change i ≤ n; omega⟩
  | succ fuel ih =>
    have hi : i < n := by omega
    rw [fill,dite_eq_left hi]
    simp only [Bool.and_eq_true,beq_iff_eq]
    split
    · rename_i h
      refine ⟨⟨rfl,?_⟩,by simp,hi⟩
      intro j
      by_cases e : j.val = i
      · subst i; exact h.2
      · exact ok j (by have := h.1; simp [this]; omega)
    · let u := v.set (i+1) (m.next v[i] w[i])
      have step (j : Fin n) (hj : j.val < i+1 ∨ warm = true ∧ i+1 < j.val) :
          Link m w u j := by
        by_cases e : j.val = i
        · subst i; simp [Link,u]
        · have prev := ok j (by
            rcases hj with hj|⟨hw,hj⟩
            · exact .inl (by omega)
            · exact .inr ⟨hw,by omega⟩)
          simpa only [Link,u,Vector.getElem_set,ite_eq_right (show i+1 ≠ j.val by omega),
            ite_eq_right (show i+1 ≠ j.val+1 by omega)] using prev
      obtain ⟨h,a,b⟩ := ih (i+1) u (by omega) step
      have : u[0] = v[0] := by simp [u]
      rw [this] at h
      exact ⟨h, Nat.le_trans (Nat.le_succ i) a,b⟩

def init (s : S) (w : Vector A n) :=
  (fill m false w n 0 (Vector.replicate (n+1) s)).states

theorem init_valid (s : S) (w : Vector A n) : Valid m s w (init m s w) := by
  simpa [init] using (fill_spec m false w n 0 (Vector.replicate (n+1) s)
    (Nat.zero_add n) (by simp)).1

def replay (w : Vector A n) (v : Vector S (n+1)) (i : Fin n) (a : A) :=
  fill m true (w.set i.val a) (n-i.val) i.val v

theorem replay_valid {s : S} {w : Vector A n} {v : Vector S (n+1)}
    (h : Valid m s w v) (i : Fin n) (a : A) :
    let z := replay m w v i a
    Valid m s (w.set i.val a) z.states ∧ i.val ≤ z.stop ∧ z.stop ≤ n := by
  rw [← h.1]
  apply fill_spec m true (w.set i.val a) (n-i.val) i.val v (by omega)
  intro j hj
  have e : i.val ≠ j.val := by omega
  simpa [Link,e] using h.2 j

omit [DecidableEq S] in
theorem run_eq {s : S} {w : Vector A n} {v : Vector S (n+1)}
    (h : Valid m s w v) : m.run s w.toList = m.nullable v[n] := by
  have inv (i : Nat) (hi : i ≤ n) :
      m.run s w.toList = m.run v[i] (w.toList.drop i) := by
    induction i with
    | zero => simp [h.1]
    | succ i ih =>
      rw [ih (by omega), List.drop_eq_getElem_cons (show i < w.toList.length by simpa),
        Machine.run,Vector.getElem_toList]
      exact congrArg (fun z => m.run z (w.toList.drop (i+1))) (h.2 ⟨i,hi⟩)
  rw [inv n le_rfl,List.drop_eq_nil_of_le (by simp)]
  rfl

end Suffix

end Incremental.Ordered
