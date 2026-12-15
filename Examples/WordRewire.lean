import Applications.Parallel.PrefixRewire
import Examples.WordSparse

/-! Supply a new compiled plan and root independently. Preserve both
old payloads. Change the inputs separately after installing the plan. -/
namespace StackMachine.Wiring.Incremental
open Applications.Parallel.PrefixDAG Sparse Slots

/-- Decode a raw request before pin can turn an invalid gate into one. -/
def checked (n : Nat) : Ref → Option (Port n)
  | .inl j => some (.input j)
  | .inr i => if h : i < n then some (.gate ⟨i,h⟩) else none

theorem checked_gate (n i : Nat) :
    (checked n (.inr i)).isSome ↔ i < n := by
  unfold checked
  split <;> simp_all

theorem checked_pin {n : Nat} {r : Ref} {p : Port n} (e : checked n r = some p) :
    pin n r = p := by
  cases r with
  | inl j => exact Option.some.inj e
  | inr i =>
    simp only [checked] at e
    split at e
    · rename_i lt
      exact (gate lt).trans (Option.some.inj e)
    · contradiction

def decode (i : Nat) (l r : Ref) : Option Gate := do
  return ⟨i,← checked i l,← checked i r⟩

variable {A M : Type} [Monoid M] [DecidableEq M]

def install (s : Session A M) (w : Plan) (r : Ref) (mode : Strategy) :
    Option (Session A M × List Event) :=
  (checked w.count r).bind fun _ =>
    let g := graph w.graph
    (Sparse.revise (seeds s.left s.right) s.net g s.policy s.table mode).map fun u =>
      ({s with net := g,root := r,policy := u.policy,table := u.table},u.trace)

theorem install_single_iff (s : Session A M) (w : Plan) (r : Ref) (i : Nat) :
    (install s w r (.single i)).isSome ↔
      (checked w.count r).isSome ∧ Change s.net (graph w.graph) i := by
  rw [install,← single_accepted (seeds s.left s.right) _ _ s.policy s.table]
  cases checked w.count r <;> simp

variable {μ : A → M} {s z : Session A M} {b : Binding A} {w : Plan}
  {r : Ref} {mode : Strategy} {trace : List Event}

theorem Matches.install (h : Matches μ s b) (e : Incremental.install s w r mode = some (z,trace)) :
    Matches μ z {b with plan := w,root := r} ∧ trace.length ≤ mode.limit w.count := by
  simp only [Incremental.install,Option.bind_eq_some_iff,Option.map_eq_some_iff,
    Prod.mk.injEq] at e
  obtain ⟨_,_,u,ok,rfl,rfl⟩ := e
  obtain ⟨v,f,l⟩ := h.fixed.revise h.valid (ranked w.graph) ok
  rw [size_graph] at l
  exact ⟨⟨rfl,rfl,v,f,h.l,h.r,h.x,h.y⟩,l⟩

theorem Matches.continue_with (h : Matches μ s b)
    (e : Incremental.install s w r mode = some (z,trace)) (pre : Bool) (es : List (Edit A)) :
    let u := es.foldl (Incremental.advance μ pre) z
    let v := (es.foldl Binding.next {b with plan := w,root := r}).fresh μ
    u.info = v.info ∧ ∀ i, u.get i = v.get i := by
  have m := (h.install e).1.history pre es
  exact ⟨m.info_eq,m.get_eq⟩

end StackMachine.Wiring.Incremental
