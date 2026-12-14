import Examples.SharedPaths

/-! Recover both compiled observations from two successful requests on one collection. -/

namespace SquareKit.FiniteTheory.Shared

def inspect (rs : Rows) (q : Query) : Except String Report := do
  let book ← read rs
  let r ← book.resolve q
  r.report

def accepts (rs : Rows) (q : Query) (a : Report) : Bool :=
  match inspect rs q with
  | .ok b => decide (b = a)
  | .error _ => false

structure Evidence (files : List String) (q : Query) (a : Report) : Prop where
  verified : ∃ d r, read (files.flatMap rows) = .ok d ∧ d.resolve q = .ok r ∧ r.Guarantee a

theorem verify {files : List String} {rs : Rows} {q : Query} {a : Report}
    (s : files.flatMap rows = rs) (e : accepts rs q a = true) : Evidence files q a := by
  constructor
  rw [s]
  unfold accepts inspect at e
  cases hd : read rs with
  | error _ => rw [hd] at e; contradiction
  | ok d =>
    rw [hd] at e
    cases hr : d.resolve q with
    | error _ =>
      simp only [Bind.bind,Except.bind,hr] at e
      contradiction
    | ok r =>
      simp only [Bind.bind,Except.bind,hr] at e
      cases hp : r.report with
      | error _ => rw [hp] at e; contradiction
      | ok b =>
        rw [hp] at e
        have h : b = a := of_decide_eq_true e
        subst b
        exact ⟨d,r,rfl,hr,r.sound _ hp⟩

def Report.cell (a : Report) (x v : Nat) : Option Nat :=
  a.outputs[x]?.bind (·[v]?)

def Compared (files : List String) (p q : Query) (a b : Report) : Prop :=
  ∃ d l r, read (files.flatMap rows) = .ok d ∧ d.resolve p = .ok l ∧
    d.resolve q = .ok r ∧ l.Guarantee a ∧ r.Guarantee b ∧
    ∀ (x v : Value l.proof.job.n) (y w : Value r.proof.job.n),
      (run l.proof.model l.translated x v).val = (run r.proof.model r.translated y w).val ↔
        a.cell x.val v.val = b.cell y.val w.val

/-- A comparison of selected executions. Different routes need not even
have the same source. Callers choose the input correspondence. -/
theorem Evidence.compare {files : List String} {p q : Query} {a b : Report}
    (u : Evidence files p a) (v : Evidence files q b) : Compared files p q a b := by
  obtain ⟨d,l,h,hl,s⟩ := u.verified
  obtain ⟨d',r,k,hr,t⟩ := v.verified
  rw [h] at k
  cases k
  refine ⟨d,l,r,h,hl,hr,s,t,?_⟩
  intro x z y w
  unfold Report.cell
  rw [s.execution x z,t.execution y w,Option.some.injEq]

end SquareKit.FiniteTheory.Shared
