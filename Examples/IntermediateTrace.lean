import Examples.CheckedSource
/-! Report the intermediate stack run on the chosen legal pair. -/

namespace SquareKit.FiniteTheory.Comparison

structure Visit where
  site : String
  state : Nat
  input : Nat
  output : Nat
  deriving DecidableEq, Repr

variable {L M R : Site} {a b : Grid} {x v : Value L.n} {y w : Value R.n}
  {z u : Value M.n} {σ : Vocabulary}

namespace Path.Bridge

def intermediate (h : Bridge (L := L) (R := R) x v y w M a b z u)
    (t : Program σ) (f : Link.Laws σ (edge L M a) L.model M.model)
    (g : Link.Laws σ (edge M R b) M.model R.model) :
    Relational.Intermediate (edge L M a) (edge M R b) :=
  (Relational.intermediateSquare (f.preserves.square t) (g.preserves.square t)
    (fun _ => rfl)).impl ⟨(x,v),(z,u),(y,w),⟨h.1,h.2.2.1⟩,⟨h.2.1,h.2.2.2.1⟩⟩

theorem output (h : Bridge (L := L) (R := R) x v y w M a b z u)
    (t : Program σ) (f : Link.Laws σ (edge L M a) L.model M.model)
    (g : Link.Laws σ (edge M R b) M.model R.model)
    (closed : Closed M.limit M.model t) :
    let r := h.intermediate t f g
    r.source = run L.model t x v ∧ r.middle = run M.model t z u ∧
    r.target = run R.model t y w ∧ Bridge (L := L) (R := R) x r.source y r.target M a b z r.middle :=
  ⟨rfl,rfl,rfl,Bridge.results x v y w t f g closed h⟩

end Path.Bridge

def visit (m : Site) (t : Program σ) (i j : Value m.n) : Visit :=
  ⟨m.name,i.val,j.val,(run m.model t i j).val⟩

namespace Path

variable (x v : Value L.n) (y w : Value R.n) (t : Program σ)

def visits : Path L R → List Visit
  | .direct _ => []
  | .through m a b =>
    (List.finRange (m.n+1)).flatMap fun z =>
      ((List.finRange (m.n+1)).filter (fun u =>
        decide (Bridge (L := L) (R := R) x v y w m a b z u))).map (visit m t z)

def Reports (o : Visit) : Path L R → Prop
  | .direct _ => False
  | .through m a b =>
    ∃ z u, Bridge (L := L) (R := R) x v y w m a b z u ∧ visit m t z u = o

theorem mem_visits (o : Visit) (p : Path L R) :
    o ∈ p.visits x v y w t ↔ p.Reports x v y w t o := by
  cases p with
  | direct => simp [visits, Reports]
  | through m a b =>
    simp [visits, Reports, List.mem_flatMap, List.mem_finRange]

/-- A supplied pair can be checked without enumerating the other pairs. -/
def Local (o : Visit) : Path L R → Prop
  | .direct _ => False
  | .through m a b =>
    if hx : o.state < m.n + 1 then
      if hv : o.input < m.n + 1 then
        Bridge (L := L) (R := R) x v y w m a b ⟨o.state,hx⟩ ⟨o.input,hv⟩ ∧
          visit m t ⟨o.state,hx⟩ ⟨o.input,hv⟩ = o
      else False
    else False

instance (o : Visit) (p : Path L R) : Decidable (p.Local x v y w t o) := by
  cases p <;> unfold Local <;> infer_instance

theorem local_iff (o : Visit) (p : Path L R) :
    p.Local x v y w t o ↔ p.Reports x v y w t o := by
  cases p with
  | direct => rfl
  | through m a b =>
    rw [Local, Reports]
    constructor
    · split
      · split
        · intro h; exact ⟨_,_,h⟩
        · exact False.elim
      · exact False.elim
    · rintro ⟨z,u,h,rfl⟩
      simp only [visit, dite_eq_left z.isLt, dite_eq_left u.isLt, Fin.eta]
      exact ⟨h,trivial⟩

/-- The same middle state witnesses the *actual* run as a legal output. -/
def Followed (o : Visit) : Path L R → Prop
  | .direct _ => False
  | .through m a b =>
    ∃ z u, Bridge (L := L) (R := R) x v y w m a b z u ∧ visit m t z u = o ∧
      Bridge (L := L) (R := R) x (run L.model t x v) y (run R.model t y w)
        m a b z (run m.model t z u)

theorem followed {o : Visit} {p : Path L R} (laws : p.Laws σ)
    (ranges : p.Ranges t) (h : p.Reports x v y w t o) : p.Followed x v y w t o := by
  cases p with
  | direct => exact False.elim h
  | through m a b =>
    obtain ⟨z,u,h,e⟩ := h
    exact ⟨z,u,h,e,(h.output t laws.1 laws.2 ranges.2.1).2.2.2⟩

end Path

end SquareKit.FiniteTheory.Comparison
