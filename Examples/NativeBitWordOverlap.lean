import Examples.DependentPairTheoryTransport

/-! Substitution reflects unary words exactly when distinct root images do not overlap. -/
namespace SquareKit.DependentPairTheoryTransport.IndexTerm
variable {V W : Type}

def base : IndexTerm V → V
  | .var i => i
  | .successor t | .double t => t.base

def act (f : V → IndexTerm W) : IndexTerm V → IndexTerm W
  | .var i => f i
  | .successor t => .successor (act f t)
  | .double t => .double (act f t)

/-- Include equality. A unary term can grow by adding outer operations. -/
def Below (t : IndexTerm V) : IndexTerm V → Prop
  | .var v => t = .var v
  | .successor u => t = .successor u ∨ t.Below u
  | .double u => t = .double u ∨ t.Below u

theorem self (x : IndexTerm V) : x.Below x := by
  cases x <;> simp [Below]

theorem below_image (f : V → IndexTerm W) (x : IndexTerm V) :
    (f x.base).Below (x.act f) := by
  induction x with
  | var => exact self _
  | successor _ ih | double _ ih => exact Or.inr ih

theorem lift_overlap (f : V → IndexTerm W) (i : V) (w : IndexTerm W)
    (h : (f i).Below w) : ∃ x : IndexTerm V, x.base = i ∧ x.act f = w := by
  induction w with
  | var => exact ⟨.var i, rfl, h⟩
  | successor t ih =>
    rcases h with h | h
    · exact ⟨.var i, rfl, h⟩
    obtain ⟨x,b,e⟩ := ih h
    exact ⟨.successor x, b, congrArg _ e⟩
  | double t ih =>
    rcases h with h | h
    · exact ⟨.var i, rfl, h⟩
    obtain ⟨x,b,e⟩ := ih h
    exact ⟨.double x, b, congrArg _ e⟩

def Disjoint (R : V → Prop) (f : V → IndexTerm W) :=
  ∀ i j, R i → R j → (f i).Below (f j) → i = j

def depth : IndexTerm V → Nat
  | .var _ => 0
  | .successor t | .double t => t.depth+1

theorem act_depth (f : V → IndexTerm W) (t : IndexTerm V) :
    (t.act f).depth = (f t.base).depth + t.depth := by
  induction t <;> simp [depth, act, base, Nat.add_assoc, *]

theorem strip (R : V → Prop) (f : V → IndexTerm W) (d : Disjoint R f)
    (i : V) (v : IndexTerm V) (ri : R i) (rv : R v.base) (e : v.act f = f i) :
    v = .var i := by
  have b := d _ _ rv ri (e ▸ below_image f v)
  have h := act_depth f v
  rw [e, b] at h
  cases v <;> simp [depth, base] at *
  exact b

theorem disjoint_iff (R : V → Prop) (f : V → IndexTerm W) :
    Disjoint R f ↔ ∀ x y : IndexTerm V, R x.base → R y.base → x.act f = y.act f → x = y := by
  constructor
  · intro d x
    induction x with
    | var i => exact fun y ri ry h => (strip R f d i y ri ry h.symm).symm
    | successor x ih | double x ih =>
      intro y rx ry e
      cases y with
      | var i => exact strip R f d i _ ry rx e
      | successor y | double y =>
        simp only [act, successor.injEq, double.injEq] at e
        first | contradiction | exact congrArg _ (ih y rx ry e)
  · intro h i j ri rj b
    obtain ⟨x,r,e⟩ := lift_overlap f i _ b
    exact r.symm.trans (congrArg base (h x (.var j) (r.symm ▸ ri) rj e))

end SquareKit.DependentPairTheoryTransport.IndexTerm
