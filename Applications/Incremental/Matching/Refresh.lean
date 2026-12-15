import Applications.Incremental.Matching.Scalar

/-! Refresh only subexpressions depending on a changed count. A mask miss
returns the previous subtree. A hit rebuilds from the children,
including when the new parent value equals the old one. -/
namespace Incremental.Matching

structure Mask where
  left : Bool
  right : Bool
  deriving Repr

def Mask.plus (p q : Mask) : Mask := ⟨p.left || q.left,p.right || q.right⟩

def Mask.hit (p : Mask) (d : Counts) := p.left && d.1 != 0 || p.right && d.2 != 0

inductive Trace where
  | arg (right : Bool) (z : ℤ)
  | lit (z : ℤ)
  | node (op : Op) (uses : Mask) (z : ℤ) (l r : Trace)
  deriving Repr

def Trace.result : Trace → ℤ
  | .arg _ z | .lit z | .node _ _ z _ _ => z

def Trace.uses : Trace → Mask
  | .arg r _ => ⟨!r,r⟩
  | .lit _ => ⟨false,false⟩
  | .node _ m _ _ _ => m

def branch (op : Op) (l r : Trace) : Trace :=
  .node op (l.uses.plus r.uses) (op.map.run (l.result,r.result)) l r

def save (x : Counts) : Expr → Trace
  | .arg r => .arg r (if r then x.2 else x.1)
  | .lit c => .lit c
  | .node op l r => branch op (save x l) (save x r)

theorem result_save (x : Counts) (e : Expr) : (save x e).result = value x e := by
  induction e with
  | lit | arg => rfl
  | node op l r il ir =>
    change op.map.run ((save x l).result,(save x r).result) = _
    rw [il,ir]; rfl

theorem independent (x d : Counts) (e : Expr) (h : (save x e).uses.hit d = false) :
    save x e = save (x+d) e := by
  induction e with
  | lit => rfl
  | arg r =>
    cases r <;> simp [save,Trace.uses,Mask.hit] at h ⊢ <;> exact h
  | node op l r il ir =>
    have sep : (save x l).uses.hit d = false ∧ (save x r).uses.hit d = false := by
      simp only [save,branch,Trace.uses,Mask.plus,Mask.hit] at h ⊢
      grind
    rw [save,save,il sep.1,ir sep.2]

def refresh (x d : Counts) : Trace → Trace
  | .lit c => .lit c
  | .arg r _ => .arg r (if r then x.2 else x.1)
  | .node op m z l r =>
    if m.hit d then branch op (refresh x d l) (refresh x d r)
    else .node op m z l r

theorem refresh_save (x d : Counts) (e : Expr) :
    refresh (x+d) d (save x e) = save (x+d) e := by
  induction e with
  | lit | arg => rfl
  | node op l r il ir =>
    simp only [save,branch,refresh]
    split
    · rw [il,ir]
    · rename_i miss
      exact independent x d (.node op l r) (Bool.eq_false_iff.mpr miss)

def cached (e : Expr) : Rule Trace where
  start x := let c := save x e; (c,c.result)
  step x d t :=
    let u := refresh (x+d) d t
    (u,u.result-t.result)

theorem cached_sound (b : Body) : Sound b (cached (lower b)) := by
  constructor
  · intro x
    exact (result_save _ _).trans (lower_eq _ _)
  · intro x d
    simp only [cached, refresh_save, result_save, lower_eq]
    exact ⟨trivial, by abel⟩
end Incremental.Matching
