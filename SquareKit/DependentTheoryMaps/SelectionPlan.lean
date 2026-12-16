import SquareKit.DependentTheoryMaps.PairEdit

/-! An optional rank index with no retained variable names. -/
namespace SquareKit.DependentTheoryMaps.Site
set_option autoImplicit false
set_option warningAsError true

abbrev Path := List Nat

structure Navigation (α : Type) where
  result : Option α
  blocks : Nat

def Navigation.tick {α : Type} (n : Navigation α) : Navigation α :=
  ⟨n.result,n.blocks + 1⟩

def Navigation.split (x y : Navigation Path) : Navigation (Path × Path) :=
  ⟨x.result.bind (fun p => y.result.map (p,·)), x.blocks + y.blocks⟩

/-- Count visible leaves under a fixed projection. Charge one plan cell
per atom, extension and block join, and one visit each time a join
routes a query, even when both ranks pass through it. -/
structure Plan where
  width : Nat
  cells : Nat
  single : Nat → Navigation Path
  joint : Nat → Nat → Navigation (Path × Path)

namespace Plan

def one (g : Plan) (i : Nat) := (g.single i).result
def two (g : Plan) (i j : Nat) := (g.joint i j).result

def Agrees (g : Plan) (ps : List Path) :=
  g.width = ps.length ∧ (∀ n, g.one n = ps[n]?) ∧
  ∀ i j, g.two i j = (ps[i]?).bind fun p => (ps[j]?).map (p,·)

def singleton (live : Bool) : Plan :=
  let ps : List Path := if live then [[]] else []
  ⟨ps.length,1,fun n => ⟨ps[n]?,0⟩,
    fun i j => ⟨(ps[i]?).bind fun p => (ps[j]?).map (p,·),0⟩⟩

def extend (i : Nat) (g : Plan) : Plan where
  width := g.width
  cells := g.cells + 1
  single n :=
    let v := g.single n
    ⟨v.result.map (i :: ·),v.blocks⟩
  joint x y :=
    let v := g.joint x y
    ⟨v.result.map (fun pq => (i :: pq.1,i :: pq.2)),v.blocks⟩

def join (l r : Plan) : Plan where
  width := l.width + r.width
  cells := l.cells + r.cells + 1
  single i := Navigation.tick (if i < l.width then l.single i else r.single (i-l.width))
  joint i j := Navigation.tick (
    if i < l.width then
      if j < l.width then l.joint i j
      else Navigation.split (l.single i) (r.single (j-l.width))
    else
      if j < l.width then Navigation.split (r.single (i-l.width)) (l.single j)
      else r.joint (i-l.width) (j-l.width))

theorem atom (live : Bool) : (singleton live).Agrees (if live then [[]] else []) :=
  ⟨rfl,fun _ => rfl,fun _ _ => rfl⟩

variable {l r : Plan} {ps qs : List Path}

theorem Agrees.extend (h : l.Agrees ps) (i : Nat) :
    (l.extend i).Agrees (ps.map (i :: ·)) := by
  unfold Agrees one two at *
  refine ⟨by simp [Plan.extend,h.1],fun n => by simp [Plan.extend,h.2.1],?_⟩
  intro x y
  simp only [Plan.extend,h.2.2,List.getElem?_map]
  cases ps[x]? <;> cases ps[y]? <;> rfl

theorem Agrees.join (h : l.Agrees ps) (g : r.Agrees qs) :
    (l.join r).Agrees (ps ++ qs) := by
  unfold Agrees one two at *
  refine ⟨by simp [Plan.join,h.1,g.1],?_,?_⟩
  · intro i
    simp only [Plan.join,Navigation.tick,apply_ite Navigation.result,Navigation.split,h.1,h.2.1,g.2.1]
    split
    · exact (List.getElem?_append_left ‹_›).symm
    · exact (List.getElem?_append_right (Nat.le_of_not_gt ‹_›)).symm
  intro i j
  simp only [Plan.join,Navigation.tick,apply_ite Navigation.result,Navigation.split,h.1,h.2.1,g.2.1,h.2.2,g.2.2]
  split <;> split <;> rename_i hi hj
  · rw [List.getElem?_append_left hi,List.getElem?_append_left hj]
  · rw [List.getElem?_append_left hi,List.getElem?_append_right (Nat.le_of_not_gt hj)]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hi),List.getElem?_append_left hj]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hi),
        List.getElem?_append_right (Nat.le_of_not_gt hj)]

end Plan
end SquareKit.DependentTheoryMaps.Site

namespace SquareKit.DependentTheoryMaps.Site
open Positions

set_option autoImplicit false
set_option warningAsError true

variable {S : Signature} {V R : Type} {t : Expr S V} {x : V}

def make : {V : Type} → (V → Bool) → Expr S V → Plan
  | _, f, .var x => .singleton (f x)
  | _, f, .app s xs =>
    (List.finRange (S.arity s)).foldr
      (fun i g => ((make (mask f) (xs i)).extend i.val).join g) (.singleton false)

theorem agree (f : V → Bool) (t : Expr S V) : (make f t).Agrees (walk f t) := by
  induction t with
  | var x => exact Plan.atom _
  | app s xs ih =>
    rw [make,walk]
    induction List.finRange (S.arity s) with
    | nil => exact Plan.atom false
    | cons i l rec => exact ((ih i _).extend i.val).join rec

theorem unchanged (p : Site S t x) (f : V → Bool) (v : V) (h : f x = f v) :
    walk f (p.edit v) = walk f t := by
  induction p with
  | here => simp [edit,walk,h]
  | child i p ih =>
    rw [edit,walk,walk]
    apply List.flatMap_congr
    intro j _
    by_cases e : j = i
    · subst j
      rw [Function.update_self,ih (mask f) (.inr v) h]
    · rw [Function.update_of_ne e]

def Ready (g : Plan) (t : Expr S V) := g.Agrees (walk (fun _ => true) t)

theorem Ready.edit {g : Plan} (h : Ready g t) (p : Site S t x) (v : V) :
    Ready g (p.edit v) := by
  unfold Ready
  rw [unchanged p _ v rfl]
  exact h

theorem Ready.reference {g : Plan} (h : Ready g t) (a : Labels S R) (r : R) (n : Nat) :
    g.one n = (lookup a r t n).map fun p => p.2.path :=
  (h.2.1 n).trans (Site.reference a r t n)

end SquareKit.DependentTheoryMaps.Site

namespace SquareKit.DependentTheoryMaps.Site
open Positions
set_option autoImplicit false
set_option warningAsError true

variable {S : Signature} {V R : Type} {t : Expr S V} {x y : V} {g : Plan}
variable (a : Labels S R) (r : R)

def Plan.select (g : Plan) (i j : Nat) :=
  if i = j then none else g.two i j

theorem Ready.pair (h : Ready g t) (i j : Nat) :
    g.two i j = (g.one i).bind fun p => (g.one j).map (p,·) := by
  rw [h.2.2,h.2.1,h.2.1]

theorem Ready.none_iff (h : Ready g t) (i j : Nat) :
    g.select i j = none ↔
      i = j ∨ (uses a r t).length ≤ i ∨ (uses a r t).length ≤ j := by
  rw [Plan.select,h.pair,h.reference a r,h.reference a r,
      ← lookup_none,← lookup_none]
  split
  · simp_all
  next ne =>
    cases lookup a r t i <;> cases lookup a r t j <;> simp [ne]

theorem different (p : Site S t x) (q : Site S t y) {i j : Nat} (ne : i ≠ j)
    (hp : lookup a r t i = some ⟨x,p⟩) (hq : lookup a r t j = some ⟨y,q⟩) :
    p.path ≠ q.path := by
  intro eq
  cases unique p q eq
  exact ne ((lookup_exact a r t i x p hp).1.symm.trans (lookup_exact a r t j x p hq).1)

/-- Use with evidence `Ready g t`. For a checked package see `Indexed.revise`. -/
def applyPair (g : Plan) (t : Expr S V) (i j : Nat) (v w : V) :=
  (g.select i j).map fun pq => both pq.1 pq.2 t v w

theorem Ready.after (h : Ready g t) (p : Site S t x) (q : Site S t y)
    {i j : Nat} (hp : lookup a r t i = some ⟨x,p⟩) (hq : lookup a r t j = some ⟨y,q⟩)
    (ne : i ≠ j) (v : V) :
    ∃ z : Site S (p.edit v) y, lookup a r (p.edit v) j = some ⟨y,z⟩ ∧ z.path = q.path := by
  obtain ⟨z,hz⟩ := residual p q (different a r p q ne hp hq) v
  have eq := ((h.edit p v).reference a r j).symm.trans (h.reference a r j)
  rw [hq] at eq
  cases hl : lookup a r (p.edit v) j with
  | none => rw [hl] at eq; cases eq
  | some p' =>
    obtain ⟨u,b⟩ := p'
    rw [hl] at eq
    exact ⟨z,congrArg some (unique b z ((Option.some.inj eq).trans hz.symm)),hz⟩

theorem Ready.apply_eq (h : Ready g t) (p : Site S t x) (q : Site S t y)
    {i j : Nat} (hp : lookup a r t i = some ⟨x,p⟩) (hq : lookup a r t j = some ⟨y,q⟩)
    (ne : i ≠ j) (v w : V) :
    ∃ z : Site S (p.edit v) y, lookup a r (p.edit v) j = some ⟨y,z⟩ ∧
      applyPair g t i j v w = some (z.edit w) ∧
      applyPair g t j i w v = some (z.edit w) ∧ Ready g (z.edit w) := by
  obtain ⟨z,lookup_z,hz⟩ := h.after a r p q hp hq ne v
  have eq : both p.path q.path t v w = z.edit w := by
    rw [serial p q (different a r p q ne hp hq),← hz,put_edit]
  refine ⟨z,lookup_z,?_,?_,(h.edit p v).edit z w⟩
  · rw [applyPair,Plan.select,ite_eq_right ne,h.pair,h.reference a r,h.reference a r,hp,hq]
    exact congrArg some eq
  · rw [applyPair,Plan.select,ite_eq_right (Ne.symm ne),h.pair,h.reference a r,h.reference a r,hq,hp]
    exact congrArg some ((swap p q v w).symm.trans eq)

end SquareKit.DependentTheoryMaps.Site

namespace SquareKit.DependentTheoryMaps.Site
set_option autoImplicit false
set_option warningAsError true

variable {S : Signature} {V : Type} {t u : Expr S V} {g : Plan}

theorem Ready.success (h : Ready g t) (i j : Nat) (v w : V)
    (ok : applyPair g t i j v w = some u) : Ready g u := by
  let a : Positions.Labels S Unit := fun _ _ => ()
  have ne : i ≠ j := by
    rintro rfl
    simp [applyPair, Plan.select] at ok
  have mem : g.select i j ≠ none := by
    intro bad
    simp [applyPair,bad] at ok
  have valid := mt (h.none_iff a () i j).mpr mem
  obtain ⟨⟨x,p⟩,hp⟩ := Option.ne_none_iff_exists'.mp
    (show lookup a () t i ≠ none from fun hi => valid (.inr (.inl ((lookup_none ..).mp hi))))
  obtain ⟨⟨y,q⟩,hq⟩ := Option.ne_none_iff_exists'.mp
    (show lookup a () t j ≠ none from fun hj => valid (.inr (.inr ((lookup_none ..).mp hj))))
  obtain ⟨z,_,eq,_,ready⟩ := h.apply_eq a () p q hp hq ne v w
  cases Option.some.inj (ok.symm.trans eq)
  exact ready

structure Indexed (S : Signature) (V : Type) where
  term : Expr S V
  plan : Plan
  valid : Ready plan term

def prepare (t : Expr S V) : Indexed S V :=
  ⟨t, make (fun _ => true) t, agree _ _⟩

/-- Edit two distinct free occurrences and retain the count plan. No
transfer of cached name support or structural edits is provided. -/
def Indexed.revise (s : Indexed S V) (i j : Nat) (v w : V) : Option (Indexed S V) :=
  match h : applyPair s.plan s.term i j v w with
  | none => none
  | some t => some ⟨t,s.plan,s.valid.success i j v w h⟩

theorem Indexed.result (s : Indexed S V) (i j : Nat) (v w : V) :
    (s.revise i j v w).map Indexed.term = applyPair s.plan s.term i j v w := by
  unfold revise
  split <;> rename_i h <;> exact h.symm

theorem Indexed.rejected {R : Type} (s : Indexed S V) (a : Positions.Labels S R) (r : R)
    (i j : Nat) (v w : V) :
    s.revise i j v w = none ↔
      i = j ∨ (Positions.uses a r s.term).length ≤ i ∨
        (Positions.uses a r s.term).length ≤ j := by
  rw [← s.valid.none_iff a r i j,← Option.map_eq_none_iff (f := Indexed.term),
      result,applyPair,Option.map_eq_none_iff]

end SquareKit.DependentTheoryMaps.Site
