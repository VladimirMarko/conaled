import Applications.Parallel.PrefixCheck

/-! Redirect one instruction and propagate a change in its result.
All other local equations initially still hold on the old store. -/
namespace Applications.Parallel.PrefixDAG.Sparse
open Search

def unlink (d : Users) (i : Nat) : Option Nat → Users
  | none => d
  | some k => PositiveTrie.set d k ((PositiveTrie.get d k).filter (· != i))

def detach (d : Users) (i : Nat) (c : Gate) :=
  let l := source c.left
  let r := source c.right
  let e := unlink d i l
  if l = r then e else unlink e i r

theorem mem_unlink (d : Users) (i k j : Nat) (p : Option Nat) :
    j ∈ PositiveTrie.get (unlink d i p) k ↔
      j ∈ PositiveTrie.get d k ∧ (j = i → p ≠ some k) := by
  cases p with
  | none => simp [unlink]
  | some r =>
    by_cases e : r = k
    · subst k; simp [unlink]
    · simp [unlink,e]

variable {a b : Graph} {i : Nat} {d : Users} {x y : Gate}

theorem Exact.detach {k j : Nat} (h : Exact a d) (u : a[i]? = some x) :
    j ∈ PositiveTrie.get (Sparse.detach d i x) k ↔ j ≠ i ∧ j ∈ PositiveTrie.get d k := by
  have old : i ∈ PositiveTrie.get d k ↔ Uses x k := by simp [h k i,u]
  unfold Sparse.detach
  dsimp only
  split <;> simp only [mem_unlink] <;> unfold Uses at old <;> grind

theorem Exact.redirect (h : Exact a d) (c : Change a b i) (hb : Ranked b)
    (u : a[i]? = some x) (v : b[i]? = some y) :
    Exact b (register (Sparse.detach d i x) y) := by
  intro k j
  simp only [register,mem_link,h.detach u,hb v]
  by_cases e : j = i
  · subst j
    simp [v,Uses,or_comm]
  · simp [e,h k j,c.other j e]

variable {M : Type} [Monoid M] {seed : Nat → Measure M} {t : Store M}

theorem Fixed.singleton (h : Fixed seed t a) (c : Change a b i) :
    Ready b seed (b.size-i) t [i] := by
  refine ⟨by simp [Sorted],?_,?_⟩
  · intro j hj
    have := c.valid
    simp only [List.mem_singleton] at hj
    omega
  · intro j z hit ne
    exact h ((c.other j (by simpa using ne)).trans hit)

variable [DecidableEq M]

/-- Replay every row in a suffix. The frontier invariant gives the
single step, even though this baseline does no discovery. -/
private theorem suffix (hb : Ranked b) (n : Nat) (size : b.size = i + n)
    (clean : ∀ j c, b[j]? = some c → j < i → PositiveTrie.get t j = eval seed t c) :
    let u := play b seed (List.range' i n) t
    Fixed seed u.1 b ∧ u.2.length = n := by
  induction n generalizing i t with
  | zero =>
    refine ⟨?_,rfl⟩
    intro j c hit
    have := (Array.getElem?_eq_some_iff.mp hit).choose
    exact clean _ _ hit (by omega)
  | succ n ih =>
    have ready : Ready b seed (n+1) t (List.range' i (n+1)) := by
      refine ⟨List.pairwise_lt_range' 1,?_,?_⟩
      · intro j e
        rw [List.mem_range'_1] at e
        omega
      · intro j c hit ne
        have := (Array.getElem?_eq_some_iff.mp hit).choose
        rw [List.mem_range'_1] at ne
        exact clean _ _ hit (by omega)
    rw [List.range'_succ] at ready
    have u := ready.advance hb hb.exact false
    dsimp only at u
    have next := ih (i := i+1) (t := (update b seed t i).1) (by omega) (by
      intro j c hit lt
      apply u.clean hit
      intro mem
      have := u.bounds j mem
      omega)
    simp only [List.range'_succ,play,List.length_cons]
    exact ⟨next.1,congrArg Nat.succ next.2⟩

theorem Fixed.suffix (h : Fixed seed t a) (hb : Ranked b) (e : checkPrefix a b i) :
    let u := play b seed (List.range' i (b.size-i)) t
    Fixed seed u.1 b ∧ u.2.length = b.size-i := by
  obtain ⟨_,le,p⟩ := checkPrefix_iff.mp e
  exact Sparse.suffix hb _ (by omega) fun j c hit lt => h ((p j lt).trans hit)

/-- Switch to dynamic discovery on a changed graph. A schedule alone
contains no directory, so in that case construct one from the target. -/
def redirect (p : Policy) (b : Graph) (i : Nat) (x y : Gate) :=
  match p with
  | .dynamic users => register (detach users i x) y
  | .static .. => directory b

theorem Valid.redirect {p : Policy} (h : Valid a p) (c : Change a b i) (hb : Ranked b)
    (u : a[i]? = some x) (v : b[i]? = some y) :
    Exact b (Sparse.redirect p b i x y) := by
  rcases h with ⟨d,rfl,hd⟩|rfl
  · exact hd.redirect c hb u v
  · exact hb.exact

inductive Strategy where
  | same
  | fromRank (i : Nat)
  | single (i : Nat)
  deriving Repr

structure Result (M : Type) where
  policy : Policy
  table : Store M
  trace : List Event

def revise (seed : Nat → Measure M) (a b : Graph) (p : Policy) (t : Store M) :
    Strategy → Option (Result M)
  | .same => if a = b then some ⟨p,t,[]⟩ else none
  | .fromRank i =>
    if checkPrefix a b i then
      let u := play b seed (List.range' i (b.size-i)) t
      some ⟨.dynamic (directory b),u.1,u.2⟩
    else none
  | .single i =>
    if checkOne a b i then
      match a[i]?,b[i]? with
      | some x, some y =>
        let d := redirect p b i x y
        let u := run b seed d false (b.size-i) t [i]
        some ⟨.dynamic d,u.1,u.2⟩
      | _, _ => none
    else none

theorem single_accepted (seed : Nat → Measure M) (a b : Graph) (p : Policy) (t : Store M)
    (i : Nat) : (revise seed a b p t (.single i)).isSome ↔ Change a b i := by
  rw [revise,← checkOne_iff]
  split
  · rename_i ok
    obtain ⟨sz,lt,_⟩ := checkOne_iff.mp ok
    simp only [Array.getElem?_eq_getElem lt,
      Array.getElem?_eq_getElem (show i < a.size by omega),Option.isSome_some,ok]
  · rename_i ne
    simp [ne]

def Strategy.limit (n : Nat) : Strategy → Nat
  | .same => 0
  | .fromRank i | .single i => n-i

theorem Fixed.revise {p : Policy} (h : Fixed seed t a) (v : Valid a p) (hb : Ranked b)
    {s : Strategy} {r : Result M} (e : Sparse.revise seed a b p t s = some r) :
    Valid b r.policy ∧ Fixed seed r.table b ∧ r.trace.length ≤ s.limit b.size := by
  cases s with
  | same =>
    rw [Sparse.revise] at e
    split at e
    · rename_i eq
      subst b
      cases e
      exact ⟨v,h,le_rfl⟩
    · contradiction
  | fromRank i =>
    rw [Sparse.revise] at e
    split at e
    · rename_i ok
      have z := h.suffix hb ok
      cases e
      exact ⟨hb.dynamic,z.1,z.2.le⟩
    · contradiction
  | single i =>
    simp only [Sparse.revise] at e
    split at e
    · rename_i ok
      split at e
      · rename_i x y u w
        have c := checkOne_iff.mp ok
        have hd := v.redirect c hb u w
        have z := (h.singleton c).finish hb hd false
        cases e
        exact ⟨.inl ⟨_,rfl,hd⟩,z⟩
      · contradiction
    · contradiction

end Applications.Parallel.PrefixDAG.Sparse
