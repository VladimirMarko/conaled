import ChangedCompare
open Lean Joint

namespace Joint

def put (key : Name) (v : ConstantInfo) : Joint.Index → Joint.Index
  | .leaf => .leaf
  | .branch l k a r =>
    match Name.cmp key k with
    | .eq => .branch l k (if key = k then v else a) r
    | .lt => .branch (put key v l) k a r
    | .gt => .branch l k a (put key v r)

theorem other (key n : Name) (v : ConstantInfo) (t : Joint.Index) (h : n ≠ key) :
    get (put key v t) n = get t n := by
  induction t with
  | leaf => rfl
  | branch l k a r il ir =>
    rw [put]
    split
    · by_cases eq : key = k
      · subst k
        simp only [get, ite_eq_right h]
      · simp only [ite_eq_right eq]
    · simp only [get, il]
    · simp only [get, ir]

def FirstDifference (t u : Joint.Index) (ns : List Name) (k : Name) (offset : Nat) :=
  ns[offset]? = some k ∧ get t k ≠ get u k ∧
  ∀ n ∈ ns.take offset, get t n = get u n

theorem unique_change (n : Name) (h : n ≠ `SquareKit.Author.payload) :
    get tested n = get changed n := by
  have same : put `SquareKit.Author.payload Changed.SquareKit.Author.payload tested = changed := rfl
  rw [← same, other _ _ _ _ h]

theorem late : FirstDifference tested changed Slice.keys `SquareKit.Author.payload 528 := by
  refine ⟨by decide +kernel, ChangedCase.differs, fun n hn => unique_change n ?_⟩
  intro eq
  subst n
  exact (by decide +kernel : `SquareKit.Author.payload ∉ Slice.keys.take 528) hn

theorem early : FirstDifference tested changed Slice.keys.reverse `SquareKit.Author.payload 0 :=
  ⟨by decide +kernel, ChangedCase.differs, by simp⟩

end Joint
