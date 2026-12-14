import OpenRuns

namespace HistoryCompiler
open Branches

inductive Origin (n : Nat) where
  | const (b : Bool)
  | slot (i : Fin n)
  deriving DecidableEq

def Origin.bit (v : Fin n → Bool) : Origin n → Bool
  | .const b => b
  | .slot i => v i

/-- Empty, uniform for each input, or no prediction. -/
inductive RangeInfo (n : Nat) where
  | empty
  | fixed (x : Origin n)
  | unknown
  deriving DecidableEq

namespace RangeInfo

def allows (v : Fin n → Bool) (b : Bool) : RangeInfo n → Prop
  | .empty => False
  | .fixed x => b = x.bit v
  | .unknown => True

def union : RangeInfo n → RangeInfo n → RangeInfo n
  | .empty, y | y, .empty => y
  | .fixed x, .fixed y => if x = y then .fixed x else .unknown
  | _, _ => .unknown

theorem upper (v : Fin n → Bool) (b : Bool) (x y : RangeInfo n) :
    allows v b x ∨ allows v b y → allows v b (union x y) := by
  cases x <;> cases y <;> simp [union, allows]
  rename_i x y
  by_cases h : x = y <;> simp [h]

/-- The newest output slot denotes a result of the prefix. -/
def bind : RangeInfo n → RangeInfo (n+1) → RangeInfo n
  | .empty, _ | _, .empty => .empty
  | _, .fixed (.const b) => .fixed (.const b)
  | x, .fixed (.slot i) => Fin.cases x (fun j => .fixed (.slot j)) i
  | _, .unknown => .unknown

theorem after (v : Fin n → Bool) (b c : Bool) (x : RangeInfo n) (y : RangeInfo (n+1))
    (h : allows v b x) (k : allows (extend v b) c y) : allows v c (bind x y) := by
  cases y with
  | empty => cases k
  | unknown => cases x <;> first | exact True.intro | cases h
  | fixed t =>
    cases t with
    | const t => cases x <;> first | exact k | cases h
    | slot i =>
      cases i using Fin.cases with
      | zero =>
        have e : c = b := k
        subst c
        cases x <;> exact h
      | succ j => cases x <;> first | exact k | cases h

end RangeInfo

/-- A conservative origin for every successful output. -/
def predict : {n : Nat} → P n → RangeInfo n
  | _, .pure b => .fixed (.const b)
  | _, .read i => .fixed (.slot i)
  | _, .emit _ => .fixed (.const true)
  | _, .fail => .empty
  | _, .alt p q | _, .branch _ p q => (predict p).union (predict q)
  | _, .seq p q => (predict p).bind (predict q)

theorem predicted (event : Bool → List Bool) (p : P n) (v : Fin n → Bool)
    {e : List Bool × Bool} (h : e ∈ run event p v) : (predict p).allows v e.2 := by
  induction p generalizing e with
  | read | pure | emit => simp only [run, List.mem_singleton] at h; subst e; rfl
  | fail => cases h
  | alt p q ih jh =>
    exact RangeInfo.upper _ _ _ _ ((List.mem_append.mp h).imp (ih v) (jh v))
  | branch i p q ih jh =>
    apply RangeInfo.upper
    rw [run] at h
    split at h
    · exact Or.inr (jh v h)
    · exact Or.inl (ih v h)
  | seq p q ih jh =>
    rw [run, joinRuns] at h
    obtain ⟨a, m, u⟩ := List.mem_flatMap.mp h
    obtain ⟨b, k, rfl⟩ := List.mem_map.mp u
    exact RangeInfo.after _ _ _ _ _ (ih v m) (jh _ (e := b) k)

end HistoryCompiler
