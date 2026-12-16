import Scalar

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks
open FirstOrderCompiler StackMachine Progress.Sequence CounterZip

structure Image where
  initial : Program Op .unit [] pos []
  tick : Flow Op (context [pos]) [] out []

def generate (p q : Nat) (limit : Option Nat) : Image :=
  ⟨compileCode seed [], (body p q limit).emit []⟩

def Image.beginAt (k : Image) : Val Nat pos := (run denote k.initial ((),())).1

def Image.step (k : Image) : Step (Val Nat pos) State := fun s =>
  unpack (k.tick.execute denote test (((),s),())).1.1

theorem init_eq (p q : Nat) (limit : Option Nat) :
    (generate p q limit).beginAt = pack (project start) := by
  unfold Image.beginAt generate
  rw [compileCode_correct denote seed [] () ()]
  rfl

theorem executable (p q : Nat) (limit : Option Nat) :
    (generate p q limit).step = direct p q limit := by
  funext s
  unfold Image.step generate direct
  rw [Block.sound]

theorem tick_eq (p q : Nat) (limit : Option Nat) :
    Simulates (rule p q limit) (generate p q limit).step pack :=
  (executable p q limit).symm ▸ correct p q limit

theorem infinite (p q : Nat) :
    Simulates (embed (schedule p q)) (generate p q none).step pack :=
  tick_eq p q none

theorem sequence (p q : Nat) :
    meaning (generate p q none).step (generate p q none).beginAt =
      decode (authored p q) := by
  rw [init_eq, (infinite p q).meaning_eq, installed_square]
  exact (pairs source source p q).symm

theorem total_stream (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    meaning (generate p q none).step (generate p q none).beginAt =
      SquareKit.PartialSpine.stream (Stream'.corec' (fun n => (answer p q n,n+1)) 0) := by
  rw [init_eq, (infinite p q).meaning_eq, unbounded _ _ hp hq]

theorem with_end (n : Nat) :
    Simulates (limited n) (generate 2 3 (some n)).step (pack ∘ project) := by
  intro s
  simp only [Function.comp_apply, tick_eq 2 3 (some n) (project s)]
  have same : embed (schedule 2 3) (project s) =
      Sum.map (Option.map (Prod.map id project)) project (embed (program 2 3) s) :=
    projected 2 3 s
  have active : rule 2 3 (some n) (project s) =
      if s.held.isSome ∧ PairCheck.total s.right ≥ n then .inl none
      else embed (schedule 2 3) (project s) := by
    rcases s with ⟨l,r,_|x⟩
    · rfl
    · by_cases h : n ≤ PairCheck.total r
      · simp [rule, project, h, Nat.not_lt.mpr h]
      · simp [rule, project, h, Nat.lt_of_not_le h]
  rw [active, same, limited]
  split
  · rfl
  · unfold embed
    cases program 2 3 s <;> rfl

end StreamBlocks
