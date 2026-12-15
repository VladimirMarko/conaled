import Applications.Durability.Recovery

/-! Executable recovery for a selected root. The committed length limits
tail traversal even for a malformed chain. -/
namespace Durability

structure Store (P : Type) where
  disk : Heap (Cell P)
  root : Root
  count : Nat
  next : Nat

namespace Store
variable {P : Type} {s : Heap (Cell P)} {xs : List (Record P)}

def flat (s : Heap (Cell P)) (a : Nat) : Option (Record P) :=
  match s a with
  | some (.flat e) => some e
  | _ => none

def block (s : Heap (Cell P)) : Option Nat → Option (List (Record P))
  | none => some []
  | some a => do
    let .index addrs ← s a | none
    addrs.mapM (flat s)

def walk (s : Heap (Cell P)) : Nat → Option Nat → List (Record P) →
    Option (List (Record P))
  | _, none, acc => some acc
  | 0, some _, _ => none
  | n+1, some a, acc => do
    let .node prev e ← s a | none
    walk s n prev (e :: acc)

def read (d : Store P) := do
  let pre ← block d.disk d.root.checkpoint
  let tail ← walk d.disk d.count d.root.tail []
  let h := pre ++ tail
  if h.length = d.count then some h else none

private theorem flats_eq {as : List Nat} (h : Array s as xs) :
    as.mapM (flat s) = some xs := by
  induction h with
  | nil => rfl
  | cons hit _ ih => simp [List.mapM_cons,flat,hit,ih]

theorem block_eq {a : Option Nat} (h : Prefix s a xs) : block s a = some xs := by
  cases h with
  | nil => rfl
  | block hit arr => simp [block,hit,flats_eq arr]

theorem walk_eq {a n} (h : Chain s a xs) (fuel : xs.length ≤ n) (acc : List (Record P)) :
    walk s n a acc = some (xs ++ acc) := by
  induction h generalizing n acc with
  | nil => simp [walk]
  | snoc hit _ ih =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      simp only [List.length_append,List.length_cons,List.length_nil] at fuel
      simp [walk,hit,ih (Nat.le_of_succ_le_succ fuel)]

structure Valid (d : Store P) (xs : List (Record P)) : Prop where
  rep : Represents d.disk d.root xs
  size : d.count = xs.length
  free : ∀ i, d.next ≤ i → d.disk i = none

variable {d : Store P}

theorem Valid.read_eq (v : d.Valid xs) : d.read = some xs := by
  obtain ⟨pre,tail,hp,ht,rfl⟩ := v.rep
  have size := v.size
  have le : tail.length ≤ d.count := by rw [size,List.length_append]; omega
  unfold read
  rw [block_eq hp,walk_eq ht le]
  simp [size]

/-- A scheduled recovery can reach this same answer
in a finite fault-free run. -/
theorem Valid.recovery (v : d.Valid xs) :
    ∃ c, StartRead d.disk d.root c ∧ Relation.ReflTransGen (Read d.disk) c (.done xs) := by
  obtain ⟨c,h⟩ := StartRead.exists v.rep
  exact ⟨c,h,(h.correct v.rep).completes⟩

end Store
end Durability
