import Applications.Durability.Publication

/-! Offline format change. The old image stays authoritative during copy.
Installation atomically selects a complete image together with its reader.
No mixed-version writes, in-place overwrites or physical storage model. -/
namespace Durability.Upgrade

variable {A B C : Type} (old : SquareKit.Codec A B) (new : SquareKit.Codec A C)

/-- A volatile conversion rejects unreadable input. -/
def convert (b : B) : Option C := (old.decode b).map new.encode

theorem decode_convert (b : B) :
    (convert old new b).bind new.decode = old.decode b := by
  unfold convert
  cases old.decode b <;> simp [new.roundtrip]

/-- A tagged image models one atomic root and the immutable data it selects. -/
def read : B ⊕ C → Option A
  | .inl b => old.decode b
  | .inr c => new.decode c

inductive Stop where
  | duringCopy | afterSwitch
  deriving DecidableEq, Repr

/-- Crash during copy discards the draft. Rerunning after the switch
leaves the current image alone. -/
def upgrade (stop : Stop) : B ⊕ C → B ⊕ C
  | .inr c => .inr c
  | .inl b =>
    match stop, convert old new b with
    | .afterSwitch, some c => .inr c
    | _, _ => .inl b

theorem read_upgrade (stop : Stop) (image : B ⊕ C) :
    read old new (upgrade old new stop image) = read old new image := by
  cases image with
  | inr => rfl
  | inl b =>
    cases stop with
    | duringCopy => rfl
    | afterSwitch =>
      simp only [upgrade]
      cases h : convert old new b with
      | none => rfl
      | some c => simpa [h, read] using decode_convert old new b

theorem upgrade_complete (a : A) :
    upgrade old new .afterSwitch (.inl (old.encode a)) = .inr (new.encode a) := by
  simp [upgrade, convert, old.roundtrip]

theorem read_restarts (stops : List Stop) (image : B ⊕ C) :
    read old new (stops.foldl (fun i s => upgrade old new s i) image) = read old new image := by
  induction stops generalizing image with
  | nil => rfl
  | cons s ss ih => rw [List.foldl_cons, ih, read_upgrade]

def chronological (P : Type) : SquareKit.Codec (List P) (List P) :=
  ⟨id, some, fun _ => rfl⟩

/-- A typed length frame detects truncation relative to its header.
It does not authenticate the data or protect against a rewritten header. -/
def newestFirst (P : Type) : SquareKit.Codec (List P) (Nat × List P) where
  encode xs := (xs.length, xs.reverse)
  decode p := if p.1 = p.2.length then some p.2.reverse else none
  roundtrip xs := by simp

open Publication
variable {P : Type}

theorem retry_after_upgrade [DecidableEq P] {before after : List (Event P)}
    {e : Record P} {s h} (run : s ∈ targetBehaviors (before ++ .acknowledge e :: after))
    (ready : s.cache = some h) (stops : List Stop) :
    let legacy := chronological (Record P)
    let current := newestFirst (Record P)
    let image := stops.foldl (fun i stop => upgrade legacy current stop i) (.inl h)
    (read legacy current image).map (fun xs => submit xs e .complete) =
      some ⟨.replayed, h⟩ := by
  dsimp only
  rw [read_restarts]
  exact congrArg some (retry_ack run ready .complete)

-- A non-compiler client keeps the order of its two decimal digits.
def digits : List (Record Nat) := [⟨7, 1, 4⟩, ⟨7, 2, 9⟩]

example :
    let a := chronological (Record Nat)
    let b := newestFirst (Record Nat)
    let image := upgrade a b .afterSwitch (upgrade a b .duringCopy (.inl digits))
    (read a b image).map (List.foldl (fun n r => 10 * n + r.payload) 0) = some 49 := by decide

example : (newestFirst Nat).decode (2, [4]) = none := by decide

end Durability.Upgrade
