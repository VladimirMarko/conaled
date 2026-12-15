import Applications.Durability.Upgrade

/-! A conditional change from chronological integer records to a
length-framed reversed list of signed bytes. The reader tag is separate
from the body to make partial publication detectable. -/
namespace Durability.Narrow
open Upgrade Publication

abbrev Row := Record Int
abbrev Rows := List Row

def narrow (r : Record Int) : Record Int8 := ⟨r.session,r.id,.ofInt r.payload⟩
def wide (r : Record Int8) : Record Int := ⟨r.session,r.id,r.payload.toInt⟩

abbrev Fits (i : Int) : Prop := -128 ≤ i ∧ i < 128

theorem exact_cast (r : Record Int) : wide (narrow r) = r ↔ Fits r.payload := by
  obtain ⟨s,k,i⟩ := r
  simp only [wide,narrow,Record.mk.injEq,true_and,Fits]
  constructor
  · intro e
    exact e ▸ And.intro (Int8.le_toInt (.ofInt i)) (Int8.toInt_lt (.ofInt i))
  · exact fun h => Int8.toInt_ofInt_of_le h.1 h.2

theorem exact_rows (xs : List (Record Int)) :
    (xs.map narrow).map wide = xs ↔ ∀ x ∈ xs, Fits x.payload := by
  induction xs with
  | nil => simp
  | cons e xs ih => simp only [List.map_cons,List.cons.injEq,exact_cast,ih,List.forall_mem_cons]

abbrev Supported (e : Row) :=
  e.session = 0 ∧ e.id < 2 ∧ e.payload ∈ [-129,-128,0,127,128]

def Legal (active : Bool) (e : Row) :=
  Supported e ∧ (active = true → Fits e.payload)

instance (a : Bool) (e : Row) : Decidable (Legal a e) := by unfold Legal; infer_instance

def Valid (active : Bool) (xs : Rows) :=
  (xs.map Record.key).Nodup ∧ ∀ e ∈ xs, Legal active e

instance (a : Bool) (xs : Rows) : Decidable (Valid a xs) := by unfold Valid; infer_instance

theorem at_most_two {xs : Rows} (h : Valid a xs) : xs.length ≤ 2 := by
  have subset : xs.map Record.key ⊆ [(0,0),(0,1)] := by
    intro k mem
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨s,i,_⟩ := (h.2 e m).1
    simp [Record.key,s]
    omega
  simpa using List.Nodup.length_le_of_subset h.1 subset

/-- Check the full signed round trip before emitting the frame. -/
def ready (xs : Rows) :=
  if Valid false xs ∧ (xs.map narrow).map wide = xs then
    some ((newestFirst (Record Int8)).encode (xs.map narrow))
  else none

theorem ready_iff (xs : Rows) : (ready xs).isSome ↔ Valid true xs := by
  have c : (ready xs).isSome ↔ Valid false xs ∧ (xs.map narrow).map wide = xs := by
    unfold ready
    split <;> simp_all only [Option.isSome_some,Option.isSome_none,Bool.false_eq_true]; tauto
  rw [c,exact_rows]
  constructor
  · rintro ⟨⟨nd,g⟩,f⟩
    exact ⟨nd,fun e m => ⟨(g e m).1,fun _ => f e m⟩⟩
  · rintro ⟨nd,g⟩
    exact ⟨⟨nd,fun e m => ⟨(g e m).1,by simp⟩⟩,fun e m => (g e m).2 rfl⟩

abbrev Frame := Nat × List (Record Int8)

inductive Body where
  | old (xs : Rows)
  | bytes (f : Frame)
  deriving DecidableEq

structure Disk where
  active : Bool
  rev : Nat
  body : Body
  deriving DecidableEq

structure State where
  active : Bool
  rev : Nat
  rows : Rows
  deriving DecidableEq

def decode (active : Bool) : Body → Option Rows
  | .old xs => if active then none else some xs
  | .bytes f => if active then ((newestFirst (Record Int8)).decode f).map (List.map wide) else none

def recover (d : Disk) : Option State := do
  let xs ← decode d.active d.body
  if Valid d.active xs then some ⟨d.active,d.rev,xs⟩ else none

/-- Only valid states in the selected phase round-trip without loss. -/
def encode (s : State) : Disk :=
  ⟨s.active,s.rev,if s.active then .bytes ((newestFirst (Record Int8)).encode (s.rows.map narrow))
    else .old s.rows⟩

theorem recover_encode {s : State} (h : Valid s.active s.rows) : recover (encode s) = some s := by
  obtain ⟨a,i,xs⟩ := s
  cases a
  · exact ite_eq_left h
  · have same := (exact_rows xs).mpr fun e m => (h.2 e m).2 rfl
    simp only [recover,encode,decode,ite_true,SquareKit.Codec.roundtrip,Option.map_some,same,
      Option.bind_eq_bind,Option.bind_some]
    exact ite_eq_left h

theorem ready_recovers {xs : Rows} (rev : Nat) {f : Frame} (e : ready xs = some f) :
    recover ⟨true,rev,.bytes f⟩ = some ⟨true,rev,xs⟩ := by
  have h := (ready_iff xs).mp (by rw [e];rfl)
  unfold ready at e
  split at e
  · cases e
    exact recover_encode (s := ⟨true,rev,xs⟩) h
  · contradiction

theorem canonical {d : Disk} {s : State} (h : recover d = some s) :
    Valid s.active s.rows ∧ d = encode s := by
  obtain ⟨active,rev,body⟩ := d
  cases active <;> cases body
  · simp only [recover,decode,Bool.false_eq_true,ite_false,Option.bind_eq_bind,Option.bind_some] at h
    split at h
    · cases h; exact ⟨by assumption,rfl⟩
    · contradiction
  · contradiction
  · contradiction
  · rename_i f
    rcases f with ⟨n,ys⟩
    simp only [recover,decode,Upgrade.newestFirst,ite_true,Option.bind_eq_bind] at h
    split at h
    · rename_i he
      subst n
      simp only [Option.map_some,Option.bind_some] at h
      split at h
      · cases h
        refine ⟨by assumption,?_⟩
        have same : narrow ∘ wide = id := by
          funext x
          cases x
          simp [wide,narrow]
        simp [encode,Upgrade.newestFirst,same]
      · contradiction
    · contradiction

end Durability.Narrow
