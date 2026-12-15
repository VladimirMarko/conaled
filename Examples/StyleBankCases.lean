import Examples.StyleBank
import Examples.StyleHandoffCases

namespace StyleRepair.Publication.Bank
open Durability Durability.Publication SnapshotBanks Evolution Handoff

def disk := start (.first captures)
def switchAt (c : Stop) : Request := (.activate job,c)
def later (c : Stop) : Request := (.offer fresh (Remote.offer after),c)

def boundary (i : Nat) :=
  let a := switchAt (.interrupt i)
  let (reply,d) := send disk a
  (reply,d.root.header,(d.cells (!d.selected)).header,(operations disk a).length,
    (send d (switchAt .finish)).1)

theorem valid : Valid disk (.first oldBook) := initial oldBook

example (i : Nat) :
    (send disk (switchAt (.interrupt i))).2.root =
      if i < 7 then disk.root else image (.last (Switch.align captures)) := by
  exact cut_root disk (image (.last (Switch.align captures))) false i

example : boundary 6 = (some .interrupted,false,true,6,some .switched) ∧
    boundary 7 = (some .interrupted,true,false,7,some .already) := by
  exact ⟨by decide,by decide⟩

-- A mismatched tag is distinct from an inadmissible preparation job.
def torn : Disk := ⟨fun _ => {disk.root with header := true},false⟩
def stale : Request := (.activate (prepare [newUse,prior]),.finish)

example : (reload torn).isNone ∧ (send torn (switchAt .finish)).1 = none ∧
    (send disk stale).1 = some .stale ∧
    (operations disk stale).length = 0 ∧ (send disk stale).2.root = disk.root := by decide

def scenario : List Request :=
  [stale, switchAt (.interrupt 6), switchAt (.interrupt 7),
   later (.interrupt 8), later (.interrupt 9), switchAt .finish,
   later .finish, (.offer newUse Remote.oldPacket,.finish),
   (.offer fresh Remote.oldPacket,.finish), (.offer newUse Remote.bothBad,.finish)]

def result := run send disk scenario

example : result.1 = (run reference (.first oldBook) scenario).1.map some ∧
    ∀ k, read result.2 k = some (inspectFull (run reference (.first oldBook) scenario).2 k) :=
  ⟨(valid.history scenario).1,valid.read_eq scenario⟩

example : result.1 =
    [some .stale,some .interrupted,some .interrupted,
     some (.decision (.submitted .interrupted)),some (.decision (.submitted .interrupted)),
     some .already,some (.decision (.submitted .replayed)),some (.decision (.submitted .replayed)),
     some (.decision (.refused .content)),some (.decision (.refused .metadata))] := by decide

example : read result.2 newUse.key =
      some (some ([some .readStyle,some (.literal false)],[(0,.oldSpelling)])) ∧
    read result.2 fresh.key =
      some (some ([some .readStyle,some (.literal true)],[(0,.oldSpelling)])) :=
  ⟨by decide,by decide⟩

-- Unconditionally reinstalling the first activation image loses a
-- later commitment, even though it was once a complete valid image.
def unsafeRetry := start (.last (Switch.align captures))

example : read unsafeRetry fresh.key = some none ∧
    (send unsafeRetry (later .finish)).1 = some (.decision (.submitted .published)) ∧
    (send result.2 (later .finish)).1 = some (.decision (.submitted .replayed)) :=
  ⟨by decide,by decide,by decide⟩

def costs (d : Disk) : List Request → List (Nat × Nat)
  | [] => []
  | x :: xs => (d.root.items.length,(operations d x).length) :: costs (send d x).2 xs

example : costs disk scenario =
    [(2,0),(2,6),(2,7),(2,8),(2,9),(3,0),(3,0),(3,0),(3,0),(3,0)] := by decide

example (n : Nat) : (operations disk (switchAt (.interrupt n))).length = min n 7 := by
  have ok : reload disk = some (.first captures) := decode_image (.first captures)
  exact work disk (switchAt (.interrupt n)) _ ok

example (xs : List Request) (a : Request) :
    let d := (run send disk xs).2
    Allowed ⟨d, empty false⟩ (operations d a) ∧
      (send d a).2 = ((operations d a).foldl primitive ⟨d,empty false⟩).disk :=
  ⟨operations_allowed ..,operations_eq ..⟩

-- An old writer can append after a failed activation. Retrying it
-- must revalidate against that larger selected journal.
def race : List Request :=
  [switchAt (.interrupt 4), (.offer fresh Remote.oldPacket,.interrupt 9),
   switchAt .finish, (.offer fresh Remote.oldPacket,.finish), later .finish]

example : (run send disk race).1 =
    [some .interrupted,some (.decision (.submitted .interrupted)),some .switched,
      some (.decision (.submitted .replayed)),some (.decision (.refused .content))] ∧
    costs disk race = [(2,4),(2,9),(3,9),(3,0),(3,0)] := ⟨by decide,by decide⟩

example (g : Switch.Flags) :
    decode (image (.last g)) = some (.last g) := (decode_iff ..).mpr rfl

end StyleRepair.Publication.Bank
