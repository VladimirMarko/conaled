import Applications.Durability.NarrowOwner

/-! Check owner reuse, interrupted selection and recovery from lost replies. -/
namespace Durability.Narrow.Ownership
open Publication

def left : Root := ⟨8, encode ⟨false,1,[⟨0,0,0⟩]⟩⟩
def right : Root := ⟨9,encode ⟨false,1,[⟨0,1,127⟩]⟩⟩
def token : Ticket := ⟨8,1,(1,[⟨0,0,0⟩])⟩

private theorem genuine : capture left = some token := by decide

private theorem fork :
    let a := install (prepare left.disk) right.disk .complete
    let fresh := issue 10 left.disk
    let reused := {right with owner := left.owner}
    right.disk.rev = left.disk.rev ∧
    (recover a.2).bind (fun s => inspect s 1) = none ∧
    (recover right.disk).bind (fun s => inspect s 1) = some 127 ∧
    publish full token right .complete = (.stale,right.disk) ∧
    publish quick token right .complete = (.stale,right.disk) ∧
    publish quick token reused .complete = a ∧
    publish full token reused .complete = (.stale,right.disk) ∧
    fresh.1.disk = left.disk ∧
    publish full token fresh.1 .complete = (.stale,left.disk) ∧
    publish quick token fresh.1 .complete = (.stale,left.disk) := by decide

private theorem replacement (d : Disk) (cut : Window) :
    publish quick token (issue 11 d).1 cut = (.stale,d) ∧
    publish full token (issue 11 d).1 cut = (.stale,d) :=
  (revoked genuine (by decide : left.owner < 11) d cut).2

def diskOnly (t : Ticket) (r : Root) :=
  decide (t.expected.map Root.disk = some r.disk)

private theorem equal_contents :
    let peer := (issue 9 left.disk).1
    let reset := (issue 11 left.disk).1
    (publish diskOnly token peer .complete).1 = .switched ∧
    (publish full token peer .complete).1 = .stale ∧
    (publish quick token reset .complete).1 = .stale ∧
    (publish quick token (issue 8 left.disk).1 .complete).1 = .switched ∧
    (publish full token (issue 8 left.disk).1 .complete).1 = .switched ∧
    runDisk left.disk (.get 0) = some ((none,.value (some 0)),left.disk) := by decide

def replayed : Cmd := .submit ⟨⟨0,0,0⟩,.complete⟩
def rival : Cmd := .submit ⟨⟨0,1,127⟩,.beforeAck⟩

private theorem valid_start : recover left.disk = some ⟨false,1,[⟨0,0,0⟩]⟩ := by decide

def here (cs : List Cmd) := Root.mk left.owner (encode (replies ⟨false,1,[⟨0,0,0⟩]⟩ cs).2)

private theorem later (cs : List Cmd) : Later left (here cs) :=
  fun _ => ⟨_,cs,valid_start,rfl⟩

private theorem compare (cs : List Cmd) (cut : Window) :
    publish quick token (here cs) cut = publish full token (here cs) cut :=
  procedures genuine (later cs) cut

private theorem interruption :
    let stopped := publish quick token left .staged
    let ack := publish quick token (here [replayed]) .lost
    let current := Root.mk left.owner ack.2
    stopped = (.lost,left.disk) ∧
    (publish quick token ⟨8,stopped.2⟩ .complete).1 = .switched ∧
    (publish quick token (here [rival]) .complete).1 = .stale ∧
    ack.1 = .lost ∧
    publish quick token current .complete = (.stale,ack.2) ∧
    replay ack.2 [.change none .complete,replayed,.get 0] =
      some ([(none,.already),(none,.submitted .replayed),(none,.value (some 0))],ack.2) := by decide

private theorem any_future (cs : List Cmd) :
    let t := publish quick token left .lost
    let v := replies ⟨true,2,[⟨0,0,0⟩]⟩ cs
    ∃ d, replay t.2 cs = some (v.1,d) ∧ recover d = some v.2 ∧
      ∀ k, (recover d).bind (fun y => inspect y k) = inspect v.2 k :=
  (continuation genuine valid_start (quick_iff genuine (later [])) .lost cs).2.2

/-- Success of disk equality, full and short guards on one genuine draft. -/
def admissions : List (Bool × Bool × Bool) :=
  let ack := publish quick token left .lost
  [left, here [replayed], here [rival], ⟨8,ack.2⟩, right, {right with owner := 8},
   (issue 11 left.disk).1, (issue 8 left.disk).1].map fun z =>
    (diskOnly token z,full token z,quick token z)

private theorem decisions :
    admissions = [(true,true,true),(true,true,true),(false,false,false),(false,false,false),
      (false,false,false),(false,false,true),(true,false,false),(true,true,true)] := by decide

end Durability.Narrow.Ownership
