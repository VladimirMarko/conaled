import Applications.Durability.NarrowSwitch

/-! Admission boundaries and counterexamples for the two-key journal. -/
namespace Durability.Narrow.Cases
open Upgrade Publication

private theorem limits : (ready [⟨0,1,-128⟩,⟨0,0,127⟩]).isSome ∧
    ready [⟨0,0,128⟩] = none ∧ ready [⟨0,0,0⟩,⟨0,0,0⟩] = none := by decide

private theorem invalid : recover ⟨true,1,.bytes (2,[⟨0,0,0⟩])⟩ = none ∧
    recover ⟨true,1,.bytes (1,[⟨0,0,7⟩])⟩ = none ∧
    recover ⟨true,1,.old []⟩ = none := by decide

def zero : State := ⟨false,71,[]⟩
def lost : Offer := ⟨⟨0,0,0⟩,.beforeAck⟩

private theorem guard :
    runDisk (encode zero) (.change (some lost) .complete) =
      some ((some (.submitted .interrupted),.stale),encode ⟨false,72,[lost.row]⟩) := by decide

/-- Broken protocol that compares no revision before publishing. -/
def unchecked (draft : Draft) (t : Disk) :=
  match draft with
  | .staged _ f => (⟨true,t.rev+1,.bytes f⟩ : Disk)
  | _ => t

def initial : State := ⟨false,0,[]⟩

private theorem dropped :
    let d := encode initial
    let t := encode (offer initial lost).2
    let b := unchecked (prepare d) t
    (recover t).bind (fun s => inspect s 0) = some 0 ∧
    (recover b).bind (fun s => inspect s 0) = none ∧
    (runDisk t (.submit {lost with cut := .complete})).map Prod.fst =
      some (none,.submitted .replayed) ∧
    (runDisk b (.submit {lost with cut := .complete})).map Prod.fst =
      some (none,.submitted .published) := by decide

private theorem split_tag :
    let d := encode initial
    let t := (install (prepare d) d .lost).2
    recover {d with active := t.active} = none ∧
    recover {t with active := d.active} = none ∧
    recover t = some ⟨true,1,[]⟩ := by decide

inductive Origin where
  | lab
  | field

def observed (x : Row × Origin) : Disk := encode ⟨false,1,[x.1]⟩

theorem no_origin :
    ¬ ∃ f : Disk → Nat × Nat → Option Origin,
      ∀ (e : Row) (i : Origin), Valid true [e] → f (observed (e,i)) e.key = some i := by
  rintro ⟨f,h⟩
  have a := h lost.row .lab (by decide)
  have b := h lost.row .field (by decide)
  have eq := a.symm.trans b
  cases eq

private theorem end_points :
    let d := encode ⟨true,2,[⟨0,0,-128⟩]⟩
    (runDisk d (.submit ⟨⟨0,0,128⟩,.complete⟩)).map Prod.fst =
      some (none,.submitted .conflict) ∧
    (runDisk d (.submit ⟨⟨0,1,128⟩,.complete⟩)).map Prod.fst = some (none,.refused) := by decide

private theorem ordered {xs : Rows} {f : Frame} (e : ready xs = some f) (cs : List Cmd) :
    xs.length ≤ 2 ∧
    let u := replies ⟨true,72,xs⟩ cs
    ∃ t, replay ⟨true,72,.bytes f⟩ cs = some (u.1,t) ∧ recover t = some u.2 ∧
      ∀ k, (recover t).bind (fun z => inspect z k) = inspect u.2 k :=
  ⟨at_most_two ((ready_iff xs).mp (by rw [e]; rfl)),resume (ready_recovers 72 e) cs⟩

private theorem frame_order :
    ready [⟨0,1,-128⟩,⟨0,0,127⟩] = some (2,[⟨0,0,127⟩,⟨0,1,-128⟩]) ∧
    ready [⟨0,1,-129⟩,⟨0,0,127⟩] = none := by decide

private theorem malformed :
    let reject := fun d => runDisk d (.change none .complete) = none
    reject ⟨true,1,.bytes (0,[⟨0,0,0⟩])⟩ ∧ reject ⟨false,0,.old [⟨1,0,0⟩]⟩ ∧
    reject ⟨false,3,.old [⟨0,2,0⟩]⟩ ∧ reject ⟨false,7,.old [⟨0,1,7⟩]⟩ ∧
    reject ⟨true,1,.bytes (2,[⟨0,0,0⟩,⟨0,0,127⟩])⟩ := by decide

private theorem lost_switch :
    replay (encode initial) [.change none .lost,.submit ⟨⟨0,0,127⟩,.complete⟩,
        .change none .complete,.get 0] =
      some ([(none,.lost),(none,.submitted .published),(none,.already),(none,.value (some 127))],
        encode ⟨true,2,[⟨0,0,127⟩]⟩) := by decide

private theorem same_lost_reply :
    let retry : Row := ⟨0,1,128⟩
    let play := fun c => replay (encode initial)
      [.change (some ⟨retry,c⟩) .complete,.submit ⟨retry,.complete⟩]
    play .beforeCommit =
      some ([(some (.submitted .interrupted),.switched),(none,.refused)],encode ⟨true,1,[]⟩) ∧
    play .beforeAck =
      some ([(some (.submitted .interrupted),.stale),(none,.submitted .replayed)],
        encode ⟨false,1,[retry]⟩) := by decide

-- A matching counter in a different journal does not bind the draft.
private theorem other_owner :
    let a := encode ⟨false,1,[⟨0,0,0⟩]⟩
    let b := encode ⟨false,1,[⟨0,1,127⟩]⟩
    let t := install (prepare a) b .complete
    a.rev = b.rev ∧ t.1 = .switched ∧
    (recover t.2).bind (fun s => inspect s 1) = none ∧
    (recover b).bind (fun s => inspect s 1) = some 127 := by decide

private theorem wrong_order :
    let a := encode ⟨true,3,[⟨0,0,0⟩,⟨0,1,127⟩]⟩
    let b := encode ⟨true,3,[⟨0,1,127⟩,⟨0,0,0⟩]⟩
    let read := fun d k => (recover d).bind (fun s => inspect s k)
    read a 0 = read b 0 ∧ read a 1 = read b 1 ∧ recover a ≠ recover b := by decide

private theorem checked_install {d : Disk} {s : State} (h : recover d = some s)
    (o : Option Offer) (c : Window) :
    let t := (race s o).2
    let p := install (prepare d) (encode t) c
    let r := installRef s t c
    p.1 = r.1 ∧ recover p.2 = some r.2 := by
  obtain ⟨v,rfl⟩ := canonical h
  obtain ⟨ok,e⟩ := install_spec v o c
  dsimp only
  rw [e]
  exact ⟨rfl,recover_encode ok⟩

end Durability.Narrow.Cases
