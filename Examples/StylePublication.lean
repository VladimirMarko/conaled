import Applications.Durability.Upgrade
import Examples.StyleRepairs

/-! Resolution is acknowledged. Lowering and diagnostic views are disposable.
Two producers can deliver arbitrary typed messages to the same owner. -/
namespace StyleRepair.Publication

open Durability Durability.Publication Incremental.Pass

abbrev IR := Option Resolved
abbrev Pair := Query × IR
abbrev Saved := Receipt discover resolve
abbrev Log := List (Record Saved)
abbrev Offer := List Pair ⊕ (Nat × List Pair)

structure Host where
  workspace : Nat
  modern : Bool
  deriving DecidableEq, Repr

structure Delivery where
  sender : Host
  data : Offer
  deriving DecidableEq, Repr

def send (host : Host) (p : Program) : Delivery :=
  let pairs := produce discover resolve p
  ⟨host, if host.modern then .inr ((Upgrade.newestFirst Pair).encode pairs) else .inl pairs⟩

inductive Decision where
  | malformed | refused (reason : Refusal) | submitted (status : Status)
  deriving DecidableEq, Repr

/-- The owner supplies the intended snapshot and identity. Neither the
workspace nor the producer's choice of wire format authorizes reuse. -/
def receive (h : Log) (q : Record Program) (d : Delivery) (cut : Cut) : Decision × Log :=
  match Upgrade.read (Upgrade.chronological Pair) (Upgrade.newestFirst Pair) d.data with
  | none => (.malformed, h)
  | some pairs =>
    match admitRows discover resolve q pairs with
    | .error reason => (.refused reason, h)
    | .ok e =>
      let result := submit h e cut
      (.submitted result.status, result.history)

def saved := localResult discover resolve

theorem receive_send (h : Log) (q : Record Program) (host : Host) (cut : Cut) :
    receive h q (send host q.payload) cut =
      (.submitted (submit h (saved q) cut).status, (submit h (saved q) cut).history) := by
  have ok := (admitted_iff discover resolve q _ (saved q)).mpr ⟨rfl, rfl⟩
  cases he : host.modern <;>
    simp [receive, send, he, Upgrade.read, Upgrade.chronological, ok, SquareKit.Codec.roundtrip]

def retained (s : Saved) : List (Row Query IR) :=
  s.rows.map fun r => ⟨r.1, r.2, .cold⟩

theorem retained_sound (s : Saved) : Sound resolve (retained s) := by
  intro row mem
  simp [retained, s.valid, produce] at mem
  obtain ⟨k, _, rfl⟩ := mem
  rfl

structure Run where
  resolution : List (Row Query IR)
  lowering : List (Row IR (Option Code))
  deriving Repr

def Run.blocks (r : Run) := r.lowering.map Row.result
def Run.counts (r : Run) :=
  (count (r.resolution.map Row.action), count (r.lowering.map Row.action))

/-- Candidate rows may have been prepared for a different request. -/
def build (p : Program) (previous : Run) : Run :=
  let a := scan resolve (discover p) previous.resolution
  let b := scan emit (a.map Row.result) previous.lowering
  ⟨a, b⟩

def cold : Run := ⟨[], []⟩
def restore (s : Saved) : Run := ⟨retained s, []⟩

def Run.Sound (r : Run) : Prop :=
  Incremental.Pass.Sound resolve r.resolution ∧ Incremental.Pass.Sound emit r.lowering

theorem cold_sound : cold.Sound := by simp [Run.Sound, cold, Incremental.Pass.Sound]

theorem restore_sound (s : Saved) : (restore s).Sound :=
  ⟨retained_sound s, by simp [restore, Incremental.Pass.Sound]⟩

theorem build_correct (p : Program) {old : Run} (h : old.Sound) :
    (build p old).Sound ∧ (build p old).blocks = compile p := by
  have a := scan_valid resolve (discover p) _ h.1
  have b := scan_valid emit ((scan resolve (discover p) old.resolution).map Row.result) _ h.2
  exact ⟨⟨a.1, b.1⟩, b.2.trans (congrArg (List.map emit) a.2)⟩

theorem from_saved (p : Program) (s : Saved) :
    let blocks := (build p (restore s)).blocks
    report p blocks = report p (compile p) ∧
    ∀ style, execute p.service style blocks = direct p style := by
  dsimp only
  rw [(build_correct p (restore_sound s)).2]
  exact ⟨rfl, execute_compile p⟩

/-- A historical query uses the original snapshot regardless of current
editor contents. A new build may instead seed repair with those rows. -/
def replay (h : Log) (key : Nat × Nat) :=
  (lookup key h).map fun e =>
    let p := e.payload.input
    report p (build p (restore e.payload)).blocks

theorem replay_ack {before after : List (Event Saved)} {q : Record Program} {s h}
    (run : s ∈ targetBehaviors (before ++ .acknowledge (saved q) :: after))
    (ready : s.cache = some h) :
    replay h q.key = some (report q.payload (compile q.payload)) := by
  unfold replay
  have found : lookup q.key h = some (saved q) := lookup_ack run ready
  rw [found]
  exact congrArg some (from_saved q.payload (saved q).payload).1

/-- An arbitrary sender either leaves history alone on validation failure,
or takes a legal protocol path for exactly the owner's canonical request. -/
theorem receive_spec (h : Log) (q : Record Program) (d : Delivery) (cut : Cut) :
    let t := receive h q d cut
    match t.1 with
    | .submitted status =>
      Interaction.Events.Interpret SpecStep (events h (saved q) cut status) (idle h) (idle t.2)
    | _ => t.2 = h := by
  simp only [receive]
  cases Upgrade.read (Upgrade.chronological Pair) (Upgrade.newestFirst Pair) d.data with
  | none => rfl
  | some rows =>
    dsimp only
    cases eq : admitRows discover resolve q rows with
    | error => rfl
    | ok e =>
      have he := ((admitted_iff discover resolve q rows e).mp eq).2
      subst e
      exact submit_spec h (saved q) cut

/-- A target without a service opcode accepts only self-contained code,
including in branches not taken on the current input. -/
def portable : Code → Bool
  | .invoke => false
  | .test t e => portable t && portable e
  | _ => true

def offline (style : Bool) (bs : List (Option Code)) : Option (Option (List Bool)) :=
  if bs.all (fun b => b.all portable) then some (execute false style bs) else none

theorem portable_run (c : Code) (service style : Bool) (h : portable c = true) :
    run false style c = run service style c := by
  induction c with
  | test a b ih jh =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp [run, ih ha, jh hb]
  | invoke => contradiction
  | _ => rfl

theorem offline_correct (bs : List (Option Code)) (service style : Bool)
    (h : bs.all (fun b => b.all portable) = true) :
    offline style bs = some (execute service style bs) := by
  simp only [offline, h, ite_true]
  apply congrArg some
  unfold execute
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hb, hs⟩ := Bool.and_eq_true_iff.mp h
    cases b with
    | none => rfl
    | some c => simp [List.mapM_cons, portable_run c service style hb, ih hs]

end StyleRepair.Publication
