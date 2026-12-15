import Examples.StyleRemoteWork
import Examples.StyleEvolutionCases

namespace StyleRepair.Publication.Remote
open Durability Durability.Publication Shared Evolution

-- An already retained answer and an in-flight offer. Neither needs
-- the original evaluator at retry time.
def frozen : Entry := ⟨7, 1, after, some [some .current, some (.fixed false)]⟩
def oldPacket : Packet :=
  ⟨after.scope, after.theme, [(.stamp, some .current), (.named, some (.fixed false))]⟩
def corrupt := { oldPacket with rows := [(.stamp, none), (.named, some (.fixed false))] }
def bothBad := { corrupt with scope := [] }

example : compact (saved newUse) = frozen ∧ expand oldPacket = expand (pack after) ∧
    process [frozen] newUse oldPacket .complete =
      ((.submitted .replayed, [frozen]), ⟨2,1,2,0,2⟩) := ⟨rfl, rfl, rfl⟩

example : spec [extract (saved newUse)] newUse (pack after) .complete =
      (.submitted .replayed, [extract (saved newUse)]) ∧
    (spec [extract (saved newUse)] newUse (offer after) .complete).1 ≠ .submitted .replayed := by
  have found : lookup newUse.key [extract (saved newUse)] =
      some (History.evaluate original newUse) := rfl
  exact ⟨retry_old _ found, (retry_iff _ found).not.mpr (by decide)⟩

example : (spec (oldBook.map extract) fresh (offer after) .complete).1 =
    .submitted .published :=
  fresh_offer (q := fresh) .complete (h := oldBook.map extract) rfl

example : (process [frozen] newUse bothBad .complete).2 = {} ∧
    (process [frozen] newUse corrupt .complete).2 = ⟨2,1,2,0,1⟩ := by decide

-- The order of the tests matters, including on an occupied key.
def offers : List Exact.Attempt :=
  [⟨newUse, oldPacket, .complete⟩,
   ⟨newUse, bothBad, .complete⟩,
   ⟨newUse, corrupt, .complete⟩,
   ⟨newUse, offer after, .complete⟩,
   ⟨conflict, oldPacket, .complete⟩,
   ⟨conflict, offer after, .complete⟩,
   ⟨fresh, oldPacket, .complete⟩,
   ⟨fresh, offer after, .beforeCommit⟩,
   ⟨fresh, offer after, .beforeAck⟩,
   ⟨fresh, offer after, .complete⟩]

def outcome := Exact.runAll deliver (oldBook.map compact) offers

example : outcome.1 =
    [.submitted .replayed, .refused .metadata, .refused .content, .refused .content,
     .refused .content, .submitted .conflict, .refused .content, .submitted .interrupted,
     .submitted .interrupted, .submitted .replayed] ∧
    outcome.2.map History.request = [prior, newUse, fresh] ∧
    outcome.2.map decode = (Exact.runAll spec (oldBook.map extract) offers).2 := by
  have eq := switch oldBook offers
  exact ⟨(congrArg Prod.fst eq).symm.trans (by decide), by decide, (congrArg Prod.snd eq).symm⟩

example : sparseRead outcome.2 newUse.key =
      some ([some .readStyle, some (.literal false)], [(0, .oldSpelling)]) ∧
    sparseRead outcome.2 fresh.key =
      some ([some .readStyle, some (.literal true)], [(0, .oldSpelling)]) := by
  unfold outcome
  rw [sparseRead_eq_spec, sparseRead_eq_spec]
  decide

def straddle (c : Cut) (w : Packet) :=
  let old := Shared.deliver [] newUse oldPacket c
  (old.1, (deliver (old.2.map compact) newUse w .complete).1)

example : straddle .beforeCommit oldPacket = (.submitted .interrupted, .refused .content) ∧
    straddle .beforeCommit (offer after) = (.submitted .interrupted, .submitted .published) ∧
    straddle .beforeAck oldPacket = (.submitted .interrupted, .submitted .replayed) ∧
    straddle .beforeAck (offer after) = (.submitted .interrupted, .refused .content) := by decide

theorem restart (xs : List Exact.Attempt) :
    sparseRead (Exact.runAll deliver [frozen] xs).2 newUse.key =
      some (report after (compile after)) := by
  obtain ⟨_, trace, ready⟩ := recovered_once (saved newUse)
  exact historical (q := newUse) trace ready xs

-- Retaining just the request key and capture cannot implement this
-- decision if either producer could have made the original commitment.
theorem no_capture_checker :
    ¬ ∃ decideRetry : Exact.Journal → Decision, ∀ f ∈ [original, Evolution.current],
      let h := [History.evaluate f newUse]
      decideRetry (h.map History.request) = (spec h newUse oldPacket .complete).1 := by
  rintro ⟨test, h⟩
  have old := h original List.mem_cons_self
  have now := h Evolution.current (List.mem_cons_of_mem _ List.mem_cons_self)
  exact (by decide :
    (spec [History.evaluate original newUse] newUse oldPacket .complete).1 ≠
    (spec [History.evaluate Evolution.current newUse] newUse oldPacket .complete).1) (old.symm.trans now)

def deep := repeated (('x',false) :: (List.replicate 62 ('z',false) ++ [('x',true)])) 16
def same := repeated late 16
def batch := [saved (request deep), saved ⟨8,1,same⟩].map compact

def work (q : Record Program) (w : Packet) := (process batch q w .complete).2

example : (shared deep).2 = 64 :=
  (shared_cost deep).trans (by decide)

example : batch.map (fun e => (e.payload.2.map List.length).getD 0) = [16, 0] ∧
    work (request deep) (pack deep) = ⟨64,1,64,0,16⟩ ∧
    work ⟨8,1,same⟩ (pack same) = ⟨64,2,64,64,16⟩ ∧
    work ⟨8,2,deep⟩ (offer deep) = ⟨64,2,0,64,16⟩ ∧
    work (request deep) (offer deep) = ⟨64,1,64,0,1⟩ := by decide

example : (deliver batch ⟨8,1,same⟩ (offer same) .complete).1 = .submitted .replayed ∧
    (deliver batch (request deep) (offer deep) .complete).1 = .refused .content ∧
    (deliver batch ⟨8,2,deep⟩ (offer deep) .complete).1 = .submitted .published := by decide

end StyleRepair.Publication.Remote
