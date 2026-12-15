import Examples.StyleResidual
import Examples.StyleRemoteCases

namespace StyleRepair.Publication.Evidence
open Durability Durability.Publication Evolution Incremental.Future

example : Refines (fun _ : Bool => ()) (outcomes prior ∘ produced before) ∧
    ¬ Refines (fun _ : Bool => ()) (outcomes newUse ∘ produced after) :=
  ⟨(no_bit_iff prior).mpr (by decide), (no_bit_iff newUse).not.mpr (by decide)⟩

example : Refines (residual Remote.deep)
    (outcomes ⟨8,0,Remote.deep⟩ ∘ produced Remote.deep) :=
  (minimal _ _).mpr fun _ _ eq => eq

-- The first two captures are original commitments. The third was
-- made under the current rule, on exactly the second input.
def mixedTags : History.Archive Program Bool :=
  [⟨7,0,before,true⟩, ⟨7,1,after,true⟩, ⟨7,2,after,false⟩]

def bits := mixedTags.map convert
def extra : Record Program := ⟨7,3,after⟩
def mixedAttempts : List Exact.Attempt := Remote.offers ++
  [⟨extra,Remote.offer after,.beforeAck⟩, ⟨extra,Remote.offer after,.complete⟩]

def resumed := Exact.runAll (deliver recover false) bits mixedAttempts

example : bits.map (·.payload.2) = [false,true,false] ∧
    resumed.1 = (Exact.runAll Remote.spec (mixedTags.map (decode produced)) mixedAttempts).1 ∧
    resumed.2.map (·.payload.2) = [false,true,false,false] := by
  exact ⟨by decide, (congrArg Prod.fst (switch mixedTags mixedAttempts)).symm, by decide⟩

example : read recover resumed.2 newUse.key =
      some ([some .readStyle, some (.literal false)], [(0, .oldSpelling)]) ∧
    read recover resumed.2 fresh.key =
      some ([some .readStyle, some (.literal true)], [(0, .oldSpelling)]) := by
  unfold resumed bits
  rw [reports, reports]
  decide

-- This owner starts with a hand-written flag and no old resolver.
def oneFlag : History.Archive Program Bool := [⟨7,1,after,true⟩]

example : fromValues (keep newUse (Remote.oldPacket.rows.map Prod.snd)) =
    ⟨7,1,after,true⟩ := by decide

example (h : History.Archive Program Bool) :
    (h.map (decode produced)).map fromValues = h.map convert := by
  simp [List.map_map, Function.comp_def, fromValues_eq]

example : deliver recover false oneFlag newUse Remote.oldPacket .complete =
    (.submitted .replayed, oneFlag) ∧
    deliver recover false oneFlag newUse (Remote.offer after) .complete =
    (.refused .content, oneFlag) ∧
    deliver recover false oneFlag conflict Remote.oldPacket .complete =
    (.refused .content, oneFlag) ∧
    deliver recover false oneFlag conflict (Remote.offer after) .complete =
    (.submitted .conflict, oneFlag) := by decide

example : check Remote.deep = (false,65) ∧ residual Remote.deep true = true ∧
    (Remote.shared Remote.deep).2 = 64 ∧
    (recover Remote.deep true).length = 16 ∧
    recover Remote.deep true = original Remote.deep := by
  refine ⟨by decide, by decide, (Remote.shared_cost _).trans (by decide), by decide, ?_⟩
  exact recover_eq Remote.deep true

def dual : Program := { after with lines := [⟨.named,[]⟩, ⟨.theme,[]⟩], theme := (true,true) }
def dualKey : Record Program := ⟨0,0,dual⟩

theorem four {W : Type} (code : Choice → W) :
    Refines code (outcomes dualKey ∘ produceTwo dual) ↔ Function.Injective code := by
  have len (a : Choice) : (produceTwo dual a).length = (view dualKey.payload.lines).length := by
    rw [produceTwo, List.length_map, produced_length]
    rfl
  rw [sufficient_iff dualKey _ len]
  have inj : ∀ a b : Choice, produceTwo dual a = produceTwo dual b → a = b := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact ⟨fun h a b eq => inj a b (h eq), fun h _ _ eq => congrArg _ (h eq)⟩

theorem no_single_bit (code : Choice → Bool) :
    ¬ Refines code (outcomes dualKey ∘ produceTwo dual) := by
  rw [four]
  intro inj
  have ne (a b : Choice) (h : a ≠ b) : code a ≠ code b := h ∘ @inj a b
  have impossible : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False := by decide
  exact impossible _ _ _ (ne (false,false) (false,true) (by decide))
    (ne _ (true,false) (by decide)) (ne _ _ (by decide))

example : Refines (convertTwo dual) (outcomes dualKey ∘ produceTwo dual) := by
  rw [sufficient_iff dualKey _ (fun a => by rw [produceTwo, List.length_map, produced_length]; rfl),
    ← decoder_iff]
  exact ⟨recoverTwo dual, recoverTwo_eq _⟩

def codes : List Choice := [(true,false), (true,true), (false,false), (false,true)]
def single (v : Choice) : History.Archive Program Choice := [⟨0,0,dual,convertTwo dual v⟩]
def dualPacket (v : Choice) := packet dual (produceTwo dual v)
def table := codes.map fun a =>
  (read recoverTwo (single a) dualKey.key, codes.map fun b =>
    (deliver recoverTwo (false,false) (single a) dualKey (dualPacket b) .complete).1)

example (a : Choice) (xs : List Exact.Attempt) :
    let t := Exact.runAll (deliver recoverTwo (false,false)) (single a) xs
    Exact.runAll Remote.spec [keep dualKey (produceTwo dual a)] xs =
      (t.1,t.2.map (decode recoverTwo)) := by
  have eq : (single a).map (decode recoverTwo) = [keep dualKey (produceTwo dual a)] := by
    simp [single, decode, History.request, dualKey, recoverTwo_eq]
  rw [← eq]
  exact history recoverTwo _ recoverTwo_now _ _

example (a : Bool) :
    report dual ((produceTwo dual (a,true)).map emit) =
      report dual ((produceTwo dual (a,false)).map emit) := by
  rw [same_blocks]

example (a : Choice) (xs : List Exact.Attempt) (k : Nat × Nat) :
    read recoverTwo (Exact.runAll (deliver recoverTwo (false,false)) (single a) xs).2 k =
      display (Exact.runAll Remote.spec [keep dualKey (produceTwo dual a)] xs).2 k := by
  rw [read_history recoverTwo _ recoverTwo_now]
  simp [single, decode, History.request, dualKey, recoverTwo_eq]

example :
    read recoverTwo (single (true,false)) dualKey.key =
      read recoverTwo (single (true,true)) dualKey.key ∧
    (deliver recoverTwo (false,false) (single (true,false)) dualKey (dualPacket (true,true))
      .complete).1 = .refused .content ∧
    (deliver recoverTwo (false,false) (single (true,true)) dualKey (dualPacket (true,true))
      .complete).1 = .submitted .replayed := by decide

end StyleRepair.Publication.Evidence
