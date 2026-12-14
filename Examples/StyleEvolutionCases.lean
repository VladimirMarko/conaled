import Examples.StyleEvolutionLog
import Examples.StyleBatchCases

namespace StyleRepair.Publication.Evolution
open Durability Durability.Publication Shared

-- A snapshot that does not look up x can migrate. The next edit appends
-- a use without touching the conflicting bindings.
def before : Program :=
  { lines := [⟨.upper, ['é']⟩], scope := [('x',false), ('x',true)] }
def after : Program := { before with lines := before.lines ++ [⟨.named, []⟩] }
def prior : Record Program := ⟨7, 0, before⟩
def newUse : Record Program := ⟨7, 1, after⟩
def fresh : Record Program := ⟨7, 2, after⟩

example : original before = current before ∧ original after ≠ current after ∧
    (original after).map emit ≠ (current after).map emit :=
  ⟨(check_iff _).mp (by decide), (check_iff _).not.mp (by decide),
    (blocks_iff _).not.mpr (by decide)⟩

example : diagnostics 0 after.lines ((original after).map emit) =
      diagnostics 0 after.lines ((current after).map emit) ∧
    diagnostics 0 after.lines ((current after).map emit) = [(0, .oldSpelling)] ∧
    execute false true (compile after) = some [true,false] ∧
    execute false true ((current after).map emit) = some [true,true] :=
  ⟨same_diagnostics _, by decide, execute_compile after true, execute_current after true⟩

def oldBook := [saved prior, saved newUse]
def captures : Exact.Journal := [prior, newUse]
def conflict : Record Program := { newUse with payload := { after with service := true } }

def attempts : Requests :=
  [(newUse, .complete), (conflict, .complete), (fresh, .beforeCommit),
   (fresh, .beforeAck), (fresh, .complete)]

def mixed := History.run (History.send current) (oldBook.map extract) attempts
def sparse := History.run (History.send deferred) (oldBook.map compact) attempts

example : migrate [prior] = some [prior] ∧ migrate captures = none ∧
    (oldBook.map compact).map (fun e => e.payload.2.isSome) = [false, true] := by decide

-- An approval for [prior] cannot cover an append racing the switch.
example : (submit [prior] newUse .beforeAck).history = captures ∧
    ¬ History.Compatible current (captures.map (History.evaluate original)) :=
  ⟨rfl, (migrate_iff _).not.mp (by decide)⟩

example : mixed.1 = [.replayed, .conflict, .interrupted, .interrupted, .replayed] ∧
    mixed.2.map History.request = [prior, newUse, fresh] ∧
    sparse.1 = mixed.1 ∧ sparse.2.map decode = mixed.2 := by
  have h : mixed = (sparse.1, sparse.2.map decode) := sparse_history oldBook attempts
  exact ⟨by decide, by decide, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩

example : display mixed.2 newUse.key =
      some ([some .readStyle, some (.literal false)], [(0, .oldSpelling)]) ∧
    display mixed.2 fresh.key =
      some ([some .readStyle, some (.literal true)], [(0, .oldSpelling)]) ∧
    sparseRead sparse.2 newUse.key = display mixed.2 newUse.key ∧
    sparseRead sparse.2 fresh.key = display mixed.2 fresh.key :=
  ⟨by decide, by decide, sparseRead_eq_display oldBook attempts _,
    sparseRead_eq_display oldBook attempts _⟩

-- The same key is new if the switch happens before its first commit.
example : read (History.run submit [prior] attempts).2 newUse.key =
    some ([some .readStyle, some (.literal true)], [(0, .oldSpelling)]) := by
  rw [migrated_read (j := [prior]) (by decide)]
  decide

-- Both old callers see an interruption. Only a commit before the
-- switch entitles the caller to the old meaning on its next request.
def interrupted (c : Cut) :=
  let t := History.send original [] newUse c
  let u := History.send current t.history newUse .complete
  (t.status, u.status, display u.history newUse.key)

example : interrupted .beforeCommit =
      (.interrupted, .published, some (report after ((current after).map emit))) ∧
    interrupted .beforeAck =
      (.interrupted, .replayed, some (report after (compile after))) := ⟨rfl, rfl⟩

-- The checker from the older remote protocol still requires original
-- rows. It is not a packet checker for the new local producer.
example :
    let newer := pack (reversed after)
    let claimed := { newer with scope := after.scope }
    (deliver [] newUse claimed .complete).1 = .refused .content := by decide

-- A current reader of a capture-only journal cannot distinguish these
-- possible histories. A key, program and ordered diagnostic list all agree.
theorem no_single_reader :
    ¬ ∃ reader : Exact.Journal → Option (List (Option Code) × List (Nat × Problem)),
      ∀ producer ∈ [original, current],
        let b := [History.evaluate producer newUse]
        reader (b.map History.request) = display b newUse.key := by
  rintro ⟨reader,h⟩
  have old := h original List.mem_cons_self
  have now := h current (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [List.map_cons, History.request_evaluate, List.map_nil] at old now
  exact (by decide : display [History.evaluate original newUse] newUse.key ≠
    display [History.evaluate current newUse] newUse.key) (old.symm.trans now)

example : Exact.reconstruct captures newUse.key = display (oldBook.map extract) newUse.key ∧
    Exact.reconstruct captures newUse.key ≠ read captures newUse.key := by
  rw [display_eq]
  exact ⟨Exact.reconstruct_eq oldBook _, by decide⟩

-- Exercise a concrete acknowledged recovery before switching the owner.
theorem restart (qs : Requests) :
    display (History.run (History.send current) [extract (saved newUse)] qs).2 newUse.key =
      some (report after (compile after)) := by
  obtain ⟨_,trace,ready⟩ := recovered_once (saved newUse)
  exact historical (q := newUse) trace ready qs

example : check (repeated late 16) = (true,128) ∧
    check (repeated early 16) = (true,65) ∧
    check noBinding = (true,2) ∧ check before = (true,0) ∧ check after = (false,3) ∧
    audit [newUse, request (repeated late 16)] = (false,131) := by decide

end StyleRepair.Publication.Evolution
