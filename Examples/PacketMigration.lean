import Applications.Languages.GrammarMigration
import SquareKit.StoredService
import Examples.PacketReplay

/-! Move an installed packet checkpoint across a grammar and caller change. -/
namespace PacketMigration
open PacketParser PacketParser.Quotient PacketReplay GrammarTable
open FiniteGrammar Migration SquareKit.FiniteService LanguageWitnesses.ParserSession

def extension := ([false,false],(true,true)) :: packet true
def plans (g h : Grammar Mark) (m : Mode) :=
  options g Mode.branch.view h (live h m.view)

def closed (g h : Grammar Mark) (m : Mode) :=
  options g Mode.branch.view h (fun r => m.view (answers r []))

def frozen (a : Answer) (i : Request) := ((a,(request true i).2.1),a)

theorem closed_run (read : PacketParser.Word → Answer) (u : PacketParser.Word) (xs : List Request) :
    run frozen (read u) xs = Prod.map id (read ∘ Prod.fst) (run (oracle read) (u,true) xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [run,oracle,request,List.append_nil,frozen,ih,Prod.map,id_eq]

theorem close {g h : Grammar Mark} {m : Mode} {n : Nat} {a : Answer}
    (ok : closed g h m n = [a]) {u : PacketParser.Word}
    (prior : code g Mode.branch.view u = n) (xs : List Request) :
    run frozen a xs =
      Prod.map id ((m.view ∘ answers h) ∘ Prod.fst)
        (run (oracle (m.view ∘ answers h)) (u,true) xs) := by
  have e := ((singleton _ _ _ _ n a).mp ok).2 u prior
  rw [residual_answers,List.append_nil] at e
  rw [← e]
  exact closed_run (m.view ∘ answers h) u xs

theorem migrate {g h : Grammar Mark} {m : Mode} {n k : Nat} (ok : plans g h m n = [k])
    {u : PacketParser.Word} (prior : code g Mode.branch.view u = n)
    (ended : Bool) {R : Type} (save : Nat × Bool → R) (restore : R → Nat × Bool)
    (rt : Function.LeftInverse restore save) (xs ys : List Request) :
    let p := stored save restore (service m (direct h m.view))
    let a := p (save (k,ended)) xs
    let b := p a.2 ys
    (a.1 ++ b.1,b.2) =
      Prod.map id (save ∘ Prod.map (code h m.view) id)
        (run (oracle (m.view ∘ answers h)) (u,ended) (xs ++ ys)) := by
  have e := ((singleton _ _ _ _ n k).mp ok).2 u prior
  rw [live_after] at e
  subst k
  exact stored_cuts save restore (service m (direct h m.view)) (square (direct_checked h m))
    (r := save (code h m.view u,ended)) (s := (u,ended)) (rt (code h m.view u,ended)) xs ys rt

def further : Grammar Mark :=
  ([true,true],(true,true)) :: [([false],(false,true)),([true],(false,true))]

theorem split : plans (packet false) extension .exact 3 = [5,0,1] := by decide

theorem unique : plans (packet false) extension .exact 1 = [3] := by decide

theorem cannot :
    ¬ ∃ migrateCode : Nat → Nat, ∀ u,
      migrateCode (code (packet false) Mode.branch.view u) =
        code extension Mode.exact.view u := by
  rintro ⟨f,e⟩
  obtain ⟨a,b,ne⟩ := collision (packet false) Mode.branch.view extension
    Mode.exact.view (n := 3) (i := 5) (j := 0) (by decide) (by decide) (by decide)
  apply ne
  apply (code_iff _ _ _ _).mp
  rw [← e,← e,a,b]

theorem explanation :
    conflict (packet false) Mode.branch.view extension Mode.exact.view 3 5 0 =
      ([false,false,false],[false],[false]) ∧
    conflict fork Mode.branch.view further Mode.exact.view 1 1 3 =
      ([false],[true],[true]) := by decide

theorem old_alias :
    code (packet false) Mode.branch.view [false] = 3 ∧
    code (packet false) Mode.branch.view [false,false,false] = 3 ∧
    answers extension [false] = answers extension [false,false,false] ∧
    Mode.exact.view (answers extension [false,false]) ≠
      Mode.exact.view (answers extension [false,false,false,false]) := by decide

theorem narrower :
    plans fork further .exact 1 = [1,3] ∧
    closed fork further .exact 1 = [some (false,true)] ∧
    plans fork further .exact 4 = [] := by decide

example (xs : List Request) :
    run frozen (some (false,true)) xs =
      Prod.map id ((Mode.exact.view ∘ answers further) ∘ Prod.fst)
        (run (oracle (Mode.exact.view ∘ answers further)) ([true],true) xs) :=
  close (g := fork) (h := further) (m := .exact) (n := 1) narrower.2.1
    (u := [true]) (by decide) _

def save (r : Nat × Bool) := (!r.2, r.1 + if r.2 then 5 else 2)

def restore (s : Bool × Nat) := (s.2 - if s.1 then 2 else 5, !s.1)

theorem saved : Function.LeftInverse restore save := by
  rintro ⟨n,_|_⟩ <;> simp [restore,save]

def installed := stored save restore (service .exact (direct extension Mode.exact.view))

def previous := direct (packet false) Mode.branch.view

def checkpoint :=
  (run (service .branch previous) (previous.start,false) (interruption.take 1)).2

def upgrade (h : Grammar Mark) (m : Mode) (s : Nat × Bool) : Option (Bool × Nat) :=
  match plans (packet false) h m s.1 with
  | [k] => some (save (k,s.2))
  | _ => none

theorem accepted {h : Grammar Mark} {m : Mode} {s : Nat × Bool} {r : Bool × Nat}
    (ok : upgrade h m s = some r) {u : PacketParser.Word}
    (prior : code (packet false) Mode.branch.view u = s.1) (xs ys : List Request) :
    let p := stored save restore (service m (direct h m.view))
    let a := p r xs
    let b := p a.2 ys
    (a.1 ++ b.1,b.2) =
      Prod.map id (save ∘ Prod.map (code h m.view) id)
        (run (oracle (m.view ∘ answers h)) (u,s.2) (xs ++ ys)) := by
  unfold upgrade at ok
  split at ok
  · next k he =>
      cases ok
      exact migrate he prior s.2 save restore saved xs ys
  · contradiction

/-- The old prefix runs on the installed branch image. Neither the word
nor a representative appears as input to the upgrade. -/
theorem across {h : Grammar Mark} {m : Mode} (before xs ys : List Request)
    {r : Bool × Nat} (ok : upgrade h m
      (run (service .branch previous) (previous.start,false) before).2 = some r) :
    let p := stored save restore (service m (direct h m.view))
    let a := p r xs
    let b := p a.2 ys
    (a.1 ++ b.1,b.2) =
      Prod.map id (save ∘ Prod.map (code h m.view) id)
        (run (oracle (m.view ∘ answers h))
          (run (oracle (Mode.branch.view ∘ successes false)) ([],false) before).2
          (xs ++ ys)) := by
  have e := replay (direct_checked (packet false) .branch) before
  rw [funext (matches_packet false)] at e
  unfold previous at ok
  rw [e] at ok
  let t := (run (oracle (Mode.branch.view ∘ successes false)) ([],false) before).2
  exact accepted ok (u := t.1) rfl xs ys

theorem actual :
    checkpoint = (1,false) ∧ upgrade extension .exact checkpoint = some (true,5) ∧
    upgrade extension .exact (1,true) = some (false,8) ∧
    upgrade extension .exact (3,false) = none ∧
    upgrade extension .exact (4,false) = none := by decide

theorem resumed (xs ys : List Request) :
    (let a := installed (true,5) xs
     let b := installed a.2 ys
     (a.1 ++ b.1,b.2)) =
      Prod.map id (save ∘ Prod.map (code extension Mode.exact.view) id)
        (run (oracle (Mode.exact.view ∘ answers extension)) ([true],false) (xs ++ ys)) :=
  across (interruption.take 1) xs ys actual.2.1

theorem stale :
    (installed (true,5) (interruption.drop 1)).2 = (false,9) ∧
    (installed (save checkpoint) (interruption.drop 1)).2 = (false,10) ∧
    (installed (true,5) [.inspect]).1 ≠ (installed (save checkpoint) [.inspect]).1 := by
  decide

theorem restart_loss :
    code fork Mode.branch.view [false] = 1 ∧ code fork Mode.branch.view [true] = 1 ∧
    (run (oracle (Mode.exact.view ∘ answers further)) ([false],false)
        [.feedChunk [true] 1]).1 ≠
    (run (oracle (Mode.exact.view ∘ answers further)) ([true],false)
        [.feedChunk [true] 1]).1 := by decide

example (s : Bool × Nat) (xs ys : List Request) :
    installed s (xs ++ ys) =
      let a := installed s xs
      let b := installed a.2 ys
      (a.1 ++ b.1,b.2) :=
  stored_append save restore (service .exact (direct extension Mode.exact.view)) saved s xs ys

end PacketMigration
