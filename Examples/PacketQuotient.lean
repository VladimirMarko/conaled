import Applications.Incremental.Future
import Applications.Languages.FiniteGrammar
import Examples.PacketParser

namespace PacketParser.Quotient
open SquareKit.FiniteService LanguageWitnesses.ParserSession FiniteGrammar
variable {A O K : Type} [DecidableEq O]

def quotientService (g : Grammar A) (view : List A → O) :=
  compiled (fun n x => ((),delta g view n x)) (out g view)

theorem quotient_correct (g : Grammar A) (view : List A → O) :
    Square (oracle (view ∘ answers g)) (quotientService g view) (Prod.map (code g view) id) := by
  apply PacketParser.compile
  · intro w x
    simp [CommandParser.extend,commute]
  · exact observe g view

theorem minimal_live (g : Grammar A) (view : List A → O) (ks : List K)
    (save : Source → K) (service : Step K Request (O × CommandParser.Info))
    (cover : ∀ u, save (u,false) ∈ ks)
    (h : Square (oracle (view ∘ answers g)) service save) :
    (classes g view).length ≤ ks.length := by
  apply minimal g view ks (fun u => save (u,false))
    (fun k v => (service k (.feedChunk v v.length)).1.1) cover
  intro u v
  rw [h,← reference_eq]
  simp [referenceRun,CommandDriver.reference,CommandParser.extended,CommandParser.protocol,plan]

/-- A fully budgeted feed tests any suffix. Conversely, a common live
code suffices even for interleaved inspections, exhaustion and finish. -/
theorem live_iff (g : Grammar A) (view : List A → O) (u v : List Bool) :
    unfoldAt (oracle (view ∘ answers g)) (u,false) =
      unfoldAt (oracle (view ∘ answers g)) (v,false) ↔
    code g view u = code g view v := by
  constructor
  · intro h
    rw [code_iff]
    intro w
    have e := congrArg Prod.fst (congrFun (congrFun h []) (.feedChunk w w.length))
    rw [← reference_eq] at e
    simpa [unfoldAt,run,referenceRun,CommandDriver.reference,CommandParser.extended,
      CommandParser.protocol,plan] using e
  · intro h
    rw [← coinduct (quotient_correct g view)]
    simp [h]

def packet (t : Bool) : Grammar Mark :=
  [(false,t),(false,!t),(true,t),(true,!t)].map fun m => ([true,false],m)

theorem matches_packet (t : Bool) (w : List Bool) :
    answers (packet t) w = successes t w := by
  by_cases h : w = [true,false]
  · subst w; rfl
  · simp [answers,packet,successes,h,Ne.symm h]

theorem phase_calculated (t : Bool) (w : List Bool) :
    code (packet t) List.head? w = CommandChange.phase w := by
  rcases w with _|⟨_|_,_|⟨_|_,_|⟨a,as⟩⟩⟩ <;> cases t <;> rfl

theorem selected (t : Bool) :
    Square (oracle (chosen t)) (quotientService (packet t) List.head?)
      (Prod.map CommandChange.phase id) := by
  have h := quotient_correct (packet t) List.head?
  rw [funext (phase_calculated t),funext (matches_packet t)] at h
  exact h

example : run (quotientService (packet true) List.head?) (0,false) interruption =
    Prod.map id (Prod.map CommandChange.phase id)
      (run (oracle (chosen true)) ([],false) interruption) :=
  cuts (selected true) ([],false) interruption

def fork : Grammar Mark := [([false],(false,false)),([true],(false,true))]

def branch (l : List Mark) := l.head?.map Prod.fst

example : (pool (packet true)).length = 13 ∧ (suite (packet true)).length = 3 ∧
    (classes (packet true) List.head?).length = 4 := by decide

example : (classes fork List.head?).length = 4 ∧ (classes fork branch).length = 3 ∧
    code fork branch [true] = code fork branch [false] ∧
    code fork List.head? [true] ≠ code fork List.head? [false] := by decide

/-- Identical count and first mark. The ordered tail distinguishes them. -/
def tails : Grammar Nat :=
  [([false],0),([false],1),([false],2),([true],0),([true],2),([true],1)]

example : code tails List.length [false] = code tails List.length [true] ∧
    code tails List.head? [false] = code tails List.head? [true] ∧
    code tails id [false] ≠ code tails id [true] := by decide

/-- Extending a readout with a diagnostic on invalid codes makes a
global factorization test reject an otherwise adequate projection. -/
def diagnostic (n : Nat) := (n = 2 ∨ n = 4)
def hit (n : Nat) := n = 2

example : ¬ Incremental.Future.Refines hit diagnostic := by
  intro h
  have e := h (s := 0) (t := 4) (by simp [hit])
  simp [diagnostic] at e

example : Incremental.Future.Refines (hit ∘ code (packet true) List.head?)
    (diagnostic ∘ code (packet true) List.head?) := by
  intro u v h
  have bound (s : List Bool) : code (packet true) List.head? s < 4 :=
    List.mem_range.mp (cover (packet true) List.head? s)
  simp only [Function.comp_apply, diagnostic, hit] at *
  rw [or_iff_left (Nat.ne_of_lt (bound u)), or_iff_left (Nat.ne_of_lt (bound v)), h]

example (w : List Bool) :
    recode fork List.head? branch (code fork List.head? w) = code fork branch w :=
  weaken fork List.head? (Option.map Prod.fst) w

theorem no_upgrade : ¬ ∃ migrate : Nat → Nat,
    ∀ u, migrate (code fork branch u) = code fork List.head? u := by
  rintro ⟨m,h⟩
  have e : code fork List.head? [false] = code fork List.head? [true] := by
    rw [← h,← h,show code fork branch [false] = code fork branch [true] by decide]
  exact (by decide : code fork List.head? [false] ≠ code fork List.head? [true]) e

end PacketParser.Quotient
