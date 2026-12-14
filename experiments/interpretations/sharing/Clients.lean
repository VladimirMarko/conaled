import Rows
import Examples.AssignmentPlan
import Choice

/-! Apply an authored dependent function and compare with explicit file assembly. -/
namespace SquareKit.FiniteTheory.Shared.Trial

def S : Stage := ⟨"S","sProof"⟩
def M : Stage := ⟨"M","mProof"⟩
def T : Stage := ⟨"T","tProof"⟩

def F : Image S M := ⟨"F"⟩
def B : Image S M := ⟨"B"⟩
def G : Image M T := ⟨"G"⟩

def forward : Assignment S M F := ⟨"fProof"⟩
def backward : Assignment S M B := ⟨"bProof"⟩
def flipped : Assignment M T G := ⟨"gProof"⟩
def alternate : Assignment M T G := ⟨"gAlt"⟩

abbrev Plan := Book → Query → Except String Run

def route (i : Image S M) (p : Assignment S M i) : Assignment M T G → Plan :=
  AuthorText.user_routes Stage Image Assignment Plan S M T i p G (staged S M T)

def direct (i : Image S M) (p : Assignment S M i) : Assignment M T G → Plan :=
  staged S M T i p G

theorem direct_eq : route = direct := rfl

def select (plan : Plan) (q : Query) : Except String Run := do
  plan (← read tokens) q

def expected (answer : Report) : Report := { answer with names := answer.names.take 5 }

def agrees (plan : Plan) (q : Query) (answer : Report) : Bool :=
  match select plan q with
  | .error _ => false
  | .ok r =>
    match r.report with
    | .error _ => false
    | .ok a => decide (a = expected answer)

theorem sound {plan : Plan} {q : Query} {answer : Report} (ok : agrees plan q answer) :
    ∃ b r, read (inputs.flatMap rows) = .ok b ∧ plan b q = .ok r ∧
      r.Guarantee (expected answer) := by
  rw [readInputs]
  unfold agrees select at ok
  cases h : read tokens with
  | error e => simp [h, Bind.bind, Except.bind] at ok
  | ok b =>
    simp only [h, Bind.bind, Except.bind] at ok
    split at ok
    · contradiction
    · rename_i r hr
      split at ok
      · contradiction
      · rename_i a ha
        have e : a = expected answer := of_decide_eq_true ok
        subst a
        exact ⟨b,r,rfl,hr,r.sound _ ha⟩

def clients : Plan × Plan × Plan :=
  AuthorText.user_clients (Assignment M T G) Plan (Plan × Plan × Plan)
    (route F forward) (route B backward) flipped alternate (fun x y z => (x,y,z))

theorem layout : clients =
    (direct F forward flipped, direct B backward flipped, direct F forward alternate) := rfl

theorem left : agrees clients.1 Case0.selected Case0.answer := by decide +kernel
theorem right : agrees clients.2.1 Case1.selected Case1.answer := by decide +kernel
theorem other : agrees clients.2.2 Case2.selected Case2.answer := by decide +kernel

def second (citation : String) : Rows :=
  [["send","spinBack",citation],["send","twiceBack","fixedBack"],["send","resting","stopped"]]

theorem selected :
    Case0.answer.second = second "flipped" ∧ Case1.answer.second = second "flipped" ∧
    Case2.answer.second = second "alternate" ∧
    Case0.answer.transfer.target = ["flipBack","stopped"] ∧
    Case1.answer.transfer.target = ["fixedBack","stopped"] ∧
    Case2.answer.transfer.target = ["alternate","stopped"] ∧
    Case0.answer.outputs = [[0,0,0],[2,2,2],[1,1,1]] ∧
    Case1.answer.outputs = [[0,0,0],[1,1,1],[2,2,2]] ∧
    Case2.answer.outputs = Case0.answer.outputs := by decide +kernel

theorem mistagged :
    (match select (route F ⟨"bProof"⟩ flipped) Case0.selected with
     | .error _ => false
     | .ok r => match r.report with
       | .error _ => true
       | .ok _ => false) = true := by
  decide +kernel

end SquareKit.FiniteTheory.Shared.Trial
