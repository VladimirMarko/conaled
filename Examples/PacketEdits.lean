import Examples.PacketRecognition
import Applications.Incremental.CommandDemand

namespace PacketParser.Edits
open CommandDemand
open LanguageWitnesses.ParserSession SquareKit.FiniteService Incremental.Future
abbrev Config := Bool × Source
abbrev Reply := Option Mark × CommandParser.Info

inductive Edit where
  | ask (i : Request)
  | flip
  | restart

def editable : Step Config Edit (Option Reply)
  | (t,s), .ask i =>
    let (r,v) := oracle (chosen t) s i
    (some r,t,v)
  | (t,s), .flip => (none,!t,s)
  | (t,_), .restart => (none,t,[],false)

def branch (r : Option Reply) := r.map (Prod.map (Option.map Prod.fst) id)

def reduced (s : Config) := (CommandChange.phase s.2.1,s.2.2)

theorem branch_read (t : Bool) (w : Word) :
    (chosen t w).map Prod.fst =
      if CommandChange.phase w = 2 then some false else none := by
  simp [accepted,chosen,successes]
  split <;> rfl

theorem step_phase (w : Word) (u : Word) :
    CommandChange.phase (w ++ u) =
      (run CommandChange.small (CommandChange.phase w) u).2 := by
  have h := Recognition.letters
  rw [cuts h]
  simp [CommandParser.extended]

theorem stable_branch :
    Stable (move (project editable branch)) (answersAt (project editable branch)) reduced := by
  have h (a b : Config) (e : reduced a = reduced b) (i : Edit) :
      Prod.map branch reduced (editable a i) = Prod.map branch reduced (editable b i) := by
    rcases a with ⟨t,w,c⟩
    rcases b with ⟨t',w',c'⟩
    simp only [reduced,Prod.mk.injEq] at e
    obtain ⟨p,rfl⟩ := e
    cases i <;> simp [editable,oracle,branch,reduced,branch_read,step_phase,p]
  constructor
  · intro a b e
    exact funext fun i => (congrArg Prod.fst (h a b e i) : _)
  · intro i a b e
    exact congrArg Prod.snd (h a b e i)

theorem cannot_upgrade : ¬ Refines reduced (unfoldAt editable) := by
  intro h
  have e := h (s := (false,[],true)) (t := (true,[],true)) rfl
  have bad := congrFun (congrFun e [.restart]) (.ask (.feedChunk [true,false] 2))
  contradiction

theorem branch_future :
    Refines reduced (unfoldAt (project editable branch)) :=
  sufficient stable_branch

theorem branch_decoder :
    ∃ read : Set.range reduced → Behavior Edit (Option (Option Bool × CommandParser.Info)),
      ∀ s, read ⟨reduced s,s,rfl⟩ = unfoldAt (project editable branch) s :=
  (factors _ _).mp branch_future

/-- Forget even the selected production, keeping the status and leftovers. -/
def support (r : Option (Option Bool × CommandParser.Info)) := r.map (Prod.map Option.isSome id)

theorem support_future :
    Refines reduced (unfoldAt (project (project editable branch) support)) :=
  fun _ _ h => restrict _ support (branch_future h)

end PacketParser.Edits
