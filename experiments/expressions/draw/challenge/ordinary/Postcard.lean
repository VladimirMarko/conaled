import Ordinary
import Endpoint
import Examples.ProjectEntry

namespace SingleDraw.Postcard
open FirstOrderCompiler SquareKit.Author

inductive Symbol
  | old (s : Ordinary.Symbol)
  | imprint

def lang : Binding where
  Symbol := Symbol
  arity
    | .old s => Ordinary.sig.arity s
    | .imprint => 2
  binds
    | .old s, i => Ordinary.sig.binds s i
    | .imprint, i => if i.val == 0 then 1 else 0

def direct : ActionOn lang Command
  | .old s, p => Ordinary.direct s p
  | .imprint, p => thenDo true 1 (p (1 : Fin 2)) (p (0 : Fin 2))

def code : Handlers lang
  | g, .old s, q => Ordinary.code g s q
  | g, .imprint, q => compileThen g true 1 (q (1 : Fin 2)) (q (0 : Fin 2))

theorem imprintLaw : OpenFold.Local compare direct code Symbol.imprint := by
  intro g ρ p q h
  exact then_ok g ρ true 1 _ _ _ _ (h (1 : Fin 2)) (h (0 : Fin 2))

theorem compatible : ∀ s, OpenFold.Local compare direct code s
  | .old s => Ordinary.compatible s
  | .imprint => imprintLaw

abbrev Tree (V : Type) := Raw lang V

theorem checked (t : Tree Bool) (x y w : Word) (s : Tail) (z : TailState s) :
    Exact (assemble lang code t) (evaluate lang direct t x y) x y w s z :=
  SingleDraw.execute lang direct code compatible t x y w s z

variable {V : Type}

def take : Tree V := .app (Symbol.old .take) (fun i => Fin.elim0 i)

def cat (x y : Tree V) : Tree V :=
  .app (Symbol.old .cat) (Fin.cases (beneath lang V 0 x)
    (Fin.cases (beneath lang V 0 y) (fun i => Fin.elim0 i)))

def save (x : Tree V) (body : Tree (Extended 1 V)) : Tree V :=
  .app (Symbol.old .save) (Fin.cases (beneath lang V 0 x)
    (Fin.cases body (fun i => Fin.elim0 i)))

def imprint (body : Tree (Extended 1 V)) (source : Tree V) : Tree V :=
  .app Symbol.imprint (Fin.cases body
    (Fin.cases (beneath lang V 0 source) (fun i => Fin.elim0 i)))

def postcard : Tree Bool :=
  save take (imprint
    (cat (.var (.inl 0)) (cat take
      (cat (.var (.inr (.inl 0))) (.var (.inr (.inr true))))))
    (cat (.var (.inr false)) take))

def postcardRun : Request → Reply := invoke (assemble lang code postcard)

def postcardSpec (r : Request) : Reply → Prop :=
  matchesInput (evaluate lang direct postcard r.left r.right) r

theorem postcardLaw (r : Request) : postcardSpec r (postcardRun r) :=
  checked postcard r.left r.right r.tape singleTail saved

def entry_postcard : AuthorProject.Entry Request Reply :=
  AuthorProject.Entry.mk postcardRun postcardSpec postcardLaw readWords display

def embed : {V : Type} → Ordinary.Tree V → Tree V
  | _, .var x => .var x
  | _, .app s xs => .app (Symbol.old s) (fun i => embed (xs i))

theorem embed_meaning (t : Ordinary.Tree V) (ρ : V → Command) :
    meaningOf lang Command direct V ρ (embed t) =
    meaningOf Ordinary.sig Command Ordinary.direct V ρ t := by
  induction t with
  | var => rfl
  | app s xs ih =>
    unfold meaningOf
    simp only [embed, SquareKit.DependentPairJudgments.Contextual.Algebra.eval]
    apply congrArg (Ordinary.direct s)
    funext i a
    exact ih i (Sum.elim a ρ)

theorem embed_run (t : Ordinary.Tree Bool) (x y w : Word) (s : Tail) (z : TailState s) :
    run (assemble lang code (embed t)) x y w s z =
    run (assemble Ordinary.sig Ordinary.code t) x y w s z := by
  refine (checked (embed t) x y w s z).trans ?_
  refine Eq.trans ?_ (Ordinary.execute t x y w s z).symm
  unfold evaluate
  rw [embed_meaning]

def shared := embed Ordinary.copy
def twice := embed Ordinary.twice
def skip := embed Ordinary.skip
def nested := embed Ordinary.nested

end SingleDraw.Postcard
