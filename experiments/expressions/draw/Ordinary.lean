import Interface

namespace SingleDraw.Ordinary
open FirstOrderCompiler SquareKit.Author

inductive Symbol | take | cat | save

def sig := bindingSignature Symbol (fun s => match s with
  | .take => 0 | _ => 2) (fun s i => match s with
  | .save => cond (i == 0) 0 1
  | _ => 0)

def direct : ActionOn sig Command
  | .take, _ => draw
  | .cat, p => thenDo true 0 (p (0 : Fin 2)) (p (1 : Fin 2))
  | .save, p => thenDo false 1 (p (0 : Fin 2)) (p (1 : Fin 2))

def code : OpenFold.Action target sig
  | g, .take, _ => start g
  | g, .cat, p => compileThen g true 0 (p (0 : Fin 2)) (p (1 : Fin 2))
  | g, .save, p => compileThen g false 1 (p (0 : Fin 2)) (p (1 : Fin 2))

theorem compatible (s : Symbol) : OpenFold.Local compare direct code s := by
  intro g ρ p q h
  cases s with
  | take => exact start_ok g ρ
  | cat => exact then_ok g ρ true 0 _ _ _ _ (h (0 : Fin 2)) (h (1 : Fin 2))
  | save => exact then_ok g ρ false 1 _ _ _ _ (h (0 : Fin 2)) (h (1 : Fin 2))

abbrev Tree (V : Type) := Raw sig V

theorem execute (t : Tree Bool) (x y w : Word) (s : Tail) (z : TailState s) :
    Exact (assemble sig code t) (evaluate sig direct t x y) x y w s z :=
  SingleDraw.execute sig direct code compatible t x y w s z

variable {V : Type}

def take : Tree V := .app Symbol.take (fun i => Fin.elim0 i)

def cat (x y : Tree V) : Tree V :=
  .app Symbol.cat (Fin.cases (beneath sig V 0 x) (Fin.cases (beneath sig V 0 y) (fun i => Fin.elim0 i)))

def save (x : Tree V) (y : Tree (Extended 1 V)) : Tree V :=
  .app Symbol.save (Fin.cases (beneath sig V 0 x) (Fin.cases y (fun i => Fin.elim0 i)))

def copy : Tree Bool := save take (cat (.var (.inl 0)) (.var (.inl 0)))
def twice : Tree Bool := cat take take
def skip : Tree Bool := save take (.var (.inr false))
def nested : Tree Bool := save take (save take
  (cat (.var (.inr (.inl 0))) (cat (.var (.inl 0)) (.var (.inr (.inr true))))))

end SingleDraw.Ordinary
