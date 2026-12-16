import Registers
import Revised

set_option autoImplicit false
set_option warningAsError true
namespace Revised
open SquareKit.Author

def mix (V : Type) (a b : T V) : T V :=
  operation sig V Op.mix
    (Fin.cases (motive := fun _ : Fin 2 => T (Extended 0 V))
      (beneath sig V 0 a) (fun _ => beneath sig V 0 b))

def unpack (V : Type) (a : T V) (b : T (Extended 2 V)) : T V :=
  operation sig V Op.unpack
    (Fin.cases (motive := fun i : Fin 2 => Children sig V Op.unpack i)
      (beneath sig V 0 a)
      (fun i => Fin.cases (motive := fun j : Fin 1 => Children sig V Op.unpack j.succ)
        b (fun k => nomatch k) i))

def quoteTerm (V : Type) (arg : T V) (a : T (Extended 1 V)) (b : T (Extended 2 V)) : T V :=
  operation sig V Op.quoted
    (Fin.cases (motive := fun i : Fin 3 => Children sig V Op.quoted i)
      (beneath sig V 0 arg)
      (Fin.cases (motive := fun j : Fin 2 => Children sig V Op.quoted j.succ)
        a (Fin.cases (motive := fun k : Fin 1 => Children sig V Op.quoted k.succ.succ)
          b (fun k => nomatch k))))

def embed : {V : Type} → Registers.T V → T V
  | _, .var x => .var x
  | _, .app .mix a => .app .mix (fun i => embed (a i))
  | _, .app .unpack a => .app .unpack (fun i => embed (a i))

theorem embed_run (V : Type) (e : Registers.T V) (ρ : Env V) :
    run V (embed e) ρ = Registers.run V e ρ := by
  induction e with
  | var => rfl
  | app s a ih =>
    cases s with
    | mix =>
      exact congrArg₂ (fun x y => x + x + y)
        (ih (0 : Fin 2) (liftEnv Fin.elim0 ρ)) (ih (1 : Fin 2) (liftEnv Fin.elim0 ρ))
    | unpack =>
      let slots (x : Nat) := Fin.cases (motive := fun _ : Fin 2 => Nat) (x / 2) (fun _ => x % 2)
      have src := ih (0 : Fin 2) (liftEnv Fin.elim0 ρ)
      exact (congrArg (fun x => run _ (embed (a (1 : Fin 2))) (liftEnv (slots x) ρ)) src).trans
        (ih (1 : Fin 2) (liftEnv (slots (Registers.run _ (a (0 : Fin 2)) (liftEnv Fin.elim0 ρ))) ρ))

#print axioms embed_run
end Revised
