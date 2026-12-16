import Registers

set_option autoImplicit false
set_option warningAsError true
namespace Registers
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

end Registers
