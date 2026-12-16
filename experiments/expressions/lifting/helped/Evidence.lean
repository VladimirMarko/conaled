import AuthorFile_Quoted
import AuthorFile_Rebuilt
import Controls

set_option autoImplicit false
set_option warningAsError true

namespace Revised.Evidence
open Projects

theorem preserve_reference (V : Type) (t : Registers.T V) (ρ : Env V) :
    ref V (embed t) ρ = Registers.ref V t ρ :=
  (P_Open.user_agreement V (embed t) ρ).symm.trans
    ((embed_run V t ρ).trans (P_Proof.user_agreement V t ρ))

theorem installed (w : Starter.Word × Starter.Word) :
    P_Quoted.entry_quote.execute w =
      (let x := w.1.length
       let y := w.2.length
       let z := 2 * x + y
       List.replicate
         (2 * (2 * y + (x + 1)) + (2 * (x + 2) + (2 * (z % 2) + z / 2))) true) :=
  P_Quoted.entry_quote.correct w

theorem migrated (w : Starter.Word × Starter.Word) :
    P_Quoted.entry_migrated.execute w = P_Client.entry_halve.execute w :=
  congrArg P_Client.user_ones (embed_run Bool P_Client.user_term (P_Client.user_env w))

theorem rebuilt (w : Starter.Word × Starter.Word) :
    P_Rebuilt.entry_halve.execute w = P_Quoted.entry_migrated.execute w :=
  (P_Rebuilt.entry_halve.correct w).trans (P_Quoted.entry_migrated.correct w).symm

theorem six : P_Quoted.entry_quote.execute ([],[]) = List.replicate 6 true := rfl

#print axioms preserve_reference
#print axioms installed
#print axioms migrated
#print axioms rebuilt
#print axioms six
end Revised.Evidence
