import AuthorFile_Calculate

set_option autoImplicit false
set_option warningAsError true
namespace RegisterCheck
open Projects.P_Regs Projects.P_Calculate

theorem calculate_eq (V : Type) (t : SquareKit.Author.Raw user_lang V) (e : user_Env V) :
    user_calculate V t e = user_run V e t := by
  exact (congrFun (SquareKit.Author.compute_eq user_lang (fun W => user_Env W → Nat)
    user_varSpec user_stepSpec V t) e).trans (user_correct V t e)

private theorem nested :
    user_calculate Bool user_selected (user_inputs ([true,false,true],[true])) = 11 := by
  decide

#eval user_calculate Bool user_selected (user_inputs ([true,false,true],[true]))

end RegisterCheck
