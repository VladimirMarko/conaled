import Agreement
import Evidence

set_option autoImplicit false
set_option warningAsError true
namespace RegisterCheck

theorem quoted (p : Starter.Word × Starter.Word) :
    Projects.P_Quoted.entry_quote.execute p =
      List.replicate (quoteValue p.1.length p.2.length) true :=
  Revised.Evidence.installed p

end RegisterCheck
