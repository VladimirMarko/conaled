import Agreement
import AuthorFile_Transport

set_option autoImplicit false
set_option warningAsError true
namespace RegisterCheck

theorem migrated (p : Starter.Word × Starter.Word) :
    Projects.P_Transport.entry_again.execute p =
      Projects.P_Regs.entry_half.execute p :=
  (Projects.P_Transport.entry_again.correct p).symm.trans
    (Projects.P_Regs.entry_half.correct p)

theorem quoted (p : Starter.Word × Starter.Word) :
    Projects.P_Quote.entry_quote.execute p =
      List.replicate (quoteValue p.1.length p.2.length) true :=
  (Projects.P_Quote.entry_quote.correct p).symm

end RegisterCheck
