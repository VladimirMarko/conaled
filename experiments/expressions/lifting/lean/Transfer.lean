import ArithmeticCheck
import QuoteEntry

set_option autoImplicit false
set_option warningAsError true
namespace RegisterCheck

theorem quoted (p : Starter.Word × Starter.Word) :
    Quotes.entry.execute p =
      List.replicate (quoteValue p.1.length p.2.length) true :=
  Quotes.installed p

end RegisterCheck
