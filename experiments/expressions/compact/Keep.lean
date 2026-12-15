import Dead
import Examples.CompactSupport

namespace Capability.Partial
open FirstOrderCompiler FirstOrderCompiler.Representation AuthorText SquareKit.Author

theorem original_kept : Support.compact allowed old (by rfl) = code := rfl

def savedTag : Recipe profile :=
  Interpretation.translate narrow (Support.compact allowed dead (by rfl))

theorem unchanged : asHandler savedTag = tag := rfl

theorem same_output (t : user_Term) :
    emit (n := profile) (asHandler savedTag) t = emit (n := profile) tag t :=
  congrArg (fun h => emit (n := profile) h t) unchanged

theorem replay (t : user_Term) (x y : Word) (s : Tail) (z : StackOf s) :
    run (n := profile) (asHandler savedTag) unaryOps t x y s z = (user_taggedDirect t x y,z) :=
  compiled t x y s z

def takeRight : Term (Prim user_profile) [.prod .base .base] .base := .snd (.var .here)

example : Support.check allowed (Interpretation.plug takeRight both) = false := rfl
example : Support.check allowed (Interpretation.plug left both) = true := rfl
example : Support.compact allowed ignoredBinder (by rfl) =
    .letE .unit (.var (.there .here)) := rfl

end Capability.Partial
