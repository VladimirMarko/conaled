import Normalize
import Source

namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Representation

def selected (a : user_C) : R := recover (request (n := user_profile) (user_runC a))

def picked := selected user_threeC

theorem from_rules (h : RelH) (proof : RelNatural h) (x y : Word) (tail : Tail) (z : StackOf tail) :
    StackMachine.run (supply (n := user_profile) appendWord user_taggedOps)
      ((compile (StackMachine.target _ (supply (n := user_profile) appendWord user_taggedOps))
        (emit (asHandler (extract h)) user_capture)).code tail)
      (((), x, y), z) =
      (localFold (h Word appendWord user_taggedOps List.append_assoc List.append_nil)
        appendWord x y user_capture, z) :=
  compiled (extract h) appendWord user_taggedOps _
    (fun s b => realizes appendWord user_taggedOps s b h proof List.append_assoc List.append_nil)
    x y user_capture tail z

theorem by_author : ∀ (x y : Word) (tail : Tail) (z : StackOf tail),
    StackMachine.run (supply (n := user_profile) appendWord user_taggedOps)
      ((compile (StackMachine.target _ (supply (n := user_profile) appendWord user_taggedOps))
        (emit (asHandler (extract requestTri)) user_capture)).code tail)
      (((), x, y), z) = (appendWord (triple y) (triple x), z) :=
  from_rules user_askThree user_lawThree

theorem agrees_at (P Q : user_Rule) (h : user_Relative P Q)
    (a : user_C) (fit : user_Fits P Q h a)
    (A : Type) (f : A → A → A) (d : Ops user_profile A)
    (p : P A f d) (q : Q A f d) (s : A) (b : A → A) :
    asHandler (selected a) A f d s b = h A f d p q s b := by
  refine Eq.trans ?_ (fit A f d p q s b).symm
  exact congrArg (fun v : Handler user_profile => v A f d s b)
    (exact_install (n := user_profile) (user_runC a) a.property)

example : selected user_threeC = tri := rfl
example : extract user_askThree ≠ selected user_threeC := by intro e; cases e

theorem nested_two (x y : Word) (s : Tail) (z : StackOf s) :
    StackMachine.run (supply (n := user_profile) appendWord user_taggedOps)
      ((compile (StackMachine.target _ (supply (n := user_profile) appendWord user_taggedOps))
        (emit (asHandler (selected user_twoC)) user_capture)).code s)
      (((), x, y), z) = (appendWord (user_twice y) (user_twice x), z) := by
  refine Eq.trans (compiled _ appendWord user_taggedOps _
    (agrees_at _ _ _ _ user_fitTwo _ appendWord user_taggedOps List.nil_append List.append_nil) x y user_capture s z) ?_
  refine Eq.trans (congrArg (fun h => (localFold h appendWord x y user_capture, z))
    (funext fun u => funext (user_fitTwo Word appendWord user_taggedOps List.nil_append List.append_nil u))) ?_
  exact congrArg (fun w => (w,z)) (user_orderTwo x y)

end Capability
