import Schema
import Recover

namespace SquareKit.PendingIndex
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments
open DependentPairTheoryTransport DependentPairTypedClient IndependentPacket
open ContextualPacket LanguagePacket Judgment
open DependentPairComputedTyping

def deploy (r a : Input) :
    Proof (term Γn (secondRaw (plug r a))
      (Expr.subst (original (plug r a)) (fiber (.successor (plug r a))))) := by
  rw [← source_original]
  exact TypedSubstitution.substituteFullProjection false
    (completed (b := .successor r) (native _) a)
    Γn (original (plug r a)) (originalTyped (plug r a))

theorem deployed (r a : Input) :
    Expr.subst (original (plug r a)) (instantiate (under a) (solve (.successor r)) schema) =
      secondRaw (plug r a) := by
  rw [solved]
  exact source_original _

open FirstOrderCompiler StackMachine
abbrev frame : Ty := .prod .unit .base

def prepare (a : Input) : Certified Op denote (.prod frame .base) (.prod frame .base) :=
  Certified.first (Certified.pair (.terminal frame)
    (FirstOrderCompiler.compile (StackMachine.target Op denote) (lower (indexCode a)))) .base

theorem prepared (a : Input) (n v : Nat) {tail} (z : Stack Nat tail) :
    run denote ((prepare a).code tail) ((((), n), v), z) = ((((), key a n), v), z) := by
  rw [StackMachine.Certified.correct]
  have h := StackMachine.compile_correct denote (lower (indexCode a)) tail ((), n) z
  rw [(FirstOrderCompiler.compile (StackMachine.target Op denote) (lower (indexCode a))).correct,
    lower_correct] at h
  have hk := DependentPairSharedFragment.compileCode_sound (fun _ => n)
    (DependentPairSharedFragment.indexProof .target a)
  have he := hk.trans (DependentPairSharedFragment.meaning_expected _ _)
  change ((((), (FirstOrderCompiler.compile (StackMachine.target Op denote)
    (lower (indexCode a))).spec ((), n)), v), z) = _
  have hs : (FirstOrderCompiler.compile (StackMachine.target Op denote) (lower (indexCode a))).spec ((), n) = key a n := (congrArg Prod.fst h).trans he
  rw [hs]
  rfl

theorem linked (k a : Input) (n v : Nat) {tail} (z : Stack Nat tail) :
    run denote (((prepare a).code tail).append (machine k tail)) ((((), n), v), z) =
    run denote (machine (plug k a) tail) ((((), n), v), z) := by
  rw [run_append, prepared, IndependentPacket.execute, IndependentPacket.execute]
  exact congrArg (fun x : Nat => ((x, v), z))
    (IncrementalCompositional.replace_meaning (fun _ => a) k (fun _ => n)).symm

end SquareKit.PendingIndex
