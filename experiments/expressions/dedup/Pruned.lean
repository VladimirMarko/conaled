import Stats
import Examples.DemandSupport

namespace Capability.Partial
open FirstOrderCompiler FirstOrderCompiler.Representation AuthorText SquareKit.Author
open FirstOrderCompiler.Support.Demand

theorem short_direct : (narrowCode allowed dead (by rfl)).code = code := rfl

theorem short_cleanup : (cleanup (Support.compact allowed dead (by rfl))).code = code := rfl

theorem short_binder : (narrowCode allowed ignoredBinder (by rfl)).code = .var .here := rfl

theorem left_only : Support.check allowed (Interpretation.plug left both) = true ∧
    Support.check allowed (Interpretation.plug takeRight both) = false := ⟨rfl,rfl⟩

def shortened : Recipe profile :=
  Interpretation.translate narrow (narrowCode allowed dead (by rfl)).code

theorem installed_same : asHandler shortened = asHandler savedTag := rfl

theorem installed (t : user_Term) (x y : Word) (s : Tail) (z : StackOf s) :
    run (n := profile) (asHandler shortened) unaryOps t x y s z = (user_taggedDirect t x y,z) := by
  rw [installed_same]
  exact replay t x y s z

end Capability.Partial

namespace FirstOrderCompiler.Support.Demand
open StackMachine

def nodes {P : Ty → Ty → Type} : {Γ : Ctx} → {a : Ty} → Term P Γ a → Nat
  | _, _, .unit | _, _, .var _ => 1
  | _, _, .prim _ t | _, _, .fst t | _, _, .snd t => nodes t + 1
  | _, _, .pair t u | _, _, .letE t u => nodes t + nodes u + 1

def stats {P : Ty → Ty → Type} (t : Term P Γ a) :=
  (nodes t,(compileCode t []).instructions)

def rows {P : Ty → Ty → Type} (k : Policy P) (t : Term P [a] b) (h : check k t) :=
  let p := compact k t h
  (stats t,stats p,stats (cleanup p).code,stats (narrowCode k t h).code)

#eval rows Capability.Partial.allowed Capability.Partial.dead (by rfl)
#eval [0,4,64,256].map fun n => rows Deep.policy (Deep.dead n) (by rfl)
#eval [0,4,64,256].map fun n => rows Example.policy (Example.withDead n) (Example.admitted n)

end FirstOrderCompiler.Support.Demand
