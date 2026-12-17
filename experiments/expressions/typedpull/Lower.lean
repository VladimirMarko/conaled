import Dispatch
set_option autoImplicit false
set_option warningAsError true

namespace StreamBlocks.Pull
open FirstOrderCompiler StackMachine
open Progress.Sequence (pair through Simulates)

variable {s t : Ty}

def first (l : Loop s) (t : Ty) : Code [layout s t] (result s t) :=
  let u := plug l.update (.fst (.fst (prior s t)))
  let r := Term.snd (.fst (prior s t))
  .bind (plug l.read (.fst (.fst (.var .here))))
    (branch l.policy top (stop s t)
      (send 1 empty u r empty)
      (send 1 empty u r (.pair (num 1) top)))

def second (s : Ty) (r : Loop t) (post : Fn two two) : Code [layout s t] (result s t) :=
  let u := plug r.update (.snd (.fst (prior s t)))
  let l := Term.fst (.fst (prior s t))
  let held := Term.snd (prior s t)
  .bind (plug r.read (.snd (.fst (.var .here))))
    (branch r.policy top (stop s t)
      (send 1 empty l u held)
      (send 2 (plug post (.pair (.snd held) top)) l u empty))

def Pipeline.body (k : Pipeline s t) : Code [layout s t] (result s t) :=
  .branch (.fst (.snd (.var .here))) (second s k.right k.post) (first k.left t)

def Pipeline.init (k : Pipeline s t) : Expr [] (layout s t) :=
  .pair (.pair k.left.seed k.right.seed) empty

def Pipeline.evalAt (k : Pipeline s t) (x : V (layout s t)) :=
  unpackAt (layout s t) (k.body.eval denote test ((),x))

theorem ordinary (k : Pipeline s t) : Simulates k.tick k.evalAt save := by
  rintro ⟨x,y,_|a⟩
  · change unpackAt _ ((first k.left t).eval denote test ((),((x,y),(0,0)))) = _
    unfold first
    rw [Block.eval, branch_eq]
    simp only [plug_eq,eval,lookup,top]
    cases h : k.left.policy.more (eval denote k.left.read ((),x)) <;>
      cases g : k.left.policy.keep (eval denote k.left.read ((),x)) <;>
      simp [Pipeline.tick,Loop.tick,Loop.source,pair,through,applyTo,h,g,
        send,Block.eval,plug_eq,prior,eval,lookup,stop] <;> rfl
  · change unpackAt _ ((second s k.right k.post).eval denote test ((),((x,y),(1,a)))) = _
    unfold second
    rw [Block.eval, branch_eq]
    simp only [plug_eq,eval,lookup,top]
    cases h : k.right.policy.more (eval denote k.right.read ((),y)) <;>
      cases g : k.right.policy.keep (eval denote k.right.read ((),y)) <;>
      simp [Pipeline.tick,Loop.tick,Loop.source,pair,through,applyTo,h,g,
        send,Block.eval,plug_eq,prior,eval,lookup,stop] <;> rfl

end StreamBlocks.Pull
