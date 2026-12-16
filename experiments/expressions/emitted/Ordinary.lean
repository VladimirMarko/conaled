import Budgets

set_option autoImplicit false
set_option warningAsError true

namespace StreamBlocks.Ordinary
open FirstOrderCompiler StackMachine Progress.Sequence CounterZip

abbrev full := Ty.prod (.prod two two) two
abbrev result := Ty.prod (.prod .base two) full
abbrev rest := [Ty.base, full]
abbrev V := Term Op rest .base
abbrev Pair := Term Op rest two

def init : Term Op [] full := .pair seed (.pair (num 0) (num 0))
def flagIn : Term Op [full] .base := .fst (.snd (.var .here))
def current (isRight : Bool) : Term Op [full] two :=
  if isRight then .snd (.fst (.var .here)) else .fst (.fst (.var .here))
def prior : Term Op rest full := .var (.there .here)
def fstState : Pair := .fst (.fst prior)
def sndState : Pair := .snd (.fst prior)
def next (a : Pair) : Pair := .pair (.snd a) (.prim .inc (.fst a))

def provide (tag : Nat) (x y : V) (l r extra : Pair) : Block Op rest result :=
  .give (.pair (.pair (num tag) (.pair x y)) (.pair (.pair l r) extra))

def empty : Pair := .pair (num 0) (num 0)

def first (p : Nat) : Block Op [full] result :=
  .bind (.prim .add (current false))
    (.branch (.prim .rem (.pair (.var .here) (num p)))
      (provide 1 (num 0) (num 0) (next fstState) sndState empty)
      (provide 1 (num 0) (num 0) (next fstState) sndState (.pair (num 1) (.var .here))))

def second (q : Nat) : Block Op [full] result :=
  .bind (.prim .add (current true))
    (.branch (.prim .rem (.pair (.var .here) (num q)))
      (provide 1 (num 0) (num 0) fstState (next sndState) (.snd prior))
      (provide 2 (.snd (.snd prior)) (.var .here) fstState (next sndState) empty))

def programBody (p q : Nat) : Block Op [full] result :=
  .branch flagIn (second q) (first p)

def encode (s : Place) : Val Nat full := ((s.left,s.right), (pack (project s)).2)

def transition (k : Flow Op (context [full]) [] result []) : Step (Val Nat full) State :=
  fun s => unpackAt full (k.execute denote test (((),s),())).1.1

def startCode := compileCode init []

theorem started : (run denote startCode ((),())).1 = encode start := by
  rw [startCode, compileCode_correct denote init [] () ()]
  rfl

theorem sim (p q : Nat) :
    Simulates (embed (program p q)) (transition ((programBody p q).emit [])) encode := by
  intro s
  unfold transition
  rw [Block.sound]
  rcases s with ⟨a,b,_|x⟩
  · by_cases h : (a.1 + a.2) % p = 0 <;>
      simp [programBody, flagIn, Block.eval, first, current, provide, empty, encode,
        next, fstState, sndState, prior, num, denote, test, eval, lookup, unpackAt,
        pack, project, embed, program, Pulls.pair, side, Progress.filterProducer,
        show ∀ v, (counter v).1 = v.1 + v.2 from fun _ => rfl, h] <;> rfl
  · by_cases h : (b.1 + b.2) % q = 0 <;>
      simp [programBody, flagIn, Block.eval, second, current, provide, empty, encode,
        next, fstState, sndState, prior, num, denote, test, eval, lookup, unpackAt,
        pack, project, embed, program, Pulls.pair, side, Progress.filterProducer,
        show ∀ v, (counter v).1 = v.1 + v.2 from fun _ => rfl, h] <;> rfl

end StreamBlocks.Ordinary
