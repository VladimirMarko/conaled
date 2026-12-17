import Lower

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks.Pull
open FirstOrderCompiler StackMachine
open Progress.Sequence (Step Simulates meaning)
variable {s t : Ty}

structure Image (s t : Ty) where
  initial : Program Op .unit [] (layout s t) []
  tick : Flow Op (context [layout s t]) [] (result s t) []

def generate (k : Pipeline s t) : Image s t :=
  ⟨compileCode k.init [],k.body.emit []⟩

def Image.beginAt (i : Image s t) := (run denote i.initial ((),())).1
def Image.step (i : Image s t) : Step (V (layout s t)) (Nat × Nat) := fun v =>
  unpackAt (layout s t) (i.tick.execute denote test (((),v),())).1.1

theorem initialization (k : Pipeline s t) :
    (generate k).beginAt = save k.beginAt := by
  unfold generate Image.beginAt
  rw [compileCode_correct denote k.init [] () ()]
  rfl

theorem transition (k : Pipeline s t) :
    Simulates k.tick (generate k).step save := by
  intro x
  unfold Image.step generate
  rw [Block.sound]
  exact ordinary k x

theorem sequence (k : Pipeline s t) :
    meaning (generate k).step (generate k).beginAt = k.ideal := by
  rw [initialization,(transition k).meaning_eq,k.sequence]

theorem history (k : Pipeline s t) (ns : List Nat) :
    ns.foldl (Pulls.resume (sticky (generate k).step)) ([],some (generate k).beginAt) =
      Prod.map id (Option.map save) (ns.foldl (Pulls.resume (sticky k.tick)) ([],some k.beginAt)) := by
  rw [initialization]
  exact resume (transition k) (some k.beginAt) ns

end StreamBlocks.Pull
