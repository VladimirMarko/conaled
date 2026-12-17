import Splice
import Cuts

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks.Pull
open FirstOrderCompiler
open Progress.Sequence (Step through pair Cursor meaning Simulates)
open SquareKit.PartialSpine

abbrev V (a : Ty) := Val Nat a
abbrev Fn (a b : Ty) := Expr [a] b
def applyTo {a b : Ty} (f : Fn a b) (v : V a) := eval denote f ((),v)

structure Demand where
  live : Option (Fn .base .base)
  reject : Fn .base .base

structure Loop (s : Ty) where
  seed : Expr [] s
  read : Fn s .base
  update : Fn s s
  policy : Demand

variable {s t : Ty}

def Loop.beginAt (l : Loop s) := eval denote l.seed ()

def Demand.more (c : Demand) (x : Nat) : Bool :=
  match c.live with
  | none => true
  | some e => test (applyTo e x)

def Loop.source (l : Loop s) : Step (V s) Nat := fun x =>
  let v := applyTo l.read x
  if l.policy.more v then .inl (some (v,applyTo l.update x)) else .inl none

def Demand.keep (c : Demand) (v : Nat) := !(test (applyTo c.reject v))

def Loop.tick (l : Loop s) : Step (V s) Nat :=
  through (fun v => if l.policy.keep v then some v else none) l.source

noncomputable def Loop.ideal (l : Loop s) :=
  Observations.filter (some ∘ l.policy.keep) (meaning l.source l.beginAt)

theorem Loop.sequence (l : Loop s) : meaning l.tick l.beginAt = l.ideal :=
  Progress.Sequence.filter_square _ _ _

structure Pipeline (s t : Ty) where
  left : Loop s
  right : Loop t
  post : Fn two two

abbrev Private (s t : Ty) := Cursor (V s) (V t) Nat

def Pipeline.beginAt (k : Pipeline s t) : Private s t :=
  ⟨k.left.beginAt,k.right.beginAt,none⟩

def Pipeline.tick (k : Pipeline s t) : Step (Private s t) (Nat × Nat) :=
  through (some ∘ applyTo k.post) (pair k.left.tick k.right.tick)

noncomputable def Pipeline.ideal (k : Pipeline s t) :=
  Observations.map (applyTo k.post) (Observations.zipLeft k.left.ideal k.right.ideal)

theorem Pipeline.sequence (k : Pipeline s t) :
    meaning k.tick k.beginAt = k.ideal := by
  rw [tick,beginAt,Progress.Sequence.map_square,Progress.Sequence.pair_square,
    Loop.sequence,Loop.sequence]
  rfl

end StreamBlocks.Pull
