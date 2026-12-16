import Examples.WordLookup
import Applications.Parallel.PrefixChunkCost

/-! Saved stack lookup and equal-width rebinding. -/
namespace StackMachine.Wiring
open SquareKit.Author Applications.Parallel.PrefixDAG Chunks
variable {A M : Type} [Monoid M] {v : View A M} {μ : A → M} {u : List A}

def View.rope (v : View A M) :=
  indexAt (fun i => (v.cached i).width) v.table v.root

theorem View.Valid.models_rope (h : v.Valid μ u) : Models v.chunks v.rope u := by
  unfold rope
  simp only [h.2.1]
  exact models h.1

theorem compiled_rope (c : BinaryCode) (s : Tail) (z : Stack Nat s)
    (μ : A → M) (x y : List A) :
    let compiled := build c s z
    let v := prepare μ compiled.1 compiled.2.1 x y
    compiled.2.2 = mapStack Sum.inl s z ∧ Models v.chunks v.rope (binaryValue (List A) List.append c x y) :=
  ⟨saved c s z, (prepared μ x y c s z).models_rope⟩

end StackMachine.Wiring

namespace StackMachine.Wiring
open Applications.Parallel.PrefixDAG Chunks

theorem reuse_rope {A M : Type} [Monoid M] (μ : A → M) (w : Plan) (root : Ref)
    {x y a b : List A} (left : x.length = a.length) (right : y.length = b.length) :
    (prepare μ w root x y).rope = (prepare μ w root a b).rope := by
  have dims : (fun i : Nat => (if i = 0 then measureOf μ x else measureOf μ y).width) =
      (fun i : Nat => (if i = 0 then measureOf μ a else measureOf μ b).width) := by
    funext i
    split
    · exact left
    · exact right
  simp only [View.rope,prepare,indexAt,dims]
  congr 1
  exact independent _ _

end StackMachine.Wiring

namespace StackMachine.Wiring
open Applications.Parallel.PrefixDAG Chunks

private def bindLetters (x y : List Bool) :=
  let c := build both [] ()
  prepare (fun b : Bool => Multiplicative.ofAdd (if b then 1 else 0 : Nat)) c.1 c.2.1 x y

/-- Total length and count of true letters both agree. Moving a chunk
boundary nevertheless invalidates a tree containing the old widths. -/
private theorem stale_widths :
    let old := bindLetters [false] [true,false]
    let new := bindLetters [false,true] [false]
    old.info.width = new.info.width ∧ old.info.total = new.info.total ∧
      (get new.chunks old.rope 1).1 = some false ∧
      (get new.chunks new.rope 1).1 = some true ∧
      (new.get 1).1 = some true := by decide

private theorem saved_discard :
    let c := build discard [.base] (0,())
    let v := prepare (fun _ : Bool => (1 : Multiplicative Nat)) c.1 c.2.1 [false] [true]
    c.2.2 = (.inl 0,()) ∧ v.n = 1 ∧ (Chunks.emit v.chunks v.rope []).1 = [false] := by decide

end StackMachine.Wiring

namespace StackMachine.Wiring
open SquareKit.Author Applications.Parallel.PrefixDAG Chunks

/-- A compiled client can read any letter or the whole word with a common
quadratic bound on the pool of links across all gate rows. -/
theorem compiled_reads {A M : Type} [Monoid M] (c : BinaryCode) (s : Tail)
    (z : Stack Nat s) (μ : A → M) (x y : List A) (i : Nat) :
    let compiled := build c s z
    let v := prepare μ compiled.1 compiled.2.1 x y
    let word := binaryValue (List A) List.append c x y
    let width := fun j => (v.cached j).width
    ((get v.chunks v.rope i).1 = word[i]? ∧
      (get v.chunks v.rope i).2 ≤ 3 * Nat.clog 2 v.rope.info.count + 1) ∧
    ((Chunks.emit v.chunks v.rope []).1 = word ∧
      (Chunks.emit v.chunks v.rope []).2 ≤ 2 * word.length + 1) ∧
    ∃ pool, Contains pool (Chunks.build width v.table v.n) ∧
      pool.length = charge width v.table v.n ∧ pool.length ≤ v.n * (3 + 9 * v.n) := by
  have h := (compiled_rope c s z μ x y).2
  exact ⟨h.lookup i, h.enumerate, shared _ _ _⟩

end StackMachine.Wiring
