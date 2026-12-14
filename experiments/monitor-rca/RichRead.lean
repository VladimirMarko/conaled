import RichCases

/-! The read equation uses the until witness and all earlier offsets directly. -/
namespace ReverseMath.Monitor.Rich.Logic
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
open Sentences Restricted
variable {m n : ℕ} {𝔐 : Model} [RCA₀ 𝔐]

def later (i : Fin m) (c s k d : Fin n) : Form m n :=
  ∃¹ (plus 0 k.succ d.succ ⋏ reads i (var c.succ) (var s.succ) (var 0))

/-- Variables, oldest first, are tag, parameter, left, right, sequence and time. -/
def directRow (old self : Fin m) : Form m 6 :=
  let y := pairOf (var 3) (var 2)
  let w := pairOf (var 4) y
  let test := reads old zero (var 1) (var 0)
  reads self (pairOf (var 5) w) (var 1) (var 0) 🡘
    dispatch 5 (reads old w (var 1) (var 0))
      ((test ⋏ same y one) ⋎ ((∼test) ⋏ same (var 4) one))
      (∼(reads self w (var 1) (var 0)))
      (reads self w (var 1) (var 0).next)
      (reads self (var 4) (var 1) (var 0) ⋏ reads self y (var 1) (var 0))
      (∃¹ ((∼(less (var 5) (var 0))) ⋏ later self 3 2 1 0 ⋏
        (∀¹ (less (var 0) (var 1) 🡒 later self 5 3 2 0))))

def direct : Form 4 0 := ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ directRow 0 2

theorem direct_iff (e h r w : 𝔐.N → 𝔐.N) :
    Holds ![Model.graph e, Model.graph h, Model.graph r, Model.graph w] ![] direct ↔
      ∀ c s k, Reads r c s k ↔
        inspect c (fun a => Reads e a s k) (fun a d => Reads r a s (k+d)) := by
  rw [← codes]
  simp [direct, all, directRow, equiv, dispatch_iff, inspect, ex, conj, disj,
    Sentences.not, imp, holds_same, holds_less, later, plus_iff, reads, holds_call,
    atCell, Arg.val, Binary.run, var, one, zero, pairOf, Reads, addr, eq_comm]

theorem portable_later (i : Fin m) (c s k d : Fin n) : Portable (later i c s k d) :=
  Portable.ex (Portable.conj (portable_plus _ _ _) (Portable.call _ _ _))

theorem portable_row (old self : Fin m) : Portable (directRow old self) := by
  simp (config := { maxDischargeDepth := 12 }) [directRow, portable_dispatch, Portable.equiv,
    Portable.conj, Portable.neg, Portable.disj, Portable.all, Portable.ex, Portable.imp,
    Portable.less, Portable.same, portable_later, reads, Portable.call]

theorem portable_direct : Portable direct :=
  Portable.all <| Portable.all <| Portable.all <| Portable.all <| Portable.all <|
    Portable.all <| portable_row _ _

end ReverseMath.Monitor.Rich.Logic
