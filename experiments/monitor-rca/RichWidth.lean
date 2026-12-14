import RichCases

/-! A second client of the tag dispatch. Name every lookup by its result slot. -/
namespace ReverseMath.Monitor.Rich.Logic
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
open Sentences Restricted
variable {m n : ℕ} {𝔐 : Model} [RCA₀ 𝔐]

def lookup (i : Fin m) (x : Arg (n+1)) (p : Form m (n+1)) : Form m n :=
  ∀¹ (call i x (var 0) 🡒 p)

def larger (x y : Fin n) (p : Fin n → Form m n) : Form m n :=
  select (∼(less (var y) (var x))) (p y) (p x)

/-- Read old(w), self(w), self(x), self(y), self(a), self(b), self(c)
where c = (t,w), w = (x,y) and y = (a,b). -/
def measureRow (old self : Fin m) : Form m 4 :=
  lookup old (pairOf (var 3) (pairOf (var 2) (var 1))) <|
  lookup self (pairOf (var 4) (pairOf (var 3) (var 2))) <|
  lookup self (var 5) <|
  lookup self (pairOf (var 5) (var 4)) <|
  lookup self (var 6) <|
  lookup self (var 6) <|
  lookup self (pairOf (var 10) (pairOf (var 9) (pairOf (var 8) (var 7)))) <|
    dispatch 10 (same (var 0) (var 6)) (same (var 0) zero)
      (same (var 0) (var 5)) (same (var 0) (var 5).next)
      (larger 4 3 (fun i => same (var 0) (var i))) (larger 2 1 (plus 0 9))

def widths : Form 4 0 := ∀¹ ∀¹ ∀¹ ∀¹ measureRow 1 3

theorem measure_iff (e h r w : 𝔐.N → 𝔐.N) :
    Holds ![Model.graph e, Model.graph h, Model.graph r, Model.graph w] ![] widths ↔
      ∀ c, w c = (measure h).atCode c w := by
  rw [← codes]
  simp [widths, all, measureRow, lookup, imp, holds_call, Arg.val, var, pairOf, Binary.run,
    dispatch_iff, larger, select_iff, holds_same, holds_less, zero, plus_iff, Layer.atCode,
    measure, Sentences.not, branch_eq, max_def]
  refine forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  split_ifs <;> rfl

theorem portable_lookup (i : Fin m) (x : Arg (n+1)) {p : Form m (n+1)} (h : Portable p) :
    Portable (lookup i x p) :=
  Portable.all <| Portable.imp (Portable.call _ _ _) h

theorem portable_measure (old self : Fin m) : Portable (measureRow old self) := by
  simp (config := { maxDischargeDepth := 12 }) [measureRow, portable_dispatch, portable_lookup,
    larger, portable_select, Portable.neg, Portable.less, Portable.same, portable_plus]

theorem portable_widths : Portable widths :=
  Portable.all <| Portable.all <| Portable.all <| Portable.all <| portable_measure _ _

end ReverseMath.Monitor.Rich.Logic
