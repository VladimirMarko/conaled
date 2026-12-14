import TreeSentence

/-! Fitting windows and the shared trace in the two-sorted language. -/
namespace ReverseMath.Monitor.Sentences
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
variable {m n : ℕ} {𝔐 : Model} [RCA₀ 𝔐]

attribute [local simp] all ex conj disj imp equiv not sets some_set functions
  holds_less holds_mem holds_seq holds_same holds_call Arg.val Binary.run
  var zero one pairOf nth

def passes (f h e : Fin m) (s i : Fin n) : Form m n :=
  ∃¹ ∃¹ (call f (var i.succ.succ) (var 1) ⋏ call h (var 1) (var 0) ⋏
    less (var 0) (var s.succ.succ).len ⋏ reads e (var 1) (var s.succ.succ) zero)

/-- Set slots in order are the formula sequence, evaluation and horizon. -/
def windows : Form 3 n :=
  ∀¹ ∃¹ (binary 0 ⋏ (∀¹ (less (var 0) (var 2) 🡒 passes 0 2 1 1 0)))

def agrees (x : Fin m) (s : Fin n) : Form m n :=
  ∀¹ (less (var 0) (var s.succ).len 🡒
    (same (nth (var s.succ) (var 0)) one 🡘 mem x (var 0)))

/-- One shared trace (slot 0). Each row has its own window. -/
def common : Form 4 n :=
  ∀¹ ∃¹ (binary 0 ⋏ agrees 0 0 ⋏ passes 1 3 2 0 1)

def bound : Form 3 (n+1) :=
  ∀¹ ∃¹ ∃¹ (call 0 (var 2) (var 1) ⋏ call 2 (var 1) (var 0) ⋏ less (var 0) (var 3))

variable (H : Horizon 𝔐) (E : Evaluation 𝔐) (F : 𝔐.N → 𝔐.N) (v : Fin n → 𝔐.N)

theorem windows_iff :
    Holds ![Model.graph F, Model.graph E.r, Model.graph H.h] v windows ↔ Windows H E F := by
  simp [windows, passes, binary_iff, Windows, Reads, addr, reads, atCell, eq_comm]

theorem common_iff (X : Set 𝔐.N) :
    Holds ![X, Model.graph F, Model.graph E.r, Model.graph H.h] v common ↔ Common H E F X := by
  simp [common, passes, binary_iff, Common, Reads, addr, reads, atCell, agrees, AgreesWith, eq_comm]

theorem bound_iff (b : 𝔐.N) :
    Holds ![Model.graph F, Model.graph E.r, Model.graph H.h] (b :> v) bound ↔ ∀ i, H.h (F i) < b := by
  simp [bound]

end ReverseMath.Monitor.Sentences
