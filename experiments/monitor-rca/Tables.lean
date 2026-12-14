import Graphs

/-! Quantify over total internal graphs satisfying the horizon and evaluation equations. -/
namespace ReverseMath.Monitor.Sentences
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
variable {m n : ℕ} {𝔐 : Model} [RCA₀ 𝔐]

abbrev var (i : Fin n) := Arg.var i
abbrev zero : Arg n := .zero
abbrev one : Arg n := .next zero
abbrev pairOf (x y : Arg n) := Arg.bin .pair x y
abbrev nth (s i : Arg n) := Arg.bin .nth s i

def call (i : Fin m) (x y : Arg n) : Form m n := mem i (pairOf x y)

theorem holds_call (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) (i : Fin m) (x y : Arg n) :
    Holds S v (call i x y) ↔ ⟪x.val v, y.val v⟫ ∈ S i := holds_mem _ _ _ _

def total (i : Fin m) : Form m n :=
  (∀¹ ∃¹ call i (var 1) (var 0)) ⋏
  (∀¹ ∀¹ ∀¹ ((call i (var 2) (var 1) ⋏ call i (var 2) (var 0)) 🡒 same (var 1) (var 0)))

attribute [local simp] all ex conj imp holds_call holds_same Arg.val var

/-- Pairing covers every number. Thus functionality and totality characterize the
whole set, even when the model has nonstandard elements. -/
theorem graph_total (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) (i : Fin m)
    (hi : S i ∈ 𝔐.sets) :
    Holds S v (total i) ↔ ∃ f ∈ 𝔐.funs, Model.graph f = S i := by
  simp [total]
  constructor
  · rintro ⟨h, l⟩
    exact Model.exists_mem_funs_of_isFunction hi h (fun a b c hb hc => l a b c hb hc)
      (fun p _ => ⟨_, _, (pair_unpair p).symm⟩)
  · rintro ⟨f, _, e⟩
    rw [← e]
    simp

def allFun (p : Form (m+1) n) : Form m n := ∀² (total 0 🡒 p)

theorem functions (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) (p : Form (m+1) n) :
    Holds S v (allFun p) ↔ ∀ f ∈ 𝔐.funs, Holds (Model.graph f :> S) v p := by
  rw [allFun, sets]
  constructor
  · intro h f hf
    exact (imp _ _ _ _).mp (h _ hf) ((graph_total _ _ _ hf).mpr ⟨f, hf, rfl⟩)
  · intro h X hx
    apply (imp _ _ _ _).mpr
    intro ht
    obtain ⟨f, hf, he⟩ := (graph_total _ _ _ hx).mp ht
    change Model.graph f = X at he
    exact he ▸ h f hf

end ReverseMath.Monitor.Sentences

namespace ReverseMath.Monitor.Sentences
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
variable {m n : ℕ} {𝔐 : Model} [RCA₀ 𝔐]

attribute [local simp] all ex conj disj imp equiv not sets some_set functions
  holds_less holds_mem holds_seq holds_same holds_call Arg.val Binary.run
  var zero one pairOf nth

abbrev negOf (x : Arg n) := (pairOf zero x).next
abbrev nextOf (x : Arg n) := (pairOf x.next zero).next
abbrev andOf (x y : Arg n) := (pairOf x.next y.next).next

def widths (i : Fin m) : Form m n :=
  call i zero zero ⋏
  (∀¹ ∀¹ (call i (var 1) (var 0) 🡒
    (call i (negOf (var 1)) (var 0) ⋏ call i (nextOf (var 1)) (var 0).next))) ⋏
  (∀¹ ∀¹ ∀¹ ∀¹ ((call i (var 3) (var 1) ⋏ call i (var 2) (var 0)) 🡒
    ((less (var 1) (var 0) 🡒 call i (andOf (var 3) (var 2)) (var 0)) ⋏
     (∼(less (var 1) (var 0)) 🡒 call i (andOf (var 3) (var 2)) (var 1)))))

def Shape (h : 𝔐.N → 𝔐.N) : Prop :=
  h 0 = 0 ∧ (∀ x, h (neg x) = h x ∧ h (step x) = h x + 1) ∧
  ∀ x y, h (both x y) = max (h x) (h y)

theorem widths_iff (h : 𝔐.N → 𝔐.N) (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) :
    Holds (Model.graph h :> S) v (widths 0) ↔ Shape h := by
  simp [widths, negOf, nextOf, andOf, Shape, neg, step, both]
  apply and_congr (eq_comm)
  apply and_congr
  · simp [eq_comm]
  · apply forall_congr'
    intro x
    apply forall_congr'
    intro y
    by_cases hxy : h x < h y
    · simp [hxy, not_le.mpr hxy, max_eq_right hxy.le, eq_comm]
    · simp [hxy, le_of_not_gt hxy, eq_comm]

def atCell (c s k : Arg n) := pairOf c (pairOf s (.bin .sub s.len k))
def reads (i : Fin m) (c s k : Arg n) : Form m n := call i (atCell c s k) one

def cells (i : Fin m) : Form m n :=
  (∀¹ ∀¹ (less (var 0) (var 1).len 🡒
    (reads i zero (var 1) (var 0) 🡘 same (nth (var 1) (var 0)) one))) ⋏
  (∀¹ ∀¹ ∀¹ ((reads i (negOf (var 2)) (var 1) (var 0) 🡘
    ∼(reads i (var 2) (var 1) (var 0))) ⋏
    (reads i (nextOf (var 2)) (var 1) (var 0) 🡘 reads i (var 2) (var 1) (var 0).next))) ⋏
  (∀¹ ∀¹ ∀¹ ∀¹ (reads i (andOf (var 3) (var 2)) (var 1) (var 0) 🡘
    (reads i (var 3) (var 1) (var 0) ⋏ reads i (var 2) (var 1) (var 0))))

def Cells (r : 𝔐.N → 𝔐.N) : Prop :=
  (∀ s k, k < lh s → (Reads r 0 s k ↔ znth s k = 1)) ∧
  (∀ x s k, (Reads r (neg x) s k ↔ ¬Reads r x s k) ∧
    (Reads r (step x) s k ↔ Reads r x s (k+1))) ∧
  ∀ x y s k, Reads r (both x y) s k ↔ Reads r x s k ∧ Reads r y s k

theorem cells_iff (r : 𝔐.N → 𝔐.N) (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) :
    Holds (Model.graph r :> S) v (cells 0) ↔ Cells r := by
  simp [cells, reads, atCell, negOf, nextOf, andOf, Cells, Reads, addr, neg, step, both, eq_comm]

/-- The two newest set slots in the body are evaluation (0) and horizon (1). -/
def tables (p : Form (m+2) n) : Form m n :=
  allFun (widths 0 🡒 allFun (cells 0 🡒 p))

theorem tables_iff (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) (p : Form (m+2) n) :
    Holds S v (tables p) ↔ ∀ (H : Horizon 𝔐) (E : Evaluation 𝔐),
      Holds (Model.graph E.r :> Model.graph H.h :> S) v p := by
  simp only [tables, functions, imp, widths_iff, cells_iff]
  constructor
  · intro h H E
    exact h _ H.mem ⟨H.atom, fun x => ⟨H.not x, H.next x⟩, H.and⟩ _ E.mem
      ⟨E.atom, fun x s k => ⟨E.not x s k, E.next x s k⟩, E.and⟩
  · rintro h f hf ⟨a, b, c⟩ g hg ⟨d, e, l⟩
    exact h ⟨f, hf, a, fun x => (b x).1, fun x => (b x).2, c⟩
      ⟨g, hg, d, fun x s k => (e x s k).1, fun x s k => (e x s k).2, l⟩

end ReverseMath.Monitor.Sentences
