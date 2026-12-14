import Countermodel

/-! Compile arithmetic expressions to graph formulas and interpret their logical context. -/
namespace ReverseMath.Monitor.Sentences
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

abbrev Form (m n : ℕ) := SecondOrder.Semiformula ℒₒᵣ Empty Empty m n

variable {m n k : ℕ} {𝔐 : Model} [RCA₀ 𝔐]

/-- Reindex a first-order graph definition before embedding it into arithmetic with sets. -/
def use (φ : FirstOrder.Semiformula ℒₒᵣ Empty k) (args : Fin k → Fin n) : Form m n :=
  FirstOrder.Semiformula.toSecondOrder Empty m
    (FirstOrder.Rew.subst (fun i => (#(args i) : Semiterm ℒₒᵣ Empty n)) ▹ φ)

def Holds (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N) (φ : Form m n) :=
  φ.Eval 𝔐.sets Empty.elim Empty.elim S v

variable (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N)

omit [RCA₀ 𝔐] in
theorem holds_use (φ : FirstOrder.Semiformula ℒₒᵣ Empty k) (args : Fin k → Fin n) :
    Holds S v (use φ args) ↔ FirstOrder.Semiformula.Evalb (v ∘ args) φ := by
  unfold Holds use
  rw [eval_toSecondOrder, FirstOrder.Semiformula.eval_rew]
  simp [Function.comp_def, FirstOrder.Semiformula.Evalb]

def pairing (z x y : Fin n) : Form m n := use pairDef.val ![z, x, y]

theorem holds_pairing (z x y : Fin n) :
    Holds S v (pairing z x y) ↔ v z = ⟪v x, v y⟫ := by
  rw [pairing, holds_use, (pair_defined (V := 𝔐.N)).iff]
  rfl

inductive Binary where
  | pair | sub | nth

def Binary.rel (b : Binary) (z x y : Fin n) : Form m n :=
  match b with
  | .pair => pairing z x y
  | .sub => use subDef.val ![z, x, y]
  | .nth => use znthDef.val ![z, x, y]

noncomputable def Binary.run (b : Binary) (x y : 𝔐.N) : 𝔐.N :=
  match b with
  | .pair => ⟪x, y⟫
  | .sub => x - y
  | .nth => znth x y

theorem holds_rel (b : Binary) (z x y : Fin n) :
    Holds S v (b.rel z x y) ↔ v z = b.run (v x) (v y) := by
  cases b with
  | pair => exact holds_pairing S v z x y
  | sub =>
    rw [Binary.rel, holds_use, (sub_defined (V := 𝔐.N)).iff]
    rfl
  | nth =>
    rw [Binary.rel, holds_use, (znth_defined (V := 𝔐.N)).iff]
    rfl

inductive Arg (n : ℕ) where
  | var (i : Fin n)
  | zero
  | next (x : Arg n)
  | len (x : Arg n)
  | bin (b : Binary) (x y : Arg n)

namespace Arg
noncomputable def val (v : Fin n → 𝔐.N) : Arg n → 𝔐.N
  | .var i => v i
  | .zero => 0
  | .next x => val v x + 1
  | .len x => lh (val v x)
  | .bin b x y => b.run (val v x) (val v y)

/-- Each new number binder shifts the old inputs and the result slot together. -/
def graph : Arg n → {k : ℕ} → (Fin n → Fin k) → Fin k → Form m k
  | .var i, _, σ, z => eqFormula #z #(σ i)
  | .zero, _, _, z => eqFormula #z Deduction.zeroTerm
  | .next x, _, σ, z =>
    ∃¹ (x.graph (Fin.succ ∘ σ) 0 ⋏ eqFormula #z.succ (Deduction.succTerm #0))
  | .len x, _, σ, z =>
    ∃¹ (x.graph (Fin.succ ∘ σ) 0 ⋏ use lhDef.val ![z.succ, 0])
  | .bin b x y, _, σ, z =>
    ∃¹ (x.graph (Fin.succ ∘ σ) 0 ⋏
      (∃¹ (y.graph (Fin.succ ∘ Fin.succ ∘ σ) 0 ⋏ b.rel z.succ.succ 1 0)))

theorem length (z x : Fin n) :
    Holds S v (use lhDef.val ![z, x]) ↔ v z = lh (v x) := by
  rw [holds_use, (lh_defined (V := 𝔐.N)).iff]
  rfl

theorem graph_iff (a : Arg k) (σ : Fin k → Fin n) (z : Fin n) :
    Holds S v (a.graph σ z) ↔ v z = a.val (v ∘ σ) := by
  induction a generalizing n with
  | var i =>
    rw [graph, Holds, eval_eqFormula]
    rfl
  | zero =>
    rw [graph, Holds, eval_eqFormula]
    simp [Deduction.zeroTerm, val]
  | next x ih =>
    unfold Holds at *
    simp only [graph, SecondOrder.Semiformula.eval_exs₀, LogicalConnective.HomClass.map_and,
      ih, eval_eqFormula]
    simp [val, Deduction.succTerm, Function.comp_def]
    rfl
  | len x ih =>
    unfold Holds at *
    simp [graph, ih, val, Function.comp_def]
    apply (length _ _ _ _).trans
    rfl
  | bin b x y l r =>
    unfold Holds at *
    simp [graph, l, r, val, Function.comp_def]
    apply (holds_rel _ _ _ _ _ _).trans
    rfl

end Arg
end ReverseMath.Monitor.Sentences

namespace ReverseMath.Monitor.Sentences
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

variable {m n k : ℕ} {𝔐 : Model}
variable (S : Fin m → Set 𝔐.N) (v : Fin n → 𝔐.N)

theorem conj (p q : Form m n) : Holds S v (p ⋏ q) ↔ Holds S v p ∧ Holds S v q := by
  simp [Holds]
theorem disj (p q : Form m n) : Holds S v (p ⋎ q) ↔ Holds S v p ∨ Holds S v q := by
  simp [Holds]
theorem imp (p q : Form m n) : Holds S v (p 🡒 q) ↔ (Holds S v p → Holds S v q) := by
  simp [Holds]
theorem equiv (p q : Form m n) : Holds S v (p 🡘 q) ↔ (Holds S v p ↔ Holds S v q) := by
  simp [Holds]
theorem not (p : Form m n) : Holds S v (∼p) ↔ ¬Holds S v p := by simp [Holds]
theorem all (p : Form m (n+1)) : Holds S v (∀¹ p) ↔ ∀ x, Holds S (x :> v) p := by simp [Holds]
theorem ex (p : Form m (n+1)) : Holds S v (∃¹ p) ↔ ∃ x, Holds S (x :> v) p := by simp [Holds]
theorem sets (p : Form (m+1) n) :
    Holds S v (∀² p) ↔ ∀ X ∈ 𝔐.sets, Holds (X :> S) v p := by simp [Holds]
theorem some_set (p : Form (m+1) n) :
    Holds S v (∃² p) ↔ ∃ X ∈ 𝔐.sets, Holds (X :> S) v p := by simp [Holds]

def less (x y : Arg n) : Form m n :=
  ∃¹ (x.graph Fin.succ 0 ⋏
    (∃¹ (y.graph (Fin.succ ∘ Fin.succ) 0 ⋏ ltFormula #1 #0)))

def same (x y : Arg n) : Form m n :=
  ∃¹ (x.graph Fin.succ 0 ⋏
    (∃¹ (y.graph (Fin.succ ∘ Fin.succ) 0 ⋏ eqFormula #1 #0)))

def mem (X : Fin m) (x : Arg n) : Form m n :=
  ∃¹ (x.graph Fin.succ 0 ⋏ SecondOrder.Semiformula.bvar X #0)

def seq (x : Arg n) : Form m n :=
  ∃¹ (x.graph Fin.succ 0 ⋏ use seqDef.val ![0])

variable [RCA₀ 𝔐]

theorem holds_less (x y : Arg n) :
    Holds S v (less x y) ↔ x.val v < y.val v := by
  simp [less, ex, conj, Arg.graph_iff, Function.comp_def]
  rw [Holds, eval_ltFormula]
  rfl

theorem holds_same (x y : Arg n) :
    Holds S v (same x y) ↔ x.val v = y.val v := by
  simp [same, ex, conj, Arg.graph_iff, Function.comp_def]
  rw [Holds, eval_eqFormula]
  rfl

theorem holds_mem (X : Fin m) (x : Arg n) :
    Holds S v (mem X x) ↔ x.val v ∈ S X := by
  simp [mem, ex, conj, Arg.graph_iff, Function.comp_def]
  rw [Holds, SecondOrder.Semiformula.eval_bvar]
  rfl

theorem holds_seq (x : Arg n) :
    Holds S v (seq x) ↔ Arithmetic.Seq (x.val v) := by
  simp [seq, ex, conj, Arg.graph_iff, Function.comp_def]
  rw [holds_use, (seq_defined (V := 𝔐.N)).iff]
  rfl

end ReverseMath.Monitor.Sentences
