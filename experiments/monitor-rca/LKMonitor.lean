import LKPortable

/-! Restricted provability for the exact monitor sentences. The positive results
prove nonemptiness of proof types. No proof-code extraction is assumed. -/

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

namespace Portable
open Sentences (Form Arg)
variable {m n : ℕ}

theorem counter {p : Form 0 0} (h : Portable p) : Sentences.CountermodelProperty p := by
  intro hn
  obtain ⟨s, _, hs, hp⟩ := raw_counter hn
  obtain ⟨B, ⟨d⟩⟩ := normalize s hs
  refine (Sentences.counter_iff p).mpr ⟨B, d.rca hs, fun yes => hp ?_⟩
  have k := h d ![] ![]
  rw [Subsingleton.elim (Set.image d.π ∘ (![] : Fin 0 → Set s.Dom)) ![],
    Subsingleton.elim (d.π ∘ (![] : Fin 0 → s.Dom)) ![]] at k
  exact k.mp yes

-- Allow nested side conditions from the graph, table and tree constructors.
attribute [local simp] mem seq less same conj disj imp equiv neg all ex sets some_set

lemma call (i : Fin m) (x y : Arg n) : Portable (Sentences.call i x y) := mem _ _
lemma total (i : Fin m) : Portable (n := n) (Sentences.total i) := by
  simp (config := { maxDischargeDepth := 12 }) [Sentences.total, call]
lemma function {p : Form (m+1) n} (h : Portable p) : Portable (Sentences.allFun p) :=
  sets (imp (total _) h)

lemma binary (i : Fin n) : Portable (m := m) (Sentences.binary i) := by
  simp (config := { maxDischargeDepth := 12 }) [Sentences.binary]

attribute [local simp] call total function binary

lemma tree (i : Fin m) : Portable (n := n) (Sentences.tree i) := by
  simp (config := { maxDischargeDepth := 12 }) [Sentences.tree]

lemma weak : Portable Sentences.weak := by
  simp (config := { maxDischargeDepth := 12 }) [Sentences.weak, tree, Sentences.path, Sentences.unbounded]

lemma weak_fun : Portable Sentences.weakFun := by
  simp (config := { maxDischargeDepth := 12 }) [Sentences.weakFun, tree, Sentences.funPath, Sentences.unbounded, Sentences.someFun]

lemma widths (i : Fin m) : Portable (n := n) (Sentences.widths i) := by
  simp (config := { maxDischargeDepth := 12 }) [Sentences.widths]

lemma cells (i : Fin m) : Portable (n := n) (Sentences.cells i) := by
  simp (config := { maxDischargeDepth := 12 }) [Sentences.cells, Sentences.reads]

lemma tables {p : Form (m+2) n} (h : Portable p) : Portable (Sentences.tables p) :=
  function (imp (widths _) (function (imp (cells _) h)))

lemma passes (f h e : Fin m) (s i : Fin n) : Portable (Sentences.passes f h e s i) := by
  simp (config := { maxDischargeDepth := 12 }) [Sentences.passes, Sentences.reads]

lemma windows : Portable (n := n) Sentences.windows := by
  simp (config := { maxDischargeDepth := 12 }) [Sentences.windows, passes]

lemma common : Portable (n := n) Sentences.common := by
  simp (config := { maxDischargeDepth := 12 }) [Sentences.common, Sentences.agrees, passes]

lemma bound : Portable (n := n+1) Sentences.bound := by
  simp (config := { maxDischargeDepth := 12 }) [Sentences.bound]

theorem compact : Portable Sentences.compact :=
  tables (function (imp windows (some_set common)))

theorem fixed : Portable Sentences.fixed :=
  tables (function (all (imp bound (imp windows (some_set common)))))

end Portable

open Sentences

/-- Apply the two countermodel properties requested by the original conditional result. -/
theorem targets :
    (Deduction.rca₀Calculus ⊢ (compact 🡘 weak)) ∧ (Deduction.rca₀Calculus ⊢ fixed) :=
  conditional_targets (Portable.counter (Portable.equiv Portable.compact Portable.weak))
    (Portable.counter Portable.fixed)

end ReverseMath.Monitor.Restricted

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

/-- For this fragment, validity in small models suffices for restricted provability. -/
theorem exact_logic {p : SecondOrder.Sentence ℒₒᵣ} (h : Portable p) :
    (Deduction.rca₀Calculus ⊢ p) ↔ ∀ (B : Model.{0}) [RCA₀ B], B.Models p :=
  ⟨Deduction.rca₀_sound, Sentences.transfer (Portable.counter h)⟩

open Sentences in
theorem function_target : Deduction.rca₀Calculus ⊢ (compact 🡘 weakFun) :=
  (exact_logic (Portable.equiv Portable.compact Portable.weak_fun)).mpr function_valid

theorem negative : ¬ (Deduction.rca₀Calculus ⊢ Sentences.compact) := Sentences.unprovable

/-- Bare membership would force every cover to be injective, since
portability also ranges over assignments outside the set domain. -/
theorem injective_of_bare (h : Portable (m := 1) (n := 1) (.bvar 0 #0))
    {s u : Raw} (c : Cover s u) : Function.Injective c.π := by
  intro x y e
  have a := h c ![{y}] ![x]
  exact a.mp (show c.π x ∈ c.π '' ({y} : Set s.Dom) from ⟨y, rfl, e.symm⟩)

/-- Duplicate the numbers. This tests the transfer contract only.
There is no claim that induction holds in this structure. -/
def duplicate (u : Raw) : Raw where
  Dom := u.Dom × Bool
  nonempty := inferInstance
  struc := ⟨fun _ r v => (FirstOrder.Tarski.Structure.func r (Prod.fst ∘ v), false),
    fun _ r v => FirstOrder.Tarski.Structure.rel r (Prod.fst ∘ v)⟩
  sets := Set.preimage Prod.fst '' u.sets

def projection (B : Model.{0}) [RCA₀ B] : Cover (duplicate B.toStruc) B.toStruc where
  π := Prod.fst
  onto x := ⟨(x, false), rfl⟩
  image := by
    have j : Function.Surjective (Prod.fst : B.toStruc.Dom × Bool → _) :=
      fun x => ⟨(x, false), rfl⟩
    change B.toStruc.sets = Set.image Prod.fst '' (Set.preimage Prod.fst '' B.toStruc.sets)
    rw [Set.image_image]
    simp [Set.image_preimage_eq _ j]
  term := by
    intro n t e
    change t.val (M := B.toStruc.Dom) (Prod.fst ∘ e) Empty.elim =
      Prod.fst (t.val (M := (duplicate B.toStruc).Dom) e Empty.elim)
    induction t with
    | bvar => rfl
    | fvar x => exact nomatch x
    | func r v ih =>
      exact congrArg (FirstOrder.Tarski.Structure.func r (M := B.toStruc.Dom)) (funext ih)
  rel := fun _ _ => Iff.rfl
  basic := RCA₀.basic

theorem bare_failure : ¬ Portable (m := 1) (n := 1) (.bvar 0 #0) := by
  intro h
  let x := Classical.arbitrary Model.REC.toStruc.Dom
  have k := injective_of_bare h (projection Model.REC)
    (a₁ := (x, false)) (a₂ := (x, true)) rfl
  exact Bool.false_ne_true (congrArg Prod.snd k)

end ReverseMath.Monitor.Restricted
