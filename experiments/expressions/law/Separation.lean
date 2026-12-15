import Expansion
import SquareKit.FirstOrderComparison

/-! The implications from full recovery to exactness at two operations
to compatibility with word evaluation are strict. A separate invariant
applies to every term in the binary target. -/
namespace HandlerBounds
open SquareKit.Author ScopedFamily

def positive : Relational.RelRep := ⟨Word, Word, fun x _ => x ≠ []⟩

theorem nonempty_value (c : BinaryCode) (x y : Word) (hx : x ≠ []) (hy : y ≠ []) :
    binaryValue Word appendWord c x y ≠ [] := by
  have h : FirstOrderRelations.Compatible positive
      (binaryMeaning Word appendWord) (binaryMeaning Word appendWord) := by
    intro a b p u v huv
    cases p with
    | call name h =>
      have e : name = named 0 twoInputs := List.mem_singleton.mp h
      subst name
      change u.1 ≠ [] ∧ u.2 ≠ [] at huv
      change appendWord u.1 u.2 ≠ []
      exact fun z => huv.1 (List.append_eq_nil_iff.mp z).1
  exact FirstOrderRelations.eval_related _ _ _ h c (x := ((), x, y)) (y := ((), x, y))
    ⟨trivial, hx, hy⟩

/-- Even code outside the image of the recipe compiler cannot synthesize an empty result. -/
theorem no_empty_run (c : BinaryCode) (x y : Word) (hx : x ≠ []) (hy : y ≠ [])
    (s : Tail) (z : StackOf s) :
    binaryRun Word appendWord s c x y z ≠ ([], z) := by
  rw [executes]
  exact fun e => nonempty_value c x y hx hy (congrArg Prod.fst e)

example (s : Tail) (z : StackOf s) :
    binaryRun Word appendWord s (firstArg binarySig) [] [true] z = ([], z) :=
  executes _ _ _ _ _ _ _

theorem eval_constructors (r : Recipe) : r.eval Recipe.pair Recipe.seed Recipe.body = r := by
  induction r with
  | seed => rfl
  | body _ h => exact congrArg Recipe.body h
  | pair _ _ h k => exact congrArg₂ Recipe.pair h k

theorem determined {r : Recipe} {H : Handler}
    (law : ∀ A f s b, r.eval (A := A) f s b = H A f s b) : r = quoteHandler H :=
  (eval_constructors r).symm.trans (law Recipe .pair .seed .body)

abbrev joinCode := binaryCall binarySig 0 declared

def ExactAt (H : Handler) {A : Type} (f : A → A → A) : Prop :=
  ∀ s b, (quoteHandler H).eval f s b = H A f s b

def Graph (x y : Word) (t : BinaryCode) (w : Word) : Prop :=
  binaryValue Word appendWord t x y = w

def Preserves (H : Handler) : Prop :=
  ∀ (x y : Word) (t : BinaryCode) (w : Word) (b : BinaryCode → BinaryCode) (c : Word → Word),
    Graph x y t w → (∀ a v, Graph x y a v → Graph x y (b a) (c v)) →
    Graph x y (H BinaryCode joinCode t b) (H Word appendWord w c)

theorem preserves_of_exact {H : Handler} (hc : ExactAt H joinCode) (hw : ExactAt H appendWord) :
    Preserves H := by
  intro x y t w b c e d
  rw [← hc, ← hw]
  exact Recipe.related (Graph x y) joinCode appendWord (fun h k => congrArg₂ appendWord h k)
    (quoteHandler H) e (fun h => d _ _ h)

def AtEveryEvaluation (h : Handler) : Prop :=
  ∀ (A : Type) (f : A → A → A), ExactAt h f

def Natural (h : Handler) : Prop :=
  ∀ (A B : Type) f g s t b c (k : A → B), k s = t →
    (∀ a, k (b a) = c (k a)) → (∀ x y, k (f x y) = g (k x) (k y)) →
    k (h A f s b) = h B g t c

theorem evaluation_iff (h : Handler) : AtEveryEvaluation h ↔ Natural h :=
  recovery h

theorem characterization (h : Handler) : Natural h ↔
    ∃! r : Recipe, ∀ (A : Type) f s b, r.eval (A := A) f s b = h A f s b := by
  constructor
  · intro law
    exact ⟨quoteHandler h, (evaluation_iff h).mpr law, fun _ hr => determined hr⟩
  · rintro ⟨r, hr, _⟩
    rw [determined hr] at hr
    exact (evaluation_iff h).mp hr

theorem natural_preserves {h : Handler} (law : Natural h) : Preserves h := by
  have ok := (evaluation_iff h).mpr law
  exact preserves_of_exact (ok _ joinCode) (ok _ appendWord)

/-- Test cancellation at the seed and the first result of the body. -/
noncomputable def probeCancel : Handler := by
  classical
  exact fun _ f s b =>
    if f s s = f s (b s) then b s else s

theorem quote_cancel : quoteHandler probeCancel = .seed := by
  unfold quoteHandler probeCancel
  exact ite_eq_right (by intro e; cases e)

open Classical in
theorem exact_of_cancel {A : Type} (f : A → A → A) (e : ∀ x, Function.Injective (f x)) :
    ExactAt probeCancel f := by
  intro s b
  rw [quote_cancel]
  change s = if f s s = f s (b s) then b s else s
  split
  · exact e s ‹_›
  · rfl

theorem exact_both : ExactAt probeCancel joinCode ∧ ExactAt probeCancel appendWord := by
  constructor
  · apply exact_of_cancel
    intro x u v e
    unfold joinCode binaryCall at e
    cases e
    rfl
  · exact exact_of_cancel _ (fun _ _ _ h => List.append_cancel_left h)

theorem not_global : ¬ (∀ (A : Type) (f : A → A → A), ExactAt probeCancel f) := by
  intro h
  have e := h Bool (fun u _ => u) false Bool.not
  rw [quote_cancel] at e
  unfold probeCancel at e
  rw [ite_eq_left rfl] at e
  cases e

open Classical in
noncomputable def parentheses : Handler := fun _ f s b =>
  if b s = s then f (f s s) s else f s (f s s)

theorem compatible : Preserves parentheses := by
  intro x y t w b c e _
  unfold parentheses Graph
  unfold Graph at e
  have join (u v) : binaryValue Word appendWord (joinCode u v) x y =
      appendWord (binaryValue Word appendWord u x y) (binaryValue Word appendWord v x y) := rfl
  split <;> split <;> simp only [join, e] <;> simp [appendWord]

theorem not_code_exact : ¬ ExactAt parentheses joinCode := by
  intro h
  have e := h (firstArg binarySig) id
  have q : quoteHandler parentheses = .pair .seed (.pair .seed .seed) := by
    unfold quoteHandler parentheses
    exact ite_eq_right (by intro e; cases e)
  rw [q] at e
  unfold parentheses at e
  rw [ite_eq_left (show id (firstArg binarySig) = firstArg binarySig from rfl)] at e
  cases e

theorem strictly_weaker : ∃ h, ExactAt h joinCode ∧ ExactAt h appendWord ∧ ¬ Natural h :=
  ⟨probeCancel, exact_both.1, exact_both.2, fun law => not_global ((evaluation_iff _).mpr law)⟩

theorem distinct_code : ∃ h, Preserves h ∧ ¬ ExactAt h joinCode :=
  ⟨parentheses, compatible, not_code_exact⟩

theorem constant_empty_impossible :
    ¬ ∃ c : BinaryCode, ∀ x y, binaryRun Word appendWord singleTail c x y
      (pushTail []) = ([], pushTail []) := by
  rintro ⟨c, h⟩
  exact no_empty_run c [false] [true] (by decide) (by decide) _ _ (h _ _)

example (h : Handler) (law : Natural h) : Preserves h := natural_preserves law

end HandlerBounds
