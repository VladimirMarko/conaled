import SquareKit.RecursionLaws
import SquareKit.Iteration

/-! One recursive call in tail position. Primitive classifiers and register
operations are total. One budget unit runs one complete body. -/
namespace PartialLoop
open OmegaCompletePartialOrder SelectedFixedPoint
variable {S T A I R : Type}

/-- The input type changes when a test extracts branch-specific data. -/
inductive Body (S A : Type) : Type → Type 1 where
  | done {X} (out : X → A) : Body S A X
  | jump {X} (next : X → S) : Body S A X
  | branch {X Y Z : Type} (test : X → Y ⊕ Z)
      (left : Body S A Y) (right : Body S A Z) : Body S A X

def denote {I : Type} : Body S A I → I → A ⊕ S
  | .done f, x => .inl (f x)
  | .jump f, x => .inr (f x)
  | .branch t l r, x => Sum.elim (denote l) (denote r) (t x)

/-- Generate function code with separate return and back-edge continuations. -/
def compile {I : Type} : Body S A I → (A → R) → (S → R) → I → R
  | .done f, ret, _ => ret ∘ f
  | .jump f, _, loop => loop ∘ f
  | .branch t l r, ret, loop =>
      Sum.elim (compile l ret loop) (compile r ret loop) ∘ t

theorem compile_correct (b : Body S A I) (ret : A → R) (loop : S → R) (x : I) :
    compile b ret loop x = Sum.elim ret loop (denote b x) := by
  induction b with
  | done | jump => rfl
  | branch t l r hl hr =>
    simp only [compile, Function.comp_apply, denote]
    cases t x
    · apply hl
    · apply hr

noncomputable def operator (p : S → A ⊕ S) : (S → Part A) →𝒄 (S → Part A) :=
  .ofFun (fun k s => Sum.elim Part.some k (p s)) (by
    apply ωScottContinuous.of_apply₂
    intro s
    cases p s with
    | inl a => exact ωScottContinuous.const
    | inr t => exact ωScottContinuous.apply t)

/-- Run a residual or preserve an already delivered answer. -/
def run (b : Body S A S) (n : Nat) : A ⊕ S → A ⊕ S :=
  (Sum.elim Sum.inl (compile b Sum.inl Sum.inr))^[n]

theorem tick (b : Body S A S) (n : Nat) (s : S) :
    run b (n+1) (.inr s) = run b n (denote b s) := by
  rw [run, Function.iterate_succ_apply]
  change run b n (compile b Sum.inl Sum.inr s) = _
  rw [compile_correct]
  cases denote b s <;> rfl

@[simp] theorem delivered (b : Body S A S) (n : Nat) (a : A) :
    run b n (.inl a) = .inl a := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem cuts (b : Body S A S) (ns : List Nat) (z : A ⊕ S) :
    ns.foldl (fun x n => run b n x) z = run b ns.sum z := by
  induction ns generalizing z with
  | nil => rfl
  | cons n ns ih =>
    rw [List.foldl_cons, ih, List.sum_cons, Nat.add_comm, run, run, run,
      Function.iterate_add_apply]

def observe : A ⊕ S → Part A
  | .inl a => Part.some a
  | .inr _ => Part.none

theorem finite (b : Body S A S) (n : Nat) (s : S) :
    approximants (operator (denote b)) n s = observe (run b n (.inr s)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let f := operator (denote b)
    change (f^[n+1] ⊥) s = _
    rw [Function.iterate_succ_apply', tick]
    change Sum.elim Part.some (approximants f n) (denote b s) = _
    cases denote b s with
    | inl a => rw [delivered]; rfl
    | inr t => exact ih t

/-- Both directions concern the same discrete result, including any witnesses. -/
theorem adequate (b : Body S A S) (s : S) (a : A) :
    a ∈ solution (operator (denote b)) s ↔ ∃ n, run b n (.inr s) = .inl a := by
  let c := approximants (operator (denote b))
  change a ∈ ωSup (c.map (Pi.evalOrderHom s)) ↔ _
  rw [Part.mem_ωSup]
  change (∃ n, Part.some a = approximants (operator (denote b)) n s) ↔ _
  apply exists_congr
  intro n
  rw [finite]
  cases run b n (.inr s) <;> simp [observe, eq_comm]

/-- A change of registers must respect one complete decision, including returns. -/
theorem transport (b : Body S A S) (d : Body T A T) (f : S → T)
    (h : ∀ s, denote d (f s) = Sum.map id f (denote b s)) (n : Nat) (s : S) :
    run d n (.inr (f s)) = Sum.map id f (run b n (.inr s)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [tick, tick, h]
    cases denote b s with
    | inl a => simp
    | inr t => exact ih t

/-- Stage a body by first computing a decision, then consulting the table
of answers. The decision table can contain returns even at bottom. -/
noncomputable def fill : (S → Part A) →𝒄 (A ⊕ S → Part A) :=
  .ofFun (fun k d => Sum.elim Part.some k d) (by
    apply ωScottContinuous.of_apply₂
    intro d
    cases d with
    | inl => exact ωScottContinuous.const
    | inr t => exact ωScottContinuous.apply t)

noncomputable def dispatch (p : S → A ⊕ S) :
    (A ⊕ S → Part A) →𝒄 (S → Part A) :=
  .ofFun (fun k s => k (p s)) (ωScottContinuous.of_apply₂ fun s => ωScottContinuous.apply (p s))

theorem staged (b : Body S A S) (s : S) (a : A) :
    a ∈ solution (fill.comp (dispatch (denote b))) (.inr s) ↔
      ∃ n, run b n (.inr s) = .inl a := by
  rw [← slide]
  exact adequate b s a

theorem nonstrict (a : A) :
    (fill (S := S) ⊥) (.inl a) ≠ (⊥ : A ⊕ S → Part A) (.inl a) :=
  Part.some_ne_none _

/-- Partition recursive call sites between two answer tables. -/
noncomputable def splitCalls (p : S → A ⊕ S) (left : S → Bool) :
    (S → Part A) × (S → Part A) →𝒄 (S → Part A) :=
  .ofFun (fun z s => if left s then operator p z.1 s else operator p z.2 s) (by
    apply ωScottContinuous.of_apply₂
    intro s
    split
    · exact ((operator p).ωScottContinuous.comp Prod.ωScottContinuous_fst).apply₂ s
    · exact ((operator p).ωScottContinuous.comp Prod.ωScottContinuous_snd).apply₂ s)

theorem partitioned (b : Body S A S) (left : S → Bool) :
    solution (inner (splitCalls (denote b) left)) = solution (operator (denote b)) := by
  rw [double_dagger]
  congr 1
  ext k s : 2
  change (if left s then operator (denote b) k s else operator (denote b) k s) = _
  split <;> rfl

/-- Provide the first table from a table of decisions before solving for
the remaining calls. Changing that parameter commutes with elimination. -/
theorem change_table (p : S → A ⊕ S) (left : S → Bool) :
    inner (substitute (splitCalls p left) (dispatch p)) =
      (inner (splitCalls p left)).comp (dispatch p) :=
  parameter _ _

/-- Embed the existing first-hit relation without asking for a global rank. -/
def untilBody (stop : S → Bool) (step : S → S) : Body S S S :=
  .branch (fun s => if stop s then .inl s else .inr s) (.done id) (.jump step)

theorem until_mem {stop : S → Bool} {step : S → S} {s t : S}
    (h : Iteration.UntilSpec stop step s t) :
    t ∈ solution (operator (denote (untilBody stop step))) s := by
  rw [adequate]
  induction h with
  | stop e => exact ⟨1,by rw [tick]; simp [untilBody, denote, e, run]⟩
  | step e _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,by rw [tick]; simpa [untilBody, denote, e] using hn⟩

end PartialLoop
