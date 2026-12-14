import Windows

/-! Closed monitor principles, the computable obstruction and the remaining proof obligation. -/
namespace ReverseMath.Monitor.Sentences
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
variable {m n : ℕ} {𝔐 : Model} [RCA₀ 𝔐]

attribute [local simp] all ex conj disj imp equiv not sets some_set functions
  holds_less holds_mem holds_seq holds_same holds_call Arg.val Binary.run
  var zero one pairOf nth

def compact : Form 0 0 :=
  tables (allFun (windows 🡒 (∃² common)))

def fixed : Form 0 0 :=
  tables (allFun (∀¹ (bound 🡒 windows 🡒 (∃² common))))

theorem compact_iff (𝔐 : Model) [RCA₀ 𝔐] :
    𝔐.Models compact ↔ ∀ (H : Horizon 𝔐) (E : Evaluation 𝔐), SimpleCompact H E := by
  simp only [closed, compact, tables_iff, functions, imp, windows_iff, some_set, common_iff, SimpleCompact]

theorem fixed_iff (𝔐 : Model) [RCA₀ 𝔐] :
    𝔐.Models fixed ↔ ∀ (H : Horizon 𝔐) (E : Evaluation 𝔐), ∀ F ∈ 𝔐.funs,
      ∀ b, (∀ i, H.h (F i) < b) → Windows H E F → ∃ X ∈ 𝔐.sets, Common H E F X := by
  simp only [closed, fixed, tables_iff, functions, all, imp, bound_iff, windows_iff, some_set, common_iff]

theorem fixed_valid (𝔐 : Model) [RCA₀ 𝔐] : 𝔐.Models fixed :=
  (fixed_iff 𝔐).mpr fun H E _ hf b => uniform H E hf b

theorem comparison (𝔐 : Model) [RCA₀ 𝔐] : 𝔐.Models compact ↔ WKL 𝔐 := by
  rw [compact_iff]
  obtain ⟨H⟩ := horizon_exists 𝔐
  obtain ⟨E⟩ := evaluation_exists 𝔐
  exact ⟨fun h => (reversal H E).mp (h H E), fun h J G => (reversal J G).mpr h⟩

theorem reversal_valid (𝔐 : Model) [RCA₀ 𝔐] : 𝔐.Models (compact 🡘 weak) := by
  rw [closed, equiv, ← closed, ← closed, comparison, weak_iff]

theorem function_valid (𝔐 : Model) [RCA₀ 𝔐] : 𝔐.Models (compact 🡘 weakFun) := by
  rw [closed, equiv, ← closed, ← closed, comparison, weakFun_iff]
  exact RCA₀.wkl_iff_wklFun

theorem unprovable : ¬(Deduction.rca₀Calculus ⊢ compact) :=
  obstruction (compact_iff Model.REC).mp

end ReverseMath.Monitor.Sentences

namespace ReverseMath.Monitor.Sentences
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

abbrev Raw := SecondOrder.Tarski.Struc.{0, 0} ℒₒᵣ

/-- Only equality must be actual identity. The numbers may be nonstandard. -/
def Normal (s : Raw) := FirstOrder.Tarski.Structure.Eq ℒₒᵣ s.Dom

theorem represent (s : Raw) (hs : Normal s) : ∃ 𝔐 : Model.{0}, 𝔐.toStruc = s := by
  rcases s with ⟨⟨D, hn, t⟩, S⟩
  let : Zero D := ⟨Semiterm.Operator.val (L := ℒₒᵣ) ![] op(0)⟩
  let : One D := ⟨Semiterm.Operator.val (L := ℒₒᵣ) ![] op(1)⟩
  let : Add D := ⟨fun x y => t.func Language.ORing.Func.add ![x, y]⟩
  let : Mul D := ⟨fun x y => t.func Language.ORing.Func.mul ![x, y]⟩
  let : LT D := ⟨fun x y => t.rel Language.ORing.Rel.lt ![x, y]⟩
  have e := standardModel_unique' D t ⟨rfl⟩ ⟨rfl⟩ ⟨fun _ _ => rfl⟩ ⟨fun _ _ => rfl⟩
    hs ⟨fun _ _ => Iff.rfl⟩
  exact ⟨⟨D, S⟩, congrArg (fun u => SecondOrder.Tarski.Struc.mk ⟨D, hn, u⟩ S) e.symm⟩

def Counter (σ : Form 0 0) :=
  ∃ s : Raw, Normal s ∧ s.sets.Nonempty ∧
    HenkinComprehension s Deduction.rca₀Calculus.comprehension ∧
    s ⊧* Deduction.rca₀ ∧ ¬(s ⊧ σ)

theorem counter_iff (σ : Form 0 0) :
    Counter σ ↔ ∃ 𝔐 : Model.{0}, RCA₀ 𝔐 ∧ ¬𝔐.Models σ := by
  constructor
  · rintro ⟨s, hs, _, _, ht, h⟩
    obtain ⟨𝔐, rfl⟩ := represent s hs
    exact ⟨𝔐, RCA₀.of_models_rca₀ 𝔐 ht, h⟩
  · rintro ⟨𝔐, h, e⟩
    exact ⟨𝔐.toStruc, by change FirstOrder.Tarski.Structure.Eq ℒₒᵣ 𝔐.N; infer_instance,
      ⟨∅, RCA₀.empty_mem⟩,
      RCA₀.henkinComprehension_bounded 𝔐, RCA₀.models_rca₀ 𝔐, e⟩

/-- Missing implication for each positive target. No completeness assumption
is used by the interpretation theorems or the nonderivability result. -/
def CountermodelProperty (σ : Form 0 0) := ¬(Deduction.rca₀Calculus ⊢ σ) → Counter σ

theorem transfer {σ : Form 0 0} (h : CountermodelProperty σ)
    (v : ∀ (𝔐 : Model.{0}) [RCA₀ 𝔐], 𝔐.Models σ) :
    Nonempty (TheoryRestrictedComprehension.Proof Deduction.rca₀Calculus σ) := by
  by_contra hn
  obtain ⟨𝔐, hm, hf⟩ := (counter_iff σ).mp (h hn)
  exact hf (v 𝔐)

theorem conditional_targets (hr : CountermodelProperty (compact 🡘 weak)) (hf : CountermodelProperty fixed) :
    (Deduction.rca₀Calculus ⊢ (compact 🡘 weak)) ∧ (Deduction.rca₀Calculus ⊢ fixed) :=
  ⟨transfer hr reversal_valid, transfer hf fixed_valid⟩

theorem counter_compact : Counter compact := by
  apply (counter_iff _).mpr
  refine ⟨Model.REC, inferInstance, ?_⟩
  intro h
  exact Model.not_wkl₀_rec ((wkl₀_iff_of_rca₀ _).mpr ((comparison _).mp h))

end ReverseMath.Monitor.Sentences
