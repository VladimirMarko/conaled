import RichTables

/-! Use the original finite and infinite queries with the two new graphs. -/
namespace ReverseMath.Monitor.Rich.Logic
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
open Sentences Restricted
variable {m n : ℕ} {𝔐 : Model} [RCA₀ 𝔐]

variable {H : Horizon 𝔐} {E : Evaluation 𝔐} (W : Width H) (D : Direct E)
  (F : 𝔐.N → 𝔐.N) (v : Fin n → 𝔐.N)

attribute [local simp] all ex conj imp equiv holds_less holds_mem holds_same holds_call
  Arg.val Binary.run var zero one pairOf binary_iff reads atCell Reads addr

theorem finite_iff :
    Holds ![Model.graph F, Model.graph D.r, Model.graph W.h] v Sentences.windows ↔ Finite W D F := by
  simp [Sentences.windows, passes, Finite, eq_comm]

theorem shared_iff (X : Set 𝔐.N) :
    Holds ![X, Model.graph F, Model.graph D.r, Model.graph W.h] v Sentences.common ↔ Shared W D F X := by
  simp [Sentences.common, agrees, Sentences.nth, passes, Shared, AgreesWith, eq_comm]

theorem bounded_iff (b : 𝔐.N) :
    Holds ![Model.graph F, Model.graph D.r, Model.graph W.h] (b :> v) Sentences.bound ↔
      ∀ i, W.h (F i) < b := by
  simp [Sentences.bound]

variable {U : Expansion.Unroll 𝔐} (C : Compiler U)

/-- Compare on the same row sequence before quantifying the path. -/
theorem expanded_finite :
    Holds ![Model.graph F, Model.graph D.r, Model.graph W.h] v Sentences.windows ↔
      Holds ![Model.graph (C.f ∘ F), Model.graph E.r, Model.graph H.h] v Sentences.windows :=
  (finite_iff W D F v).trans ((finite W D C F).trans (windows_iff H E _ v).symm)

theorem expanded_shared (X : Set 𝔐.N) :
    Holds ![X, Model.graph F, Model.graph D.r, Model.graph W.h] v Sentences.common ↔
      Holds ![X, Model.graph (C.f ∘ F), Model.graph E.r, Model.graph H.h] v Sentences.common :=
  (shared_iff W D F v X).trans ((shared W D C F X).trans (common_iff H E _ v X).symm)

theorem expanded_bound (b : 𝔐.N) :
    Holds ![Model.graph F, Model.graph D.r, Model.graph W.h] (b :> v) Sentences.bound ↔
      Holds ![Model.graph (C.f ∘ F), Model.graph E.r, Model.graph H.h] (b :> v) Sentences.bound := by
  rw [bounded_iff, bound_iff]
  simp only [width C W, Function.comp_apply]

end ReverseMath.Monitor.Rich.Logic
