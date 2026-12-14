import Examples.NativeBitExpansion
import Examples.NativeBitPacket
import Examples.NativeBitSetting

/-! Characterize existence of a sound extension over the fixed old
interpretation. A single section suffices. Supplied choices are preserved. -/
namespace SquareKit.NativeBit.Semantics
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual
open Contextual.Algebra (push)
open DependentPairDeclarations.Projection (N B)

variable (F : Family)

/-- Keep the ambient values, types, membership and interpretation of every old
expression at every assignment. New operations can be arbitrary. -/
structure Extension where
  model : Algebra (Ext source) D
  types : model.IsType = IsType
  membership : model.Has = Has
  agrees : ∀ {V : Type} (ρ : V → D) (e : PExpr V),
    model.eval ρ ((includeOld source).act e) = (prior F).eval ρ e
  sound : ∀ {j}, Proof source j → model.Valid j

def withSections (c : Choices) (h : Sections F c) : Extension F where
  model := expanded F c
  types := rfl
  membership := rfl
  agrees := unchanged F c
  sound := valid F c h (fun _ h => h.elim)

def index (k : Nat) : K → D := push Empty.elim (val (.number k))

variable {F} (E : Extension F)

theorem index_fits (k : Nat) : E.model.Fits (keyCtx source) (index k) := by
  unfold keyCtx index
  apply E.model.extend (fun v => v.elim)
  rw [E.membership, ← include_index, E.agrees]
  rfl

def Extension.chosen (E : Extension F) (b : Bool) (k : Nat) :=
  num (E.model.eval (index k) (leaf recent b))

theorem necessary : Sections F E.chosen := by
  intro b k
  have h := E.sound (Contextual.given (row := row source) (.inr (.choose b))) (index k) (index_fits E k)
  change E.model.Has (E.model.eval (index k) (leaf recent b))
    (E.model.eval (index k) (fiber source recent)) at h
  have eq : fiber source (recent (V := Empty)) =
      (includeOld source).act (B (V := K) (.var (.inl 0))) :=
    (include_fiber (V := K) (.var (.inl 0))).symm
  rw [E.membership, eq, E.agrees, eval_B] at h
  unfold Extension.chosen
  generalize E.model.eval (index k) (leaf recent b) = x at *
  cases x with
  | inl v => exact h.2
  | inr => contradiction

theorem recovers (c : Choices) (s : Sections F c) :
    (withSections F c s).chosen = c := by
  funext b k
  change num ((expanded F c).eval (index k) (leaf recent b)) = _
  rw [eval_leaf]
  rfl

theorem exists_iff : Nonempty (Extension F) ↔ ∃ f : Nat → Nat, ∀ k, F.Accepts k (f k) := by
  constructor
  · rintro ⟨E⟩
    exact ⟨E.chosen false, necessary E false⟩
  · rintro ⟨f, h⟩
    exact ⟨withSections F (fun _ => f) (fun _ => h)⟩

def sparse : Family where
  Accepts k v := v < k
  step m := m + 1
  other := NativeBitSetting.Declarations.sparse.d
  next m := (NativeBitSetting.Declarations.sparse.t m).val
  member m := (NativeBitSetting.Declarations.sparse.t m).isLt

theorem sparse_obstruction : ¬ Nonempty (Extension sparse) := by
  intro h
  obtain ⟨f, hf⟩ := exists_iff.mp h
  exact Nat.not_lt_zero _ (hf 0)

end SquareKit.NativeBit.Semantics
