import SquareKit.Internal.Cubical.SmoothStagedFamily
import SquareKit.Internal.Cubical.SmoothEliminateCode
import SquareKit.Internal.Cubical.SmoothNamedInduction
import SquareKit.Internal.Cubical.SmoothNamedRecovery

/-! Keep the family matches and the decoder from one application of the induced rule. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Named
open CategoryTheory Limits Presheaf
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter Crisp
universe u
variable {K : Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K}
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A} {x : δ (A.obj here) ⟶ B}
    (h : IsPullback m q p (delta (p.app here))) (l : x ≫ m = Flat.eval A)
    {t : C ⟶ δ (B.obj here)} {j : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x t j a)

variable (C₀ : LocalCode P Decoding.decoderOps.{u})

def exchangeAt :=
  Pair.instanceAt (M.square.paste_horiz (h.paste_horiz C₀.square))
    M.over Pair.localRule

variable {T : LocalOperations (Flat.source t a)} (C₁ : LocalCode T Decoding.decoderOps.{u})
variable (N : NamedCode h C₁)

abbrev Trace (H : M.WithExchange (exchangeAt P h M C₀).inverse N.innerCode) :=
  Diagonal.Binding (H.presentation (P.pull h)) (p.app here) M.diagonal Decoding.decoderOps.{u}

include l in
theorem construct :
    ∃ (N : NamedCode h C₁)
      (_ : ByElimination h C₁ N)
      (H : M.WithExchange (exchangeAt P h M C₀).inverse N.innerCode)
      (J : Trace P h M C₀ C₁ N H)
      (I : Match (Flat.box (proj t a)) (N.innerCode.unit ≫ Marked.totalBase N.innerCode))
      (O : Match N.innerCode.unit (Marked.totalBase N.innerCode))
      (_ : Nonempty (Diagonal.Along M.diagonal (H.presentation (P.pull h)) I O J.before J.familyName)),
      let E := AtType.generic M.diagonal J.rule
      Nonempty (Comparison P s h M C₁ N E) := by
  obtain ⟨N, W⟩ := by_elimination P h C₁
  obtain ⟨H⟩ := M.with_exchange (P.pull h) (exchangeAt P h M C₀).inverse N.innerCode
  obtain ⟨I, O, J, b⟩ := M.staged (P.pull h) H (Pair.stagesAt P.lawful).compose_lawful
  refine ⟨N, W, H, J, I, O, b, ?_⟩
  let E := AtType.generic M.diagonal J.rule
  exact comparison P s h l M C₁ N E

def Induces (E : AtType (p.app here) (Marked.projection q t a) M.reflIndex) : Prop :=
    ∃ (H : M.WithExchange (exchangeAt P h M C₀).inverse N.innerCode)
      (J : Trace P h M C₀ C₁ N H)
      (I : Match (Flat.box (proj t a)) (N.innerCode.unit ≫ Marked.totalBase N.innerCode))
      (O : Match N.innerCode.unit (Marked.totalBase N.innerCode)),
      Nonempty (Diagonal.Along M.diagonal (H.presentation (P.pull h)) I O J.before J.familyName) ∧
      E = AtType.generic M.diagonal J.rule

include l in
theorem realize :
    ∃ (N : NamedCode h C₁) (E : AtType (p.app here) (Marked.projection q t a) M.reflIndex),
      ByElimination h C₁ N ∧ Induces P h M C₀ C₁ N E ∧ Nonempty (Comparison P s h M C₁ N E) := by
  obtain ⟨N, W, H, J, I, O, b, D⟩ := construct P s h l M C₀ C₁
  refine ⟨N, AtType.generic M.diagonal J.rule, W, ?_, D⟩
  exact ⟨H, J, I, O, b, rfl⟩
end SquareKit.Cubical.SmoothModes.Crisp.Named
