import SquareKit.Internal.Cubical.SmoothNamedCode
import SquareKit.Internal.Cubical.SmoothFamilyChange
import SquareKit.Internal.Cubical.SmoothUniformJ

/-! Recenter the supplied exchange on the inner Code of the two matches. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Identity
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter Crisp Mixed.Decoding
universe u
theorem at_names {K : Context.{u+1}} {A : Ordinary.{u+1}} {p : A ⟶ δ K}
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {B C : Ordinary.{u+1}} {q : B ⟶ δ (A.obj here)} {m : B ⟶ A} {x : δ (A.obj here) ⟶ B}
    (h : IsPullback m q p (delta (p.app here)))
    {r : C ⟶ δ (B.obj here)} {n : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x r n a)
    (D : NamedCode h (codeBranch P s h M))
    {f : Flat.space (proj r a) ⟶ paths (Flat.display r) (introEnds r a)}
    (v : VerticalInverse (source r a) (Flat.target r a) f) :
    ∃ H : M.WithExchange v D.innerCode,
      Nonempty (Diagonal.Binding (H.presentation (P.pull h)) (p.app here) M.diagonal decoderOps.{u}) := by
  obtain ⟨H⟩ := M.with_exchange (P.pull h) v D.innerCode
  obtain ⟨_, F⟩ := M.filled (P.pull h).lawful
  exact ⟨H, Diagonal.binding (H.presentation (P.pull h)) localUniverse decoderOps F M.diagonal
    (Pair.stagesAt P.lawful).compose_lawful⟩

end SquareKit.Cubical.SmoothModes.Crisp.Identity

namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Binding
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf SectionSpace Recenter Mixed Decoding
universe u
variable {A X K : Context.{u+1}} {r : X ⟶ A} {x : A ⟶ X}
    {T : Ordinary.{u+1}} {i : δ X ⟶ T} {p : T ⟶ δ A}
    {R : Presentation (delta r) (delta x) i p}
    {π : A ⟶ K} {hx : x ≫ r = 𝟙 _}
    (J : Binding R π hx decoderOps.{u})

theorem datum_change :
    FamilyChange J.computes J.afterDatum.square (J.afterDatum.family_leaf J.computes) :=
  family_change J.computes J.afterDatum.square (J.afterDatum.family_leaf J.computes)

end SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Binding
