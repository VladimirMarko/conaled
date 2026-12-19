import SquareKit.Internal.Cubical.SmoothStagedBinding
import SquareKit.Internal.Cubical.SmoothEliminateCode
import SquareKit.Internal.Cubical.SmoothUniformJ

/-! Choose rules for both leaves of Family at the marked type.
The first computation retains the ordinary Flat path. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Marked
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Flat Recenter Decoding
universe u
variable {K : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K} {q : B ⟶ δ (A.obj here)}
    {x : δ K ⟶ A} {m : B ⟶ A} {a : Bool → (δ (A.obj here) ⟶ B)}
    (M : Marked p x q m a) (P : LocalOperations p)
    {f : Flat.space (proj q a) ⟶ paths (Flat.display q) (introEnds q a)}
    {v : VerticalInverse (Flat.source q a) (Flat.target q a) f}
    {c : Extension (Flat.box p) (Flat.source q a)}
    (H : M.WithExchange v c)

abbrev totalBase (c : Extension (Flat.box p) (Flat.source q a)) :=
  c.display ≫ Flat.display p

include M P in
theorem stages :
    Nonempty (Match (Flat.box (proj q a)) (c.unit ≫ totalBase c) × Match c.unit (totalBase c)) := by
  have g := Composition.total_lawful c.filled (Flat.filled P.lawful)
  have k : c.unit ≫ totalBase c = Flat.source q a ≫ delta (p.app here) := by
    erw [totalBase, ← Category.assoc, c.unit_square.w, Category.assoc, Flat.box, Flat.display, leaf_over]
  obtain ⟨_, u⟩ : ∃ S : Composition (c.unit ≫ totalBase c), S.Lawful := by
    rw [k]
    exact ⟨_, Composition.total_lawful (sourceOps M.over (P.pull M.square).lawful).lawful
      (Flat.lawful P.lawful)⟩
  obtain ⟨_, h⟩ : ∃ S : Composition (Flat.box (proj q a) ≫ c.unit ≫ totalBase c), S.Lawful := by
    erw [k, ← Category.assoc]
    erw [source, Flat.box, Flat.display, leaf_over]
    exact M.filled P.lawful
  obtain ⟨I⟩ := SectionSpace.universal (LocalLifting.leaf _) localUniverse h unitOps u
  obtain ⟨O⟩ := SectionSpace.universal (c.lifting (LocalLifting.leaf _)) localUniverse u unitOps g
  exact ⟨⟨I, O⟩⟩

open Diagonal
variable {D : Context.{u+1}} {π : K ⟶ D} {F : Composition (delta π)} (hp : F.Lawful)
include hp in
theorem staged :
    ∃ (I : Match (Flat.box (proj q a)) (c.unit ≫ totalBase c))
      (O : Match c.unit (totalBase c))
      (J : Binding (H.presentation P) π M.diagonal decoderOps.{u}),
      Nonempty (Along M.diagonal (H.presentation P) I O J.before J.familyName) := by
  obtain ⟨⟨I, O⟩⟩ := stages M P (c := c)
  obtain ⟨_, F⟩ := M.filled P.lawful
  exact ⟨I, O, staged_binding localUniverse decoderOps F M.diagonal hp (H.presentation P) I O⟩
end SquareKit.Cubical.SmoothModes.Crisp.Marked
