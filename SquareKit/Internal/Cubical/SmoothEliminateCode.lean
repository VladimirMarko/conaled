import SquareKit.Internal.Cubical.SmoothFlatElimination
import SquareKit.Internal.Cubical.SmoothReflectProducts

/-! For a match into the local universe use the terminal motive.
Keep the rule application that gives each of the two Code matches. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Extension
open CategoryTheory Limits IndexedTree Decoding PatchCode SectionSpace
universe u
variable {A B W T X Y D : Ordinary.{u+1}} {i : A ⟶ B} {p : B ⟶ W} {q : T ⟶ D}
    {a : D ⟶ X} {b : Y ⟶ X} {c : D ⟶ A} {d : Y ⟶ B} {r : X ⟶ W}
    (e : IsPullback a c r (i ≫ p)) (k : IsPullback b d r p)
    {j : D ⟶ Y} (l : j ≫ b = a) (w : j ≫ d = c ≫ i)
    (V : Universal i p (toUnit PatchCode.V.{u}))
    {Q : LocalOperations q} (C : LocalCode Q decoderOps.{u})

def FromRule (D : Extension j q) : Prop :=
  ∃ J : Run e k V (toUnit Y) C.code, D.code = J.result.value ∧ D.Returns C

include l w in
theorem from_rule : ∃ D : Extension j q, FromRule e k V C D := by
  obtain ⟨J⟩ := run e k l w V (z := C.code) (θ := toUnit Y) (by
    apply NatTrans.ext; funext; exact (Presheaf.terminal_unique _).trans (Presheaf.terminal_unique _).symm)
  have v := Run.compute e k l w V J
  have t : IsPullback C.map q localMap (j ≫ J.result.value) := v.symm ▸ C.square
  let D : Extension j q := ⟨J.result.value, C.map, t⟩
  exact ⟨D, J, rfl, D.unit_square, v, D.decoded.lift_fst _ _ _⟩
end SquareKit.Cubical.SmoothModes.Mixed.Extension

namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Decoding
universe u
def unitOps : LocalOperations (toUnit unitContext.{u}) := by
  have w : toUnit unitContext.{u} = 𝟙 _ := by
    apply NatTrans.ext; funext; exact (Presheaf.terminal_unique _).trans (Presheaf.terminal_unique _).symm
  rw [w]
  exact LocalOperations.identity _

abbrev Match {A B W : Ordinary.{u+1}} (i : A ⟶ B) (p : B ⟶ W) :=
  SectionSpace.Universal i p (toUnit PatchCode.V.{u})

variable {K : Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K}
    (P : LocalOperations p) {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (h : IsPullback m q p (delta (p.app here)))
    {t : C ⟶ δ (B.obj here)} {a : Bool → (δ (B.obj here) ⟶ C)}
    {T : LocalOperations (source t a)}
    (N : LocalCode T decoderOps.{u})

include h in
theorem first_branch :
    IsPullback (change h) (display q) (display p) (box p ≫ display p) := by
  erw [show box p ≫ display p = raw.map p from leaf_over _]
  exact square h

abbrev pairSquare (p : A ⟶ δ K) :=
  (IsPullback.of_hasPullback (display p) (display p)).flip

def ByElimination (D : NamedCode h N) : Prop :=
  ∃ R : Match (box p) (display p),
    Extension.FromRule (leaf_square h) (square h).flip R N D.innerCode ∧
    Extension.FromRule (first_branch h) (pairSquare p) R D.innerCode.name D.outerCode

theorem by_rule (R : Match (box p) (display p)) :
    ∃ D : NamedCode h N,
      Extension.FromRule (leaf_square h) (square h).flip R N D.innerCode ∧
      Extension.FromRule (first_branch h) (pairSquare p) R D.innerCode.name D.outerCode := by
  obtain ⟨c, J, s, r⟩ := Extension.from_rule (leaf_square h) (square h).flip
    (leaf_over _) (onMap_box h.w) R N
  obtain ⟨i, e, w⟩ := first_square h
  obtain ⟨b, L, t, u⟩ := Extension.from_rule (first_branch h) (pairSquare p) w e.w R c.name
  exact ⟨⟨c, r, i, e, w, b, u⟩, ⟨J, s, r⟩, ⟨L, t, u⟩⟩

include P in
theorem by_elimination :
    ∃ D : NamedCode h N, ByElimination h N D := by
  obtain ⟨I⟩ := elimination P unitOps localUniverse
  obtain ⟨D, W⟩ := by_rule h N I
  exact ⟨D, I, W⟩
end SquareKit.Cubical.SmoothModes.Flat
