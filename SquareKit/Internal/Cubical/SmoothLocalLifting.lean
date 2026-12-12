import Mathlib.CategoryTheory.LiftingProperties.Basic
import SquareKit.Internal.Cubical.SmoothLocalExtension
import SquareKit.Internal.Cubical.SmoothVerticalAlong
import SquareKit.Internal.Cubical.SmoothReadSquare
import SquareKit.Internal.Cubical.SmoothSectionComposition
import SquareKit.Internal.Cubical.SmoothSectionPatch

/-! Extend branches into local families along two levels of leaves.
The inner extension lives over the actual decoder pullback. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree SectionSpace
universe u
variable {A M W B D P Q : Ordinary.{u}} {i : A ⟶ B} {q : M ⟶ W}

namespace Vertical.Along
variable {b : P ⟶ W} {a : Bool → (P ⟶ M)} (e : Along q b a)
def patch (R : Patching (Projection.ofMap q)) {F : Composition q} (hF : F.Lawful) :
    Patching (Projection.ofMap e.display) :=
  Vertical.patching (R.pull (IsPullback.of_hasPullback q b)) e.section_right
    (Composition.homogeneous_lawful (Composition.pull_lawful hF (IsPullback.of_hasPullback q b)))

end Vertical.Along

def LocalLifting (i : A ⟶ B) : Prop :=
  ∀ {M : Ordinary.{u}} {q : M ⟶ B}, Patching (Projection.ofMap q) →
    ∀ {F : Composition q}, F.Lawful → ∀ a : A ⟶ M, a ≫ q = i →
      ∃ b : B ⟶ M, i ≫ b = a ∧ b ≫ q = 𝟙 B

namespace LocalLifting
theorem leaf (p : A ⟶ W) : LocalLifting (includeLeaf p) :=
  fun R _ hF a h => ⟨extendLocal R hF a h, extendLocal_leaf _ _ _ _, extendLocal_section _ _ _ _⟩

variable (H : LocalLifting i)
include H in
theorem lift (R : Patching (Projection.ofMap q)) {F : Composition q} (hF : F.Lawful)
    (a : A ⟶ M) (b : B ⟶ W) (h : a ≫ q = i ≫ b) :
    ∃ g : B ⟶ M, i ≫ g = a ∧ g ≫ q = b := by
  let e := IsPullback.of_hasPullback q b
  obtain ⟨m, k, l⟩ := H (R.pull e) (Composition.pull_lawful hF e) (e.lift _ _ h) (e.lift_snd _ _ _)
  refine ⟨m ≫ pullback.fst q b, ?_, ?_⟩
  · rw [← Category.assoc, k, e.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, l, Category.id_comp]

include H in
theorem hasLiftingProperty (R : Patching (Projection.ofMap q)) {F : Composition q} (hF : F.Lawful) :
    HasLiftingProperty i q where
  sq_hasLift sq := by
    obtain ⟨g, u, v⟩ := H.lift R hF _ _ sq.w
    exact CommSq.HasLift.mk' ⟨g, u, v⟩

include H in
theorem line (R : Patching (Projection.ofMap q)) {F : Composition q} (hF : F.Lawful)
    {b : B ⟶ W} {f g : B ⟶ M} (hf : f ≫ q = b) (hg : g ≫ q = b)
    (L : Line A M) (hL : L.Above q (Line.const (i ≫ b)))
    (s : L.atEnd false = i ≫ f) (t : L.atEnd true = i ≫ g) :
    ∃ K : Line B M, K.Above q (Line.const b) ∧ K.atEnd false = f ∧
      K.atEnd true = g ∧ K.reindex i = L := by
  let a : Bool → (B ⟶ M) := Bool.rec f g
  have e : Vertical.Along q b a := ⟨by intro j; cases j; exact hf; exact hg⟩
  let S := e.patch R hF
  obtain ⟨z, hz, w⟩ := e.line_exists i L hL (by intro j; cases j; exact s; exact t)
  obtain ⟨m, v, l⟩ := H S (e.lawful hF) z hz
  have j (c) : (e.line m).atEnd c = a c := by rw [e.line_end, l, Category.id_comp]
  refine ⟨e.line m, ?_, j false, j true, ?_⟩
  · have r : (e.line m).Above q (Line.const (m ≫ e.display ≫ b)) := e.line_above m
    rw [← Category.assoc, l, Category.id_comp] at r
    exact @r
  · rw [← e.line_pre, v]
    exact w

include H in
theorem base_change {p : P ⟶ A} {j : P ⟶ Q} {r : Q ⟶ B} (e : IsPullback j p r i)
    {G : Composition r} (hG : G.Lawful) : LocalLifting j := by
  intro N π R F hF a h
  obtain ⟨m, hm, u⟩ := atSquare_exists (i := 𝟙 Q) (q := π) e.flip a (h.trans (Category.comp_id _).symm)
  obtain ⟨n, v, w⟩ := H (patching R r (𝟙 Q)) (compose_lawful (𝟙 Q) hG hF) m hm
  have k : IsPullback r (𝟙 Q) (𝟙 B) r := IsPullback.of_vert_isIso ⟨by simp⟩
  refine ⟨atSquare k n w, ?_, (atSquare_over k _ _).trans (Category.id_comp _)⟩
  have l := atSquare_pre (i := 𝟙 Q) (q := π) k e.flip i j (Category.comp_id _) e.w (Category.comp_id _) n w
  exact l.symm.trans ((atSquare_congr _ _ _ _ rfl v).trans u)

include H in
theorem comp {j : B ⟶ D} (K : LocalLifting j) : LocalLifting (i ≫ j) := by
  intro N π R F hF a h
  have := H.hasLiftingProperty R hF
  have := K.hasLiftingProperty R hF
  have s : CommSq a (i ≫ j) π (𝟙 D) := ⟨h.trans (Category.comp_id _).symm⟩
  exact ⟨s.lift, s.fac_left, s.fac_right⟩

end LocalLifting
end SquareKit.Cubical.SmoothModes
