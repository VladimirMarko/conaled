import Examples.SmoothIndexedTree
import SquareKit.Internal.Cubical.SmoothRelativeClassification

/-! The specified automorphism on a two-element fiber matters. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section

namespace Examples.SmoothRealign
open CategoryTheory Limits Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open Mixed Decoding IndexedTree SmoothIndexedTree SmoothPresentationSite
open Presheaf (dropOpp specializeOpp)

abbrev unitBase : Ordinary.{0} := (Functor.const Siteᵒᵖ).obj ((Functor.const Cubeᵒᵖ).obj Unit)
def forget : flags ⟶ unitBase :=
  transformation (P := flags) (W := unitBase) (fun _ => ()) (by intros; rfl)
def toggle : flags ⟶ flags :=
  transformation (P := flags) (W := flags) (fun x => !x) (by intros; rfl)

def opFlags : Composition forget where
  comp _ _ b := b.cap

theorem opFlags_lawful : opFlags.Lawful where
  over _ _ _ := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact Subsingleton.elim (α := Unit) _ _
  full {P} L φ b {X I} x h := by
    let y := move x (𝟙 X) (dropOpp I)
    have hy : Face.Full (φ.val y) := by
      unfold y
      rw [← φ.natural]
      exact Face.full_substitute _ _ h
    have e (r : Chain.Weight I) : b.tube y hy (Cube.fresh I.unop) = b.tube x h r := by
      have k : move y (𝟙 X) (specializeOpp I r) = x := by
        unfold y
        rw [move_move, Category.id_comp, show dropOpp I ≫ specializeOpp I r = 𝟙 I from
          Quiver.Hom.unop_inj (Cube.pair_drop (Cube.identity I.unop) r), move_id]
      have p := b.natural y hy (Cube.fresh I.unop) (𝟙 X) (specializeOpp I r) (by rw [k]; exact h)
      generalize_proofs at p
      rw [show Cube.comp (specializeOpp I r).unop (Cube.fresh I.unop) = r from
        Cube.pair_fresh (Cube.identity I.unop) r] at p
      revert p
      generalize move y (𝟙 X) (specializeOpp I r) = z at *
      subst z
      exact fun p => p
    exact (b.bottom x h).symm.trans ((e _).symm.trans (e _))
  uniform _ _ _ _ := rfl

theorem twice : toggle ≫ toggle = 𝟙 flags := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact Bool.not_not x

theorem toggle_square : IsPullback toggle forget forget (𝟙 unitBase) := by
  have : IsIso toggle := ⟨toggle, twice, twice⟩
  exact IsPullback.of_horiz_isIso ⟨rfl⟩

abbrev π := raise.{0, 1}.map forget
abbrev swap := raise.{0, 1}.map toggle

theorem square : IsPullback swap π π (𝟙 _) := by
  have h := raise_square.{0, 1} toggle_square
  rw [CategoryTheory.Functor.map_id] at h
  exact h

abbrev F := Composition.pull (Composition.up_lawful opFlags_lawful) square

theorem swap_boundary {c : raise.{0, 1}.obj unitBase ⟶ baseCodes}
    {β : raise.{0, 1}.obj flags ⟶ Realign.codeSpace} (b : IsPullback β π decoderMap c)
    (hb : Composition.pull composition_lawful b = Composition.up opFlags_lawful) :
    ∃ (n : raise.{0, 1}.obj flags ⟶ Realign.codeSpace) (g : IsPullback n π decoderMap c),
      swap ≫ n = β ∧ n ≠ β ∧ Composition.pull composition_lawful g = F := by
  have hf : F.Lawful := Composition.pull_lawful _ _
  have h : Composition.pull hf square = Composition.pull composition_lawful b := by
    rw [hb]
    refine (Composition.pull_paste (Composition.up_lawful opFlags_lawful) square square).trans ?_
    have i : IsPullback (𝟙 _) π π (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
    refine (comp_pull_eq _ i (Composition.up_lawful opFlags_lawful) ?_ (Category.id_comp _)).trans
      (Composition.pull_id _ _)
    unfold swap
    rw [← CategoryTheory.Functor.map_comp, twice, CategoryTheory.Functor.map_id]
  have small : SmallFibers.{1, 0} π := by
    intro X I w
    exact small_of_injective (f := fun x => (x.val : ULift.{1} Bool).down)
      (fun x y k => Subtype.ext (ULift.ext k))
  obtain ⟨d, n, g, hd, hn, hg⟩ := Realign.classify small hf square b h
  rw [Category.id_comp] at hd
  subst d
  refine ⟨n, g, hn, ?_, hg⟩
  intro e
  subst n
  have k := NatTrans.congr_app (NatTrans.congr_app hn zero) one
  have p := Types.ext_of_isPullback ((b.app zero).app one)
    (x₁ := ULift.up true) (y₁ := ULift.up false)
    (congrArg (fun f => f (ULift.up false : ULift.{1} Bool)) k) rfl
  cases p

example :
    let D := ofComposition forget opFlags_lawful
    let β := raise.{0, 1}.map (totalIso forget).inv ≫ presentation.functor.map
      (Mixed.classify underlying D)
    let c := raise.{0, 1}.map (presentation.counitIso.app unitBase).inv ≫
      presentation.functor.map (filledSystem.code D)
    ∃ (n : raise.{0, 1}.obj flags ⟶ Realign.codeSpace) (g : IsPullback n π decoderMap c),
      swap ≫ n = β ∧ n ≠ β ∧ Composition.pull composition_lawful g = F :=
  swap_boundary (filled_pullback forget opFlags_lawful) (recover_small forget opFlags_lawful)

end Examples.SmoothRealign
