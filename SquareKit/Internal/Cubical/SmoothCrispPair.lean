import SquareKit.Internal.Cubical.SmoothFlat

/-! Two endpoints over a common code, both chosen at the smooth point. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Pair
open CategoryTheory Limits IndexedTree Points
universe u
variable {A V : Ordinary.{u}} (p : A ⟶ V)

abbrev context := pullback (p.app here) (p.app here)
abbrev endpoint (j : Bool) : context p ⟶ A.obj here :=
  Bool.rec (pullback.fst _ _) (pullback.snd _ _) j
abbrev index := endpoint p false ≫ p.app here

theorem common (j : Bool) : endpoint p j ≫ p.app here = index p := by
  cases j
  · rfl
  · exact pullback.condition.symm

abbrev atBase := StageFilling.delta (index p) ≫ eval V
abbrev total := pullback p (atBase p)
abbrev display := pullback.snd p (atBase p)
abbrev front := pullback.fst p (atBase p)
abbrev square := IsPullback.of_hasPullback p (atBase p)
abbrev atEndpoint (j : Bool) := StageFilling.delta (endpoint p j) ≫ eval A

theorem end_over (j) : atEndpoint p j ≫ p = 𝟙 _ ≫ atBase p := by
  have l : raw.map p ≫ eval V = eval A ≫ p := constantMode.adjunction.counit.naturality p
  erw [atEndpoint, Category.assoc, ← l, ← Category.assoc, Category.id_comp]
  exact congrArg (fun m => StageFilling.delta m ≫ eval V) (common p j)

abbrev ends (j) := (square p).lift _ _ (end_over p j)
theorem over (j) : ends p j ≫ display p = 𝟙 _ := (square p).lift_snd _ _ _
theorem label (j) : ends p j ≫ front p = atEndpoint p j := (square p).lift_fst _ _ _

variable {B : Ordinary.{u}} {L : Presheaf.Context.{u}} {q : B ⟶ δ L}
    {m : B ⟶ A} {n : δ L ⟶ V} {b : Bool → (δ L ⟶ B)}
    (h : IsPullback m q p n) (hb : ∀ j, b j ≫ q = 𝟙 _)

include h hb in
theorem agreement (j) : (b j ≫ m).app here ≫ p.app here = n.app here :=
  congrArg (fun f => f.app here) (show (b j ≫ m) ≫ p = n by
    rw [Category.assoc, h.w, ← Category.assoc, hb, Category.id_comp])

abbrev classify := pullback.lift _ _ ((agreement p h hb false).trans (agreement p h hb true).symm)

theorem classify_end (j) : classify p h hb ≫ endpoint p j = (b j ≫ m).app here := by
  cases j
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

theorem classify_base : classify p h hb ≫ index p = n.app here := by
  rw [index, ← Category.assoc, classify_end, agreement p h hb]

theorem base : StageFilling.delta (classify p h hb) ≫ atBase p = n := by
  erw [atBase, ← Category.assoc]
  exact (congrArg (fun m => StageFilling.delta m ≫ eval V) (classify_base p h hb)).trans (raw_eval n)

theorem front_over : m ≫ p = (q ≫ StageFilling.delta (classify p h hb)) ≫ atBase p := by
  erw [Category.assoc, base, h.w]

abbrev lift := (square p).lift _ _ (front_over p h hb)

theorem lift_square :
    IsPullback (lift p h hb) q (display p) (StageFilling.delta (classify p h hb)) := by
  have s : IsPullback m q p (StageFilling.delta (classify p h hb) ≫ atBase p) := by
    erw [base]
    exact h
  exact s.of_right' (square p)

theorem lift_end (j) : b j ≫ lift p h hb = StageFilling.delta (classify p h hb) ≫ ends p j := by
  apply (square p).hom_ext
  · erw [Category.assoc, lift, IsPullback.lift_fst, Category.assoc, label, atEndpoint, ← Category.assoc]
    exact ((congrArg (fun m => StageFilling.delta m ≫ eval A) (classify_end p h hb j)).trans
      (raw_eval (b j ≫ m))).symm
  · erw [Category.assoc, (lift_square p h hb).w, ← Category.assoc, hb, Category.id_comp,
      Category.assoc, over, Category.comp_id]
    rfl
end SquareKit.Cubical.SmoothModes.Flat.Pair
