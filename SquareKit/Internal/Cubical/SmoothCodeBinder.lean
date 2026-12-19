import SquareKit.Internal.Cubical.SmoothCrispBinder
import SquareKit.Internal.Cubical.SmoothOpenCode

/-! Keep an ordinary parameter at the dependent Code through crisp
abstraction and application. Recover it on the original branch at boxes. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
open CategoryTheory Limits IndexedTree Points StageFilling Flat.Source
universe u v
variable {α β : Type v} {V W : Names.{v}} {i j : Zone} {a b : Ty α}
    {σ : Sub α β V W} {Γ : Context α V} {Δ : Context β W} {x : Raw α V i}

variable {K : Presheaf.Context.{u}} {X : Ordinary.{u}} (U : FlatCodes.{u}) (ρ : X ⟶ δ K)
    (D : α → (K ⟶ U.codes)) (γ : Env U ρ D Γ) (z : Result U ρ D j b)

open SectionSpace
namespace Binder
variable (b : Ty α)
variable {y : Raw α V .crisp} (u : HasType Γ y b)

variable {l r : Raw α V .ordinary} (m : HasType Γ l a.flat) (n : HasType Γ r a.flat)

theorem endpoint_wk :
    endpoint U _ _ (valuation U ρ D γ b) (m.wk .crisp b) =
      forget U ρ D b ≫ endpoint U ρ D γ m := by
  apply U.square.hom_ext
  · refine (FlatCodes.Value.read_map _).trans ((weaken U ρ D γ b m).trans ?_)
    exact ((Category.assoc (forget U ρ D b) _ U.nextMap).trans
      (congrArg (forget U ρ D b ≫ ·) (FlatCodes.Value.read_map (asFlat U ρ D (m.eval U ρ D γ))))).symm
  · erw [endpoint_over, Category.assoc, endpoint_over]
    exact (base_pre U ρ D _ _ _ (pullback.condition (f := ρ) (g := delta (project U D b))) .ordinary a).symm

theorem pair_wk :
    pair U _ _ (valuation U ρ D γ b) (m.wk .crisp b) (n.wk .crisp b) =
      forget U ρ D b ≫ pair U ρ D γ m n := by
  apply pullback.hom_ext
  · erw [pair, pullback.lift_fst, Category.assoc, pair, pullback.lift_fst]
    exact endpoint_wk U ρ D γ b m
  · erw [pair, pullback.lift_snd, Category.assoc, pair, pullback.lift_snd]
    exact endpoint_wk U ρ D γ b n

variable {F : FlatCodes.{u+1}} (N : PathCode F)
    {X : Ordinary.{u+1}} {K : Presheaf.Context.{u+1}} (ρ : X ⟶ δ K)
    (D : α → (K ⟶ F.codes)) (γ : Env F ρ D Γ)
    (w : X ⟶ N.code.outerCode.space) (hw : w ≫ N.code.outerCode.display = pair F ρ D γ m n)

abbrev target :=
  pair F _ _ (valuation F ρ D γ b) (m.wk .crisp b) (n.wk .crisp b)

def carry : Sections (pullback.snd N.code.outerCode.display (target b m n ρ D γ)) := by
  have o : (forget F ρ D b ≫ w) ≫ N.code.outerCode.display = 𝟙 _ ≫ target b m n ρ D γ := by
    rw [Category.assoc, hw, Category.id_comp, target, pair_wk]
  exact ⟨pullback.lift _ _ o, pullback.lift_snd _ _ _⟩

theorem captured :
    applySection (forget F ρ D b) _
      (currySection _ _ (carry b m n N ρ D γ w hw)) (argument F ρ D b (u.eval F ρ D γ)) ≫
      pullback.fst N.code.outerCode.display (target b m n ρ D γ) = w := by
  have e : (carry b m n N ρ D γ w hw).val ≫ pullback.fst N.code.outerCode.display (target b m n ρ D γ) =
      forget F ρ D b ≫ w := by
    unfold carry
    exact pullback.lift_fst _ _ _
  let g := argument F ρ D b (u.eval F ρ D γ)
  refine (congrArg (· ≫ pullback.fst _ _) (apply_curry _ _ (carry b m n N ρ D γ w hw) g)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) e).trans ?_)
  rw [← Category.assoc, argument_over, Category.id_comp]

end Binder
open Mixed Flat
variable {F : FlatCodes.{u+1}} (N : PathCode F)
    {X : Ordinary.{u+1}} {K : Presheaf.Context.{u+1}} (ρ : X ⟶ δ K)
    (D : α → (K ⟶ F.codes)) (γ : Env F ρ D Γ)
    {l r : Raw α V .crisp} (m : HasType Γ l a) (n : HasType Γ r a)
    (w : X ⟶ N.code.outerCode.space) (hw : w ≫ N.code.outerCode.display = pair F ρ D γ (boxed m) (boxed n))

include hw in
theorem read_leaf :
    ∃ (z : δ K ⟶ N.B) (v : X ⟶ Flat.space (Vertical.proj N.t N.ends)),
      z ≫ N.q = raw.map (m.eval F ρ D γ).val ∧ z ≫ N.l = (n.eval F ρ D γ).val ∧
      v ≫ source N.t N.ends = ρ ≫ raw.map z ∧
      v ≫ N.branch.map = w ≫ N.code.outerCode.front ∧
      v ≫ N.code.innerCode.unit ≫ N.code.outerCode.unit = w := by
  have e : (m.eval F ρ D γ).val ≫ F.family = delta (a.eval F D) := (m.eval F ρ D γ).property
  have u : (n.eval F ρ D γ).val ≫ F.family = delta (a.eval F D) := (n.eval F ρ D γ).property
  obtain ⟨z, b, c, h, k, _⟩ := N.code.at_boxes e u
  have d : w ≫ N.code.outerCode.display = (ρ ≫ raw.map z) ≫ Flat.box N.q ≫ N.code.first := by
    rw [hw]
    apply pullback.hom_ext
    · erw [pair, pullback.lift_fst, endpoint_box, Category.assoc ρ, Category.assoc ρ, h]
    · erw [pair, pullback.lift_snd, endpoint_box, Category.assoc ρ, Category.assoc ρ, k]
  let S := N.code.restrict.square
  refine ⟨z, S.lift w (ρ ≫ raw.map z) d, b, c, S.lift_snd _ _ _, ?_, S.lift_fst _ _ _⟩
  exact (congrArg (S.lift w (ρ ≫ raw.map z) d ≫ ·) N.code.restrict.map.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ N.code.outerCode.front) (S.lift_fst _ _ _)))

end SquareKit.Cubical.SmoothModes.Crisp.Syntax
