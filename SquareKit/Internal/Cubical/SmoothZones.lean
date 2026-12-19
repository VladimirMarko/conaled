import SquareKit.Internal.Cubical.SmoothFlat

/-! A map between two-zone contexts is a commuting square. A crisp
declaration depends only on the points. Its extension pulls back the
whole ordinary context and reads the new variable by the counit. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf
universe u
structure Zones where
  points : Context.{u}
  total : Ordinary.{u}
  base : total ⟶ δ points

namespace Zones
variable {Γ Δ Θ : Zones.{u}}

@[ext] structure Change (Δ Γ : Zones.{u}) where
  crisp : Δ.points ⟶ Γ.points
  ordinary : Δ.total ⟶ Γ.total
  over : ordinary ≫ Γ.base = Δ.base ≫ delta crisp

def unit (Γ : Zones.{u}) : Change Γ Γ := ⟨𝟙 _, 𝟙 _, (Category.id_comp _).trans (Category.comp_id _).symm⟩

def Change.thenMap (σ : Change Θ Δ) (τ : Change Δ Γ) : Change Θ Γ :=
  ⟨σ.crisp ≫ τ.crisp, σ.ordinary ≫ τ.ordinary, by
    rw [Category.assoc, τ.over, ← Category.assoc, σ.over, Category.assoc]; rfl⟩

theorem Change.paste {Ξ : Zones.{u}} (r : Change Ξ Θ) (s : Change Θ Δ) (t : Change Δ Γ) :
    (r.thenMap s).thenMap t = r.thenMap (s.thenMap t) := by
  ext1 <;> exact Category.assoc _ _ _

theorem Change.left (s : Change Δ Γ) : (unit Δ).thenMap s = s := by
  ext1 <;> exact Category.id_comp _

theorem Change.right (s : Change Δ Γ) : s.thenMap (unit Γ) = s := by
  ext1 <;> exact Category.comp_id _

variable {E U : Ordinary.{u}} (p : E ⟶ U) (a : δ Γ.points ⟶ U)
abbrev crispBase := pullback.snd (p.app here) (a.app here)
abbrev entry := pullback.fst (p.app here) (a.app here)

def extendC : Zones.{u} where
  points := pullback (p.app here) (a.app here)
  total := pullback Γ.base (delta (crispBase p a))
  base := pullback.snd Γ.base (delta (crispBase p a))

def dropC : Change (extendC p a) Γ :=
  ⟨crispBase p a, pullback.fst _ _, pullback.condition⟩

abbrev headC : δ (extendC p a).points ⟶ E := delta (entry p a) ≫ Flat.eval E

theorem headC_over : headC p a ≫ p = delta (dropC p a).crisp ≫ a := by
  have n := constantMode.adjunction.counit.naturality p
  change Flat.raw.map p ≫ Flat.eval U = Flat.eval E ≫ p at n
  erw [headC, Category.assoc, ← n, ← Category.assoc]
  have w : entry p a ≫ p.app here = crispBase p a ≫ a.app here := pullback.condition
  exact (congrArg (fun k => delta k ≫ Flat.eval U) w).trans
    ((Category.assoc _ _ _).trans (congrArg (delta (crispBase p a) ≫ ·) (Flat.raw_eval a)))

variable (σ : Change Δ Γ) (x : δ Δ.points ⟶ E) (h : x ≫ p = delta σ.crisp ≫ a)
include h in
theorem squareC : x.app here ≫ p.app here = σ.crisp ≫ a.app here := NatTrans.congr_app h here
abbrev pointsC := pullback.lift _ _ (squareC p a σ x h)
def pairC : Change Δ (extendC p a) :=
  ⟨pointsC p a σ x h, pullback.lift σ.ordinary (Δ.base ≫ delta (pointsC p a σ x h)) (by
    rw [σ.over, Category.assoc]
    exact congrArg (fun k => Δ.base ≫ delta k) (pullback.lift_snd _ _ _).symm),
    pullback.lift_snd _ _ _⟩

theorem pairC_drop : (pairC p a σ x h).thenMap (dropC p a) = σ := by
  ext1
  · exact pullback.lift_snd _ _ _
  · exact pullback.lift_fst _ _ _

theorem pairC_head : delta (pairC p a σ x h).crisp ≫ headC p a = x := by
  refine (Category.assoc _ _ _).symm.trans ?_
  have b : pointsC p a σ x h ≫ entry p a = x.app here := pullback.lift_fst _ _ _
  exact (congrArg (fun k => delta k ≫ Flat.eval E) b).trans (Flat.raw_eval x)

theorem extC (τ υ : Change Δ (extendC p a))
    (d : τ.thenMap (dropC p a) = υ.thenMap (dropC p a))
    (e : delta τ.crisp ≫ headC p a = delta υ.crisp ≫ headC p a) : τ = υ := by
  have b : τ.crisp = υ.crisp := by
    apply pullback.hom_ext
    · have o := NatTrans.congr_app e here
      have j : (Flat.eval E).app here = 𝟙 (E.obj here) := by
        have r := constantMode.adjunction.right_triangle_components E
        erw [constant_unit, Category.id_comp] at r
        exact r
      change (τ.crisp ≫ entry p a ≫ (Flat.eval E).app here) =
        υ.crisp ≫ entry p a ≫ (Flat.eval E).app here at o
      erw [j, Category.comp_id] at o
      exact o
    · exact congrArg Change.crisp d
  ext1
  · exact b
  · apply pullback.hom_ext
    · exact congrArg Change.ordinary d
    · exact τ.over.trans ((congrArg (fun k => Δ.base ≫ delta k) b).trans υ.over.symm)

section
variable (b : Γ.total ⟶ U) (v : Δ.total ⟶ E) (e : v ≫ p = σ.ordinary ≫ b)
def extendO : Zones.{u} where
  points := Γ.points
  total := pullback p b
  base := pullback.snd p b ≫ Γ.base

def dropO : Change (extendO p b) Γ :=
  ⟨𝟙 _, pullback.snd _ _, (Category.comp_id _).symm⟩

abbrev headO : (extendO p b).total ⟶ E := pullback.fst p b
theorem headO_over : headO p b ≫ p = (dropO p b).ordinary ≫ b := pullback.condition

def pairO : Change Δ (extendO p b) :=
  ⟨σ.crisp, pullback.lift v σ.ordinary e, by
    change _ ≫ pullback.snd p b ≫ Γ.base = _
    rw [← Category.assoc, pullback.lift_snd, σ.over]
    rfl⟩

theorem pairO_drop : (pairO p σ b v e).thenMap (dropO p b) = σ := by
  ext1
  · exact Category.comp_id _
  · exact pullback.lift_snd _ _ _

theorem pairO_head : (pairO p σ b v e).ordinary ≫ headO p b = v := pullback.lift_fst _ _ _

theorem extO (τ υ : Change Δ (extendO p b))
    (d : τ.thenMap (dropO p b) = υ.thenMap (dropO p b))
    (l : τ.ordinary ≫ headO p b = υ.ordinary ≫ headO p b) : τ = υ := by
  ext1
  · exact (Category.comp_id _).symm.trans ((congrArg Change.crisp d).trans (Category.comp_id _))
  · exact pullback.hom_ext l (congrArg Change.ordinary d)
end

end Zones
end SquareKit.Cubical.SmoothModes.Crisp
