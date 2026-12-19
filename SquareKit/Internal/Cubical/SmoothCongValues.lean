import SquareKit.Internal.Cubical.SmoothCongSyntax
import SquareKit.Internal.Cubical.SmoothCongAction
import SquareKit.Internal.Cubical.SmoothMapTerm

/-! A diagram of classified types with one fixed decoder. Interpret the
two declared endpoints in the crisp context before ordinary weakening. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Crisp.Syntax.PathCode
universe u v w l
variable {C D : Type v} [Category.{w} C] [Category.{w} D]
    {Γ : C → Variables.{u}} {Δ : D → Variables.{u}} {I : Slots.{u} C} {J : Slots.{u} D}
    {A B : C} {i : Zone} {F : C ⥤ D}
    {K L : Presheaf.Context.{l+1}} {X : Ordinary.{l+1}} {σ : L ⟶ K} {ρ : X ⟶ δ L}
    {T : Crisp.FlatCodes.{l+1}} {N : Crisp.Syntax.PathCode T}
    {E : N.InductionAt} {H : N.Decoder E} {Z : Leaf H}
    {M : C ⥤ Over (δ K)}

structure Diagram (Z : Leaf H) (M : C ⥤ Over (δ K)) where
  name : C → (K ⟶ T.codes)
  label : ∀ A, (M.obj A).left ⟶ T.total
  square : ∀ A, IsPullback (label A) (M.obj A).hom T.family (delta (name A))
  fiber : ∀ A, Fiber Z (square A)

namespace Diagram

def ofNames (Z : Leaf H) (M : C ⥤ Over (δ K)) (s : C → (K ⟶ T.codes))
    (f : ∀ A, (M.obj A).left ⟶ T.total)
    (h : ∀ A, IsPullback (f A) (M.obj A).hom T.family (delta (s A))) : Diagram Z M :=
  ⟨s, f, h, fun A => Classical.choice (Crisp.Syntax.PathCode.fiber Z (h A))⟩

variable (G : Diagram Z M)

abbrev ops (A : C) := T.operations.pull (G.square A)
abbrev action (f : A ⟶ B) := (G.fiber A).map (G.fiber B) (Over.w (M.map f))

def pre (F : D ⥤ C) : Diagram Z (F ⋙ M) :=
  ⟨fun A => G.name (F.obj A), fun A => G.label (F.obj A), fun A => G.square (F.obj A),
    fun A => G.fiber (F.obj A)⟩

variable (γ : Valuation Γ M σ ρ)

abbrev point (x : Term Γ A .crisp .atom) : L ⟶ (M.obj A).left.obj here :=
  (x.eval M G.ops γ).val.app here

theorem point_over (x : Term Γ A .crisp .atom) :
    G.point γ x ≫ (M.obj A).hom.app here = σ :=
  NatTrans.congr_app (x.eval M G.ops γ).property here

variable (b : Bool → Term Γ A .crisp .atom)

def pair : L ⟶ (G.fiber A).B.obj here :=
  ((G.fiber A).first.app here).lift (G.point γ (b true)) (G.point γ (b false))
    ((G.point_over γ (b true)).trans (G.point_over γ (b false)).symm)

theorem pair_first : G.pair γ b ≫ (G.fiber A).q.app here = G.point γ (b false) :=
  ((G.fiber A).first.app here).lift_snd _ _ _

theorem pair_second : G.pair γ b ≫ (G.fiber A).l.app here = G.point γ (b true) :=
  ((G.fiber A).first.app here).lift_fst _ _ _

theorem pair_unique {t : L ⟶ (G.fiber A).B.obj here}
    (x : t ≫ (G.fiber A).q.app here = G.point γ (b false))
    (y : t ≫ (G.fiber A).l.app here = G.point γ (b true)) : t = G.pair γ b :=
  ((G.fiber A).first.app here).hom_ext (y.trans (G.pair_second γ b).symm)
    (x.trans (G.pair_first γ b).symm)

theorem pair_map (f : A ⟶ B) :
    G.pair γ b ≫ (G.action f).pair.app here = G.pair γ (fun j => (b j).apply f) := by
  apply ((G.fiber B).first.app here).hom_ext
  · rw [pair_second]
    exact (Category.assoc _ _ _).trans ((congrArg (G.pair γ b ≫ ·)
      (NatTrans.congr_app (G.action f).second here)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (M.map f).left.app here) (G.pair_second γ b))))
  · rw [pair_first]
    exact (Category.assoc _ _ _).trans ((congrArg (G.pair γ b ≫ ·)
      (NatTrans.congr_app (G.action f).first here)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (M.map f).left.app here) (G.pair_first γ b))))

theorem pair_refl (x : Term Γ A .crisp .atom) :
    G.point γ x ≫ (G.fiber A).x.app here = G.pair γ (fun _ => x) := by
  apply ((G.fiber A).first.app here).hom_ext
  · rw [pair_second]
    have h : (G.fiber A).x.app here ≫ (G.fiber A).l.app here = 𝟙 _ :=
      (NatTrans.congr_app (G.fiber A).center here).trans (NatTrans.congr_app (raw_eval_id _) here)
    exact (Category.assoc _ _ _).trans ((congrArg (G.point γ x ≫ ·) h).trans (Category.comp_id _))
  · rw [pair_first]
    have h : (G.fiber A).x.app here ≫ (G.fiber A).q.app here = 𝟙 _ :=
      NatTrans.congr_app (G.fiber A).M.point here
    exact (Category.assoc _ _ _).trans ((congrArg (G.point γ x ≫ ·) h).trans (Category.comp_id _))

def carrier (A : C) : Zone → Ordinary.{l+1}
  | .crisp => paths (G.fiber A).t (G.fiber A).ends
  | .ordinary => space (proj (G.fiber A).t (G.fiber A).ends)

def base (A : C) : (i : Zone) → G.carrier A i ⟶ δ ((G.fiber A).B.obj here)
  | .crisp => proj _ _
  | .ordinary => Flat.source _ _

def move (f : A ⟶ B) : (i : Zone) → G.carrier A i ⟶ G.carrier B i
  | .crisp => (G.action f).path
  | .ordinary => (G.action f).boxed

theorem move_over (f : A ⟶ B) (i : Zone) :
    G.move f i ≫ G.base B i = G.base A i ≫ delta ((G.action f).pair.app here) := by
  cases i
  · exact pathMap_over (G.action f).base (G.action f).ends
  · exact onMap_over (pathMap_over (G.action f).base (G.action f).ends)

end Diagram
end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong
