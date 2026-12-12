import SquareKit.Internal.Cubical.SmoothMappingBranch

/-! Parameter naturality for both mapping objects. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mapping
open CategoryTheory Limits IndexedTree Points Presheaf StageFilling SectionSpace
universe u
variable {K B : Context.{u}} {S T : Over K} (g : T ⟶ S)
    {A D C M : Ordinary.{u}} {f : A ⟶ δ K} {b : D ⟶ δ K}
    {q : C ⟶ δ K} {r : M ⟶ D} {c : M ⟶ C}

def crispMap : crisp T ⟶ crisp S :=
  Over.homMk (delta g.left) (congrArg delta (Over.w g))

theorem transpose_pre {Y : Over (δ K)} (x : S ⟶ points Y) :
    transpose T Y (g ≫ x) = crispMap g ≫ transpose S Y x := by
  apply (transpose _ _).symm.injective
  rw [Equiv.symm_apply_apply]
  exact (congrArg (g ≫ ·) ((transpose _ _).symm_apply_apply x)).symm

abbrev change (f : A ⟶ δ K) := ((Over.pullback f).map (crispMap g)).left

theorem read_pre_map (i : A ⟶ D) (l : i ≫ b = f) (h : IsPullback c r q b)
    (x : S ⟶ points (space f i r)) :
    (readMap T i l h (g ≫ x)).val = change g f ≫ (readMap S i l h x).val := by
  change (read _ _ _ _ (transpose _ _ (g ≫ x))).val ≫ c =
    change g f ≫ (read _ _ _ _ (transpose _ _ x)).val ≫ c
  rw [transpose_pre, read_pre, Category.assoc]

variable (p : B ⟶ K)
abbrev param := ((Over.pullback p).map g).left

theorem compare_parameter :
    (parameter_square p T).isoPullback.hom ≫ change g (delta p) =
      delta (param g p) ≫ (parameter_square p S).isoPullback.hom := by
  apply pullback.hom_ext
  · erw [Category.assoc, show change g (delta p) ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
      ← Category.assoc, IsPullback.isoPullback_hom_fst, Category.assoc, IsPullback.isoPullback_hom_fst]
    have e : param g p ≫ pullback.fst S.hom p = pullback.fst T.hom p ≫ g.left := pullback.lift_fst _ _ _
    exact congrArg delta e.symm
  · erw [Category.assoc, show change g (delta p) ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _,
      IsPullback.isoPullback_hom_snd, Category.assoc, IsPullback.isoPullback_hom_snd]
    have e : param g p ≫ pullback.snd S.hom p = pullback.snd T.hom p := pullback.lift_snd _ _ _
    exact congrArg delta e.symm

theorem branch_pre (x : S ⟶ branches p q) :
    (branch p q T (g ≫ x)).left = param g p ≫ (branch p q S x).left := by
  rw [branch_apply, branch_apply, branchRead, read_pre_map, ← Category.assoc, compare_parameter,
    Category.assoc]
  rfl
end SquareKit.Cubical.SmoothModes.Mapping
