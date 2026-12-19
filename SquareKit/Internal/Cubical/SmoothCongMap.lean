import SquareKit.Internal.Cubical.SmoothFunctionNaturality

/-! Maps between the marked endpoint displays of two fibers.
Their two pullbacks determine the lifts before choosing a naturality proof. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K : Presheaf.Context.{u+1}} {A B C : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ K} {r : C ⟶ δ K} {s t v : K ⟶ F.codes}
    {f : A ⟶ F.total} {g : B ⟶ F.total} {l : C ⟶ F.total}
    {h : IsPullback f p F.family (delta s)} {k : IsPullback g q F.family (delta t)}
    {o : IsPullback l r F.family (delta v)}
    (X : Fiber Z h) (Y : Fiber Z k) {m : A ⟶ B}

structure Map (X : Fiber Z h) (Y : Fiber Z k) (m : A ⟶ B) where
  over : m ≫ q = p
  pair : X.B ⟶ Y.B
  total : X.C ⟶ Y.C
  first : pair ≫ Y.q = X.q ≫ delta (m.app here)
  second : pair ≫ Y.l = X.l ≫ m
  base : total ≫ Y.t = X.t ≫ delta (pair.app here)
  lift : total ≫ Y.j = X.j ≫ pair
  ends : ∀ j, X.ends j ≫ total = delta (pair.app here) ≫ Y.ends j

def map (a : m ≫ q = p) : Map X Y m := by
  let P := lift_map X.first Y.first a (NatTrans.congr_app a here)
  let R := lift_endpoints X.M.square Y.M.square X.M.over Y.M.over X.M.left X.M.right
    Y.M.left Y.M.right P.choose_spec.1 (X.map_point Y P.choose_spec.1 P.choose_spec.2)
  exact ⟨a, P.choose, R.choose, P.choose_spec.1, P.choose_spec.2,
    R.choose_spec.1, R.choose_spec.2.2, R.choose_spec.2.1⟩

variable {X Y}
def Naturality.toMap (H : Naturality X Y m) : Map X Y m :=
  ⟨H.over, H.w, H.u, H.first, H.left, H.v, H.right, H.e⟩

namespace Map

instance : Subsingleton (Map X Y m) where
  allEq R S := by
    have i := Y.first.hom_ext (R.second.trans S.second.symm) (R.first.trans S.first.symm)
    have j : R.total = S.total := by
      apply Y.M.square.hom_ext
      · rw [R.lift, S.lift, i]
      · rw [R.base, S.base, i]
    cases R
    cases S
    congr

def identity (X : Fiber Z h) : Map X X (𝟙 A) where
  over := Category.id_comp _
  pair := 𝟙 _
  total := 𝟙 _
  first := (Category.id_comp _).trans (Category.comp_id _).symm
  second := (Category.id_comp _).trans (Category.comp_id _).symm
  base := (Category.id_comp _).trans (Category.comp_id _).symm
  lift := (Category.id_comp _).trans (Category.comp_id _).symm
  ends _ := (Category.comp_id _).trans (Category.id_comp _).symm

variable {W : Fiber Z o} {n : B ⟶ C} (R : Map X Y m) (S : Map Y W n)

def comp : Map X W (m ≫ n) where
  over := by rw [Category.assoc, S.over, R.over]
  pair := R.pair ≫ S.pair
  total := R.total ≫ S.total
  first := by rw [Category.assoc, S.first, ← Category.assoc, R.first, Category.assoc]; rfl
  second := by rw [Category.assoc, S.second, ← Category.assoc, R.second, Category.assoc]
  base := by rw [Category.assoc, S.base, ← Category.assoc, R.base, Category.assoc]; rfl
  lift := by rw [Category.assoc, S.lift, ← Category.assoc, R.lift, Category.assoc]
  ends j := by rw [← Category.assoc, R.ends, Category.assoc, S.ends, ← Category.assoc]; rfl

end Map
end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber
