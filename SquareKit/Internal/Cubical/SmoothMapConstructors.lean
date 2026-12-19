import SquareKit.Internal.Cubical.SmoothNaturalChange
import SquareKit.Internal.Cubical.SmoothMapPull

/-! Compute every term former in the changed diagram. Both counits
are pulled from the given evaluation at the original vertex. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Source.Mapped
open CategoryTheory Limits IndexedTree Points StageFilling
universe u v w l
variable {C D : Type v} [Category.{w} C] [Category.{w} D]
    {Γ : C → Variables.{u}} {Δ : D → Variables.{u}} {A B : C} {i : Zone} {a : Ty}
    {K L J : Presheaf.Context.{l}} {X : Ordinary.{l}} {σ : J ⟶ L} {ρ : X ⟶ δ J}
    {s : L ⟶ K} {M : C ⥤ Over (δ K)} {N : C ⥤ Over (δ L)}

namespace Change
variable (h : Change N M s) (P : ∀ A, LocalOperations (M.obj A).hom)
    (γ : Valuation Γ M (σ ≫ s) ρ)

theorem lift_post {b : Ty} (x : ValueAt (M.obj A).hom (σ ≫ s) ρ i a)
    (y : ValueAt (M.obj B).hom (σ ≫ s) ρ i b)
    {f : carrier (M.obj A).hom a ⟶ carrier (M.obj B).hom b}
    {g : carrier (N.obj A).hom a ⟶ carrier (N.obj B).hom b}
    (e : x.val ≫ f = y.val) (o : g ≫ projection (N.obj B).hom b = projection (N.obj A).hom a)
    (k : g ≫ h.atType B b = h.atType A a ≫ f) :
    (h.lift (A := B) y).val = (h.lift (A := A) x).val ≫ g := by
  apply h.lift_eq
  · rw [Category.assoc, k, ← Category.assoc, lift_map, e]
  · rw [Category.assoc, o, (h.lift (A := A) x).property]

theorem read_var (x : Γ A i a) :
    (h.read P γ (.var x)).val = (h.lift (A := A) (γ A x)).val := rfl

theorem read_weaken (x : Term Γ A .crisp a) :
    (h.read P γ x.weaken).val = ρ ≫ (h.read P γ x).val := by
  apply h.lift_eq
  · exact (Category.assoc _ _ _).trans (congrArg (ρ ≫ ·) (h.lift_map (A := A) (x.eval M P γ)))
  · exact (Category.assoc _ _ _).trans (congrArg (ρ ≫ ·) (h.read P γ x).property)

theorem read_box (x : Term Γ A .crisp .atom) :
    (h.read P γ x.box).val = introMap (N.obj A).hom (h.read P γ x).val := by
  apply h.lift_eq
  · refine (onMap_intro (h.square A).w _).trans ?_
    exact congrArg (introMap (M.obj A).hom) (h.lift_map (A := A) (x.eval M P γ))
  · exact box_over σ (h.read P γ x).property

theorem read_boxFlat (x : Term Γ A .crisp .flat) :
    (h.read P γ x.boxFlat).val = introMap (display (N.obj A).hom) (h.read P γ x).val := by
  apply h.lift_eq
  · refine (onMap_intro (Flat.square (h.square A)).w _).trans ?_
    exact congrArg (introMap (display (M.obj A).hom)) (h.lift_map (A := A) (x.eval M P γ))
  · exact box_over σ (h.read P γ x).property

abbrev atomEval (A : C) := (Evaluation.fromOps (P A)).pull (h.square A)
abbrev flatEval (A : C) :=
  (Evaluation.fromOps (imageOps (lawful (P A).lawful))).pull (Flat.square (h.square A))

theorem read_counit (x : Term Γ A i .flat) :
    (h.read P γ x.counit).val = (h.read P γ x).val ≫ (h.atomEval P A).read :=
  h.lift_post (A := A) (B := A) (x.eval M P γ) (x.counit.eval M P γ)
    (f := exit (P A)) rfl (h.atomEval P A).over (Evaluation.pull_read _ _)

theorem read_counitFlat (x : Term Γ A i .twice) :
    (h.read P γ x.counitFlat).val = (h.read P γ x).val ≫ (h.flatEval P A).read :=
  h.lift_post (A := A) (B := A) (x.eval M P γ) (x.counitFlat.eval M P γ)
    (f := exit (imageOps (lawful (P A).lawful))) rfl (h.flatEval P A).over (Evaluation.pull_read _ _)

theorem read_duplicate (x : Term Γ A i .flat) :
    (h.read P γ x.duplicate).val = (h.read P γ x).val ≫ Flat.duplicate ((N.obj A).hom.app here) :=
  h.lift_post (A := A) (B := A) (x.eval M P γ) (x.duplicate.eval M P γ)
    (f := Flat.duplicate ((M.obj A).hom.app here)) rfl (duplicate_over _) (duplicate_natural (h.square A).w)

variable (f : A ⟶ B)

theorem read_apply (x : Term Γ A i .atom) :
    (h.read P γ (x.apply f)).val = (h.read P γ x).val ≫ (N.map f).left :=
  h.lift_post (A := A) (B := B) (x.eval M P γ) ((x.apply f).eval M P γ)
    (f := (M.map f).left) rfl (Over.w _) (h.natural f)

theorem map_square :
    onMap (over N f) ≫ Flat.change (h.square B) = Flat.change (h.square A) ≫ onMap (over M f) :=
  onMap_commute (s := 𝟙 L) (u := 𝟙 K) (i := s) (j := s)
    (over N f) (over M f) (h.square A).w (h.square B).w
    ((Category.id_comp s).trans (Category.comp_id s).symm) (h.natural f)

theorem read_map (x : Term Γ A i .flat) :
    (h.read P γ (x.map f)).val = (h.read P γ x).val ≫ onMap (over N f) :=
  h.lift_post (A := A) (B := B) (x.eval M P γ) ((x.map f).eval M P γ)
    (f := onMap (over M f)) (g := onMap (over N f)) rfl
    ((onMap_over (over N f)).trans (Category.comp_id _)) (h.map_square f)

end Change
end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped
