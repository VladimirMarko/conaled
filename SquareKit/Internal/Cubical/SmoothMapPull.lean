import SquareKit.Internal.Cubical.SmoothMapLaw
import SquareKit.Internal.Cubical.SmoothCohereChange

/-! Change a diagram of crisp functions by a cartesian square at
each vertex. Lift values in both zones through the induced squares. -/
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

structure Change (N : C ⥤ Over (δ L)) (M : C ⥤ Over (δ K)) (s : L ⟶ K) where
  app : ∀ A, (N.obj A).left ⟶ (M.obj A).left
  square : ∀ A, IsPullback (app A) (N.obj A).hom (M.obj A).hom (delta s)
  natural : ∀ {A B} (f : A ⟶ B), (N.map f).left ≫ app B = app A ≫ (M.map f).left

namespace Change
variable (h : Change N M s) (P : ∀ A, LocalOperations (M.obj A).hom)
    (γ : Valuation Γ M (σ ≫ s) ρ)

def atType (A : C) : (a : Ty) → carrier (N.obj A).hom a ⟶ carrier (M.obj A).hom a
  | .atom => h.app A
  | .flat => Flat.change (h.square A)
  | .twice => Flat.change (Flat.square (h.square A))

theorem cartesian (A : C) (a : Ty) :
    IsPullback (h.atType A a) (projection (N.obj A).hom a) (projection (M.obj A).hom a) (delta s) := by
  cases a
  · exact h.square A
  · exact Flat.square (h.square A)
  · exact Flat.square (Flat.square (h.square A))

def lift (x : ValueAt (M.obj A).hom (σ ≫ s) ρ i a) : ValueAt (N.obj A).hom σ ρ i a :=
  ⟨(h.cartesian A a).lift x.val (baseMapAt σ ρ i) (by rw [x.property]; cases i <;> rfl),
    (h.cartesian A a).lift_snd _ _ _⟩

theorem lift_map (x : ValueAt (M.obj A).hom (σ ≫ s) ρ i a) :
    (h.lift (A := A) x).val ≫ h.atType A a = x.val :=
  (h.cartesian A a).lift_fst _ _ _

theorem lift_eq (x : ValueAt (M.obj A).hom (σ ≫ s) ρ i a)
    {y : domain ρ i ⟶ carrier (N.obj A).hom a}
    (e : y ≫ h.atType A a = x.val) (o : y ≫ projection (N.obj A).hom a = baseMapAt σ ρ i) :
    (h.lift (A := A) x).val = y :=
  (h.cartesian A a).hom_ext ((h.lift_map (A := A) x).trans e.symm)
    ((h.lift (A := A) x).property.trans o.symm)

def pre (F : D ⥤ C) : Change (F ⋙ N) (F ⋙ M) s :=
  ⟨fun A => h.app (F.obj A), fun A => h.square (F.obj A), fun f => h.natural (F.map f)⟩

abbrev read (t : Term Γ A i a) := h.lift (A := A) (t.eval M P γ)

variable {H : Presheaf.Context.{l}} {t : H ⟶ L} {R : C ⥤ Over (δ H)} (k : Change R N t)

def paste : Change R M (t ≫ s) where
  app A := k.app A ≫ h.app A
  square A := composite (k.square A) (h.square A)
  natural f := by rw [← Category.assoc, k.natural, Category.assoc, h.natural, Category.assoc]

theorem atType_paste (A : C) (a : Ty) :
    (h.paste k).atType A a = k.atType A a ≫ h.atType A a := by
  cases a
  · rfl
  · exact change_comp (k.square A) (h.square A)
  · exact (change_eq (Flat.square (composite (k.square A) (h.square A)))
      (composite (Flat.square (k.square A)) (Flat.square (h.square A)))
      (change_comp (k.square A) (h.square A))).trans
        (change_comp (Flat.square (k.square A)) (Flat.square (h.square A)))

theorem lift_paste {τ : J ⟶ H} (x : ValueAt (M.obj A).hom ((τ ≫ t) ≫ s) ρ i a) :
    (h.paste k).lift (A := A) (σ := τ)
      (⟨x.val, by rw [x.property, Category.assoc]⟩ : ValueAt (M.obj A).hom (τ ≫ t ≫ s) ρ i a) =
    k.lift (A := A) (h.lift (A := A) x) := by
  apply Subtype.ext
  apply (h.paste k).lift_eq _ _ (k.lift (A := A) (h.lift (A := A) x)).property
  rw [atType_paste, ← Category.assoc, k.lift_map, h.lift_map]

def identity (M : C ⥤ Over (δ K)) : Change M M (𝟙 K) :=
  ⟨fun _ => 𝟙 _, fun _ => IsPullback.of_id_fst, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩

theorem atType_id (M : C ⥤ Over (δ K)) (A : C) (a : Ty) :
    (identity M).atType A a = 𝟙 _ := by
  cases a
  · rfl
  · exact onMap_id _
  · exact (change_eq (Flat.square ((identity M).square A))
      (show IsPullback (𝟙 _) (display (M.obj A).hom) (display (M.obj A).hom) (delta (𝟙 K)) from
        IsPullback.of_id_fst) (onMap_id _)).trans (onMap_id _)

theorem lift_id {τ : J ⟶ K} (x : ValueAt (M.obj A).hom (τ ≫ 𝟙 K) ρ i a) :
    ((identity M).lift (A := A) x).val = x.val := by
  have e := (identity M).lift_map (A := A) x
  rw [atType_id, Category.comp_id] at e
  exact e

end Change
end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped
