import SquareKit.Internal.Cubical.SmoothMapConstructors

/-! Substitution for terms and the chosen counit naturality line.
The pullback projections determine the whole line, including on boxes. -/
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
variable {H : Presheaf.Context.{l}} {Y : Ordinary.{l}} {π : Y ⟶ δ H}
    (k : H ⟶ J) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k)
    {F : D ⥤ C} {B' : D} (r : Assignment Δ Γ F)

theorem read_subst (x : Term Δ B' i a) :
    h.read P γ (x.subst r) =
      (h.pre F).read (fun A => P (F.obj A)) (act r M P γ) x := by
  rw [read, Term.eval_subst]
  rfl

theorem read_pre (x : Term Γ A i a) :
    (h.read (σ := k ≫ σ) P (precompose M γ k m e) x).val =
      Source.change π ρ k m i ≫ (h.read P γ x).val := by
  apply h.lift_eq
  · rw [Category.assoc, read, lift_map]
    exact (x.eval_pre M P γ k m e).symm
  · rw [Category.assoc, (h.read P γ x).property, change_over k m e]

variable (f : A ⟶ B) (x : Term Γ A i .flat)

theorem natural_exists :
    ∃ L : Line (domain ρ i) (N.obj B).left,
      L.Above (N.obj B).hom (Line.const (baseMapAt σ ρ i)) ∧
      L.atEnd false = (h.read P γ (x.map f).counit).val ∧
      L.atEnd true = (h.read P γ (x.counit.apply f)).val ∧
      L.post (h.app B) = x.naturality M P γ f := by
  obtain ⟨o, l, u⟩ := x.naturality_ends M P γ f
  have w : 𝟙 _ ≫ baseMapAt (σ ≫ s) ρ i = baseMapAt σ ρ i ≫ delta s := by
    rw [Category.id_comp]
    cases i <;> rfl
  obtain ⟨L, a, b, c, d⟩ := pull_join (h.square B) w
    (h.read P γ (x.map f).counit).property (h.read P γ (x.counit.apply f)).property
    ((h.lift_map (A := B) ((x.map f).counit.eval M P γ)).trans (Category.id_comp _).symm)
    ((h.lift_map (A := B) ((x.counit.apply f).eval M P γ)).trans (Category.id_comp _).symm)
    o l u
  exact ⟨L, a, b, c, d⟩

def naturality := (h.natural_exists P γ f x).choose

theorem natural_eq {D : Ordinary.{l}} {b : D ⟶ δ L} {R S : Line D (N.obj B).left}
    (o : R.Above (N.obj B).hom (Line.const b)) (v : S.Above (N.obj B).hom (Line.const b))
    (w : R.post (h.app B) = S.post (h.app B)) : R = S := by
  apply Line.ext
  intro X I z j
  exact Types.ext_of_isPullback (((h.square B).app X).app I)
    (congrArg (fun L => Line.val L z j) w) ((o z j).trans (v z j).symm)

theorem naturality_ends :
    (h.naturality P γ f x).Above (N.obj B).hom (Line.const (baseMapAt σ ρ i)) ∧
    (h.naturality P γ f x).atEnd false =
      (h.read P γ x).val ≫ onMap (over N f) ≫ (h.atomEval P B).read ∧
    (h.naturality P γ f x).atEnd true =
      (h.read P γ x).val ≫ (h.atomEval P A).read ≫ (N.map f).left ∧
    (h.naturality P γ f x).post (h.app B) = x.naturality M P γ f := by
  obtain ⟨o, l, u, w⟩ := (h.natural_exists P γ f x).choose_spec
  refine ⟨o, l.trans ?_, u.trans ?_, w⟩
  · erw [read_counit, read_map, Category.assoc]
  · erw [read_apply, read_counit, Category.assoc]

theorem naturality_box (y : Term Γ A .crisp .atom) :
    h.naturality P γ f y.box = Line.const (h.read P γ (y.apply f)).val := by
  obtain ⟨o, _, _, w⟩ := (h.natural_exists P γ f y.box).choose_spec
  refine h.natural_eq (B := B) o ?_ ?_
  · intro U I z j
    exact congrArg (fun t => atLabel t z) (h.read P γ (y.apply f)).property
  · exact w.trans ((y.naturality_box M P γ f).trans
      (congrArg Line.const (h.lift_map (A := B) ((y.apply f).eval M P γ)).symm))

theorem naturality_weaken (y : Term Γ A .crisp .flat) :
    h.naturality P γ f y.weaken = (h.naturality P γ f y).reindex ρ := by
  obtain ⟨o, _, _, w⟩ := (h.natural_exists P γ f y.weaken).choose_spec
  obtain ⟨v, _, _, z⟩ := (h.natural_exists P γ f y).choose_spec
  exact h.natural_eq (B := B) o (fun t j => v (atLabel ρ t) j)
    (w.trans (congrArg (fun L => Line.reindex L ρ) z.symm))

theorem naturality_id {τ : J ⟶ K} (η : Valuation Γ M (τ ≫ 𝟙 K) ρ) :
    (identity M).naturality P η f x = x.naturality M P η f :=
  Line.ext fun y j => congrArg (fun H => Line.val H y j)
    ((identity M).natural_exists P η f x).choose_spec.2.2.2

theorem naturality_subst {A' : D} (g : A' ⟶ B') (y : Term Δ A' i .flat) :
    h.naturality P γ (F.map g) (y.subst r) =
      (h.pre F).naturality (fun A => P (F.obj A)) (act r M P γ) g y := by
  obtain ⟨o, _, _, w⟩ := (h.natural_exists P γ (F.map g) (y.subst r)).choose_spec
  obtain ⟨v, _, _, z⟩ := ((h.pre F).natural_exists (fun A => P (F.obj A)) (act r M P γ) g y).choose_spec
  exact h.natural_eq (B := F.obj B') o v (w.trans
    ((y.laws_subst g (𝟙 B') r M P γ).2.trans z.symm))

theorem naturality_pre :
    h.naturality (σ := k ≫ σ) P (precompose M γ k m e) f x =
      (h.naturality P γ f x).reindex (Source.change π ρ k m i) := by
  obtain ⟨o, _, _, w⟩ := (h.natural_exists (σ := k ≫ σ) P (precompose M γ k m e) f x).choose_spec
  obtain ⟨v, _, _, z⟩ := (h.natural_exists P γ f x).choose_spec
  refine h.natural_eq (B := B) o ?_ ?_
  · intro U I y j
    exact (v (atLabel (Source.change π ρ k m i) y) j).trans
      (congrArg (fun t => atLabel t y) (change_over (σ := σ) k m e i))
  · exact w.trans ((x.naturality_pre M P γ f k m e).trans
      (congrArg (fun L => Line.reindex L (Source.change π ρ k m i)) z.symm))

theorem naturality_paste {t : H ⟶ L} {R : C ⥤ Over (δ H)} (j : Change R N t)
    {τ : J ⟶ H} (η : Valuation Γ M ((τ ≫ t) ≫ s) ρ) :
    ((h.paste j).naturality (σ := τ) P η f x).post (j.app B) =
      h.naturality (σ := τ ≫ t) P η f x := by
  obtain ⟨o, _, _, w⟩ := ((h.paste j).natural_exists (σ := τ) P η f x).choose_spec
  obtain ⟨v, _, _, z⟩ := (h.natural_exists (σ := τ ≫ t) P η f x).choose_spec
  refine h.natural_eq (B := B) ?_ v (w.trans z.symm)
  intro U I y b
  exact (congrArg (fun t => atLabel t
    (((h.paste j).naturality (σ := τ) P η f x).val y b)) (j.square B).w).trans
    (congrArg (atLabel (delta t)) (o y b) |>.trans
      (congrArg (fun t => atLabel t y)
        (show baseMapAt τ ρ i ≫ delta t = baseMapAt (τ ≫ t) ρ i by cases i <;> rfl)))

end Change
end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped
