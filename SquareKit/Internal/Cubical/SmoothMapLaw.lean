import SquareKit.Internal.Cubical.SmoothMapTerm

/-! Compare the two evaluations of flat-map-compose and retain the
chosen counit naturality line through joint function and term substitution. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Source.Mapped
open CategoryTheory IndexedTree Points StageFilling
universe u v w l
variable {C D : Type v} [Category.{w} C] [Category.{w} D]
    {Γ : C → Variables.{u}} {Δ : D → Variables.{u}} {A B : C} {i : Zone} {a : Ty}
    {K L : Presheaf.Context.{l}} {X : Ordinary.{l}} {σ : L ⟶ K} {ρ : X ⟶ δ L}
    (M : C ⥤ Over (δ K)) (P : ∀ A, LocalOperations (M.obj A).hom)


variable (γ : Valuation Γ M σ ρ) {T : C} (f : A ⟶ B) (g : B ⟶ T)

private def move {a b : Over (δ K)} (x : a ⟶ b) :=
  onMap (show x.left ≫ b.hom = a.hom ≫ delta (𝟙 K) from
    (Over.w x).trans (Category.comp_id _).symm)

theorem map_comp :
    onMap (over M (f ≫ g)) = onMap (over M f) ≫ onMap (over M g) :=
  (congrArg move (M.map_comp f g)).trans (onMap_comp (over M f) (over M g))

theorem map_id (A : C) : onMap (over M (𝟙 A)) = 𝟙 _ :=
  (congrArg move (M.map_id A)).trans (onMap_id _)

theorem Term.map_box (x : Term Γ A .crisp .atom) :
    (x.box.map f).eval M P γ = (x.apply f).box.eval M P γ :=
  Subtype.ext (onMap_intro (over M f) _)

theorem Term.map_comp (z : Term Γ A i .flat) :
    (z.map (f ≫ g)).eval M P γ = ((z.map f).map g).eval M P γ := by
  apply Subtype.ext
  simp only [eval, Mapped.map_comp]
  rfl

def Term.composition (z : Term Γ A i .flat) :=
  Line.const ((z.map (f ≫ g)).eval M P γ).val

theorem Term.composition_ends (z : Term Γ A i .flat) :
    let H := z.composition M P γ f g
    H.Above (display (M.obj T).hom) (Line.const (baseMapAt σ ρ i)) ∧
    H.atEnd false = ((z.map (f ≫ g)).eval M P γ).val ∧
    H.atEnd true = (((z.map f).map g).eval M P γ).val :=
  ⟨fun x _ => congrArg (fun m => atLabel m x) ((z.map (f ≫ g)).eval M P γ).property,
    rfl, congrArg Subtype.val (z.map_comp M P γ f g)⟩

theorem Term.composition_box (x : Term Γ A .crisp .atom) :
    x.box.composition M P γ f g = Line.const (((x.apply f).apply g).box.eval M P γ).val := by
  unfold composition
  rw [map_box]
  simp only [eval, M.map_comp, Over.comp_left]
  rfl

def Term.naturality (z : Term Γ A i .flat) :=
  (naturalLine (over M f) (P A) (P B)).reindex (z.eval M P γ).val

theorem Term.naturality_ends (z : Term Γ A i .flat) :
    let H := z.naturality M P γ f
    H.Above (M.obj B).hom (Line.const (baseMapAt σ ρ i)) ∧
    H.atEnd false = ((z.map f).counit.eval M P γ).val ∧
    H.atEnd true = ((z.counit.apply f).eval M P γ).val := by
  obtain ⟨o, a, b, _⟩ := (counit_natural (over M f) (P A) (P B)).choose_spec
  refine ⟨?_, (congrArg ((z.eval M P γ).val ≫ ·) a).trans (Category.assoc _ _ _).symm,
    (congrArg ((z.eval M P γ).val ≫ ·) b).trans (Category.assoc _ _ _).symm⟩
  have d : (z.eval M P γ).val ≫ display (M.obj A).hom = baseMapAt σ ρ i := (z.eval M P γ).property
  rw [← d]
  exact fun {_ _} x j => o (atLabel (z.eval M P γ).val x) j

theorem Term.naturality_box (x : Term Γ A .crisp .atom) :
    x.box.naturality M P γ f = Line.const ((x.apply f).eval M P γ).val := by
  have e := (counit_natural (over M f) (P A) (P B)).choose_spec.2.2.2
  refine (congrArg (fun H => Line.reindex H (raw.map (x.eval M P γ).val)) e).trans ?_
  exact congrArg Line.const (congrArg (· ≫ (M.map f).left) (raw_eval (x.eval M P γ).val))

variable {F : C ⥤ D} (r : Assignment Γ Δ F)
    (N : D ⥤ Over (δ K)) (Q : ∀ A, LocalOperations (N.obj A).hom)
    (η : Valuation Δ N σ ρ)

theorem Term.laws_subst (z : Term Γ A i .flat) :
    (z.subst r).composition N Q η (F.map f) (F.map g) =
      z.composition (F ⋙ N) (fun A => Q (F.obj A)) (act r N Q η) f g ∧
    (z.subst r).naturality N Q η (F.map f) =
      z.naturality (F ⋙ N) (fun A => Q (F.obj A)) (act r N Q η) f := by
  refine ⟨?_, ?_⟩
  · unfold composition
    rw [← F.map_comp]
    exact congrArg (fun x => Line.const x.val) ((z.map (f ≫ g)).eval_subst r N Q η)
  · simp only [naturality, eval_subst]

theorem Term.naturality_pre {J : Presheaf.Context.{l}} {Y : Ordinary.{l}} {π : Y ⟶ δ J}
    (k : J ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k) (z : Term Γ A i .flat) :
    z.naturality M P (precompose M γ k m e) f =
      (z.naturality M P γ f).reindex (change π ρ k m i) := by
  simp only [naturality, eval_pre]
  rfl

end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped
