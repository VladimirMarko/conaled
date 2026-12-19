import Examples.SmoothMapTerm
import SquareKit.Internal.Cubical.SmoothMapPullLaws

/-! Change the diagram and replace both the function word and its
ordinary argument. Test nested boxing and both induced evaluations. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothMapPull
open CategoryTheory SquareKit.Cubical.SmoothModes IndexedTree Points StageFilling
  Flat.Source Flat.Source.Mapped SmoothMapTerm
universe u
variable {K L J : SquareKit.Cubical.Presheaf.Context.{u}} {X : Ordinary.{u}}
    {σ : J ⟶ L} {ρ : X ⟶ δ J} {s : L ⟶ K}
    {M : Paths Node ⥤ Over (δ K)} {N : Paths Node ⥤ Over (δ L)}
    (c : Change N M s) (P : ∀ A, LocalOperations (M.obj A).hom)
    (γ : Valuation Slot M (σ ≫ s) ρ)

theorem supplied :
    (c.pre (Paths.lift shrink)).naturality (fun A => P ((Paths.lift shrink).obj A))
      (act second M P γ) f x =
    c.naturality P γ ((Paths.lift shrink).map f) y.box.weaken ∧
    (c.read P γ (x.subst second)).val =
      ρ ≫ Flat.introMap (N.obj A).hom (c.lift (A := A) (γ A Slot.y)).val := by
  refine ⟨(c.naturality_subst P γ second f x).symm, ?_⟩
  change (c.read P γ y.box.weaken).val = _
  rw [c.read_weaken, c.read_box]
  exact congrArg (fun z => ρ ≫ Flat.introMap (N.obj A).hom z) (c.read_var P γ Slot.y)

theorem nested :
    (c.read P γ y.box.boxFlat.counitFlat).val =
      Flat.introMap (Flat.display (N.obj A).hom) (c.read P γ y.box).val ≫ (c.flatEval P A).read ∧
    (c.read P γ x.duplicate).val = (c.read P γ x).val ≫ Flat.duplicate ((N.obj A).hom.app here) ∧
    c.naturality P γ f y.box = Line.const (c.read P γ (y.apply f)).val := by
  refine ⟨?_, c.read_duplicate P γ x, c.naturality_box P γ f y⟩
  rw [c.read_counitFlat, c.read_boxFlat]
  rfl

theorem supplied_line :
    c.naturality P γ f (x.subst second) =
      Line.const (ρ ≫ (c.read P γ (y.apply f)).val) := by
  change c.naturality P γ f y.box.weaken = _
  rw [c.naturality_weaken, c.naturality_box]
  rfl

example := c.read_subst P γ first (x.map (f ≫ g))

variable {U : SquareKit.Cubical.Presheaf.Context.{u}} {Y : Ordinary.{u}} {π : Y ⟶ δ U}
    (k : U ⟶ J) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k)

theorem zones (e : m ≫ ρ = π ≫ delta k) :
    let η := precompose M γ k m e
    (c.read (σ := k ≫ σ) P η (x.map h)).val = m ≫ (c.read P γ (x.map h)).val ∧
    c.naturality (σ := k ≫ σ) P η f (x.map h) = (c.naturality P γ f (x.map h)).reindex m ∧
    c.naturality (σ := k ≫ σ) P η g (y.apply f).box =
      (c.naturality P γ g (y.apply f).box).reindex (delta k) :=
  ⟨c.read_pre P γ k m e (x.map h), c.naturality_pre P γ k m e f (x.map h),
    c.naturality_pre P γ k m e g (y.apply f).box⟩

variable {R : Paths Node ⥤ Over (δ U)} {t : U ⟶ L} (d : Change R N t)
    {τ : J ⟶ U} (η : Valuation Slot M ((τ ≫ t) ≫ s) ρ)

example := c.lift_paste d (A := A) (x.duplicate.eval M P η)
example := c.naturality_paste P f (x.map h) d η
example (ζ : Valuation Slot M ((σ ≫ s) ≫ 𝟙 K) ρ) :=
  Change.lift_id (M := M) (A := A) (x.eval M P ζ)

example (ζ : Valuation Slot M ((σ ≫ s) ≫ 𝟙 K) ρ) :=
  Change.naturality_id P f x ζ

section
variable {K L J : SquareKit.Cubical.Presheaf.Context.{3}} {X : Ordinary.{3}}
    {σ : J ⟶ L} {ρ : X ⟶ δ J} {s : L ⟶ K}
    {M : Paths Node ⥤ Over (δ K)} {N : Paths Node ⥤ Over (δ L)}
    (c : Change N M s) (P : ∀ A, LocalOperations (M.obj A).hom)
    (γ : Valuation Slot M (σ ≫ s) ρ)

theorem levels (a : SmallFibers.{3,0} (M.obj A).hom) (b : SmallFibers.{3,2} (M.obj B).hom)
    (j : SmallFibers.{3,1} (M.obj C).hom) :
    let z := x.subst first
    let i := (Paths.lift expand).map (f ≫ g)
    let H := c.naturality P γ i z
    SmallFibers.{3,0} (Flat.display (N.obj A).hom) ∧
    SmallFibers.{3,2} (Flat.display (N.obj B).hom) ∧
    SmallFibers.{3,1} (Flat.display (N.obj C).hom) ∧
    H.Above (N.obj C).hom (Line.const (ρ ≫ delta σ)) ∧
    H.atEnd false = (c.read P γ z).val ≫ Flat.onMap (over N i) ≫ (c.atomEval P C).read ∧
    H.atEnd true = (c.read P γ z).val ≫ (c.atomEval P A).read ≫ (N.map i).left ∧
    H.post (c.app C) = z.naturality M P γ i :=
  ⟨Flat.small (a.pull (c.square A)), Flat.small (b.pull (c.square B)), Flat.small (j.pull (c.square C)),
    c.naturality_ends P γ _ _⟩
end

end Examples.SmoothMapPull
