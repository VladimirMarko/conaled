import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.CategoryTheory.Limits.FullSubcategory

/-! Vertical comparison with a specified splitting of the tangent projection. -/
noncomputable section
namespace Orbifolds.VerticalStack
open CategoryTheory Limits
variable {A B T : Type*} [Category A] [Category B] [Category T]
    (q : A ⥤ T) (p : T ⥤ B) (e : B ⥤ T)

/-- An invertible witness comparing q with its projection followed by zero. -/
structure Witness where
  point : A
  cell : q.obj point ≅ e.obj (p.obj (q.obj point))

variable {q p e}

@[ext] structure Change (x y : Witness q p e) where
  base : x.point ⟶ y.point
  square : q.map base ≫ y.cell.hom = x.cell.hom ≫ e.map (p.map (q.map base))

instance : Category (Witness q p e) where
  Hom := Change
  id x := ⟨𝟙 _,by simp⟩
  comp f g := ⟨f.base ≫ g.base,by
    rw [q.map_comp,p.map_comp,e.map_comp,Category.assoc,g.square,← Category.assoc,f.square,Category.assoc]⟩
  id_comp f := Change.ext (Category.id_comp f.base)
  comp_id f := Change.ext (Category.comp_id f.base)
  assoc f g h := Change.ext (Category.assoc f.base g.base h.base)

variable (q) (σ : e ⋙ p ≅ 𝟭 B)

/-- Transport the second coordinate of a pullback object to the indicated base. -/
def baseIso (x : CategoricalPullback q e) : p.obj (q.obj x.fst) ≅ x.snd :=
  p.mapIso x.iso ≪≫ σ.app x.snd

def Normal : ObjectProperty (Witness q p e) := fun x =>
  p.map x.cell.hom ≫ σ.hom.app (p.obj (q.obj x.point)) = 𝟙 _

abbrev Vertical := ObjectProperty.FullSubcategory (Normal q σ)

def compare : Vertical q σ ⥤ CategoricalPullback q e where
  obj x := ⟨x.obj.point,_,x.obj.cell⟩
  map f := ⟨f.hom.base,p.map (q.map f.hom.base),f.hom.square⟩
  map_id x := CategoricalPullback.hom_ext rfl (by change p.map (q.map (𝟙 _)) = 𝟙 _; simp)
  map_comp f g := CategoricalPullback.hom_ext rfl (by
    change p.map (q.map (f.hom.base ≫ g.hom.base)) = _
    rw [q.map_comp,p.map_comp];rfl)

theorem base_natural {x y : CategoricalPullback q e} (f : x ⟶ y) :
    p.map (q.map f.fst) ≫ (baseIso q σ y).hom = (baseIso q σ x).hom ≫ f.snd := by
  change p.map _ ≫ p.map _ ≫ σ.hom.app _ = (p.map _ ≫ σ.hom.app _) ≫ _
  rw [← Category.assoc,← p.map_comp,f.w,p.map_comp,Category.assoc,Category.assoc]
  exact congrArg (fun t => p.map x.iso.hom ≫ t) (σ.hom.naturality f.snd)

theorem forced {x y : Vertical q σ} (f : (compare q σ).obj x ⟶ (compare q σ).obj y) :
    p.map (q.map f.fst) = f.snd := by
  have h := base_natural q σ f
  have zero (z : Vertical q σ) :
      (baseIso q σ ((compare q σ).obj z)).hom = 𝟙 _ := z.property
  erw [zero,zero,Category.comp_id,Category.id_comp] at h
  exact h

def full : (compare q σ).FullyFaithful where
  preimage f := ObjectProperty.homMk ⟨f.fst,by
    erw [forced q σ f]
    exact f.w⟩
  map_preimage f := CategoricalPullback.hom_ext rfl (forced q σ f)
  preimage_map _ := rfl

def normalize (x : CategoricalPullback q e) : Vertical q σ :=
  ⟨⟨x.fst,x.iso ≪≫ (e.mapIso (baseIso q σ x)).symm⟩,by
    change p.map (x.iso.hom ≫ e.map (baseIso q σ x).inv) ≫ σ.hom.app _ = 𝟙 _
    have h : p.map (e.map (baseIso q σ x).inv) ≫ σ.hom.app _ =
        σ.hom.app _ ≫ (baseIso q σ x).inv := σ.hom.naturality _
    rw [p.map_comp,Category.assoc,h,← Category.assoc]
    exact (baseIso q σ x).hom_inv_id⟩

def recovery (x : CategoricalPullback q e) : (compare q σ).obj (normalize q σ x) ≅ x :=
  CategoricalPullback.mkIso (Iso.refl _) (baseIso q σ x) (by
    change q.map (𝟙 _) ≫ x.iso.hom =
      (x.iso.hom ≫ e.map (baseIso q σ x).inv) ≫ e.map (baseIso q σ x).hom
    rw [Category.assoc,← e.map_comp,Iso.inv_hom_id,e.map_id,q.map_id,
      Category.comp_id,Category.id_comp])

def comparison : Vertical q σ ≌ CategoricalPullback q e := by
  letI := (full q σ).faithful
  letI := (full q σ).full
  letI : (compare q σ).EssSurj := ⟨fun x => ⟨normalize q σ x,⟨recovery q σ x⟩⟩⟩
  letI : (compare q σ).IsEquivalence := {}
  exact (compare q σ).asEquivalence

def forget : Witness q p e ⥤ A where
  obj x := x.point
  map f := f.base

def lift {S : Type*} [Category S] (F : S ⥤ A)
    (α : F ⋙ q ≅ F ⋙ q ⋙ p ⋙ e) : S ⥤ Witness q p e where
  obj s := ⟨F.obj s,α.app s⟩
  map f := ⟨F.map f,α.hom.naturality f⟩
  map_id x := Change.ext (F.map_id x)
  map_comp f g := Change.ext (F.map_comp f g)

def cell : forget (p := p) (e := e) q ⋙ q ≅ forget q ⋙ q ⋙ p ⋙ e :=
  NatIso.ofComponents (fun x => x.cell) (fun f => f.square)

def modification {S : Type*} [Category S] {F G : S ⥤ Witness q p e}
    (t : F ⋙ forget q ⟶ G ⋙ forget q)
    (h : ∀ s, q.map (t.app s) ≫ (G.obj s).cell.hom =
      (F.obj s).cell.hom ≫ e.map (p.map (q.map (t.app s)))) : F ⟶ G where
  app s := ⟨t.app s,h s⟩
  naturality _ _ f := Change.ext (t.naturality f)

theorem normal_of_iso {x y : Witness q p e} (i : x ≅ y) (h : Normal q σ x) :
    Normal q σ y := by
  let k := p.mapIso (q.mapIso ((forget q).mapIso i))
  have n : p.map (e.map k.hom) ≫ σ.hom.app _ = σ.hom.app _ ≫ k.hom :=
    σ.hom.naturality _
  unfold Normal at *
  apply (cancel_epi k.hom).mp
  change p.map (q.map i.hom.base) ≫ _ = _ ≫ _
  rw [← Category.assoc,← p.map_comp,i.hom.square,p.map_comp,Category.assoc]
  erw [n,← Category.assoc,h,Category.id_comp,Category.comp_id]

theorem excluded (x : Witness q p e) (h : ¬ Normal q σ x) :
    ¬ (ObjectProperty.ι (Normal q σ)).EssSurj := by
  intro hs
  obtain ⟨y,⟨i⟩⟩ := hs.mem_essImage x
  exact h (normal_of_iso q σ i y.property)


/-- Families of witnesses are functors with an invertible comparison. -/
def families (S : Type*) [Category S] :
    (S ⥤ Witness q p e) ≃ Σ F : S ⥤ A, (F ⋙ q ≅ F ⋙ q ⋙ p ⋙ e) where
  toFun F := ⟨F ⋙ forget q,Functor.isoWhiskerLeft F (cell q)⟩
  invFun t := lift q t.1 t.2
  left_inv _ := rfl
  right_inv _ := rfl

def modifications {S : Type*} [Category S] (F G : S ⥤ Witness q p e) :
    (F ⟶ G) ≃ {t : F ⋙ forget q ⟶ G ⋙ forget q //
      ∀ s, q.map (t.app s) ≫ (G.obj s).cell.hom =
        (F.obj s).cell.hom ≫ e.map (p.map (q.map (t.app s)))} where
  toFun f := ⟨Functor.whiskerRight f (forget q),fun s => (f.app s).square⟩
  invFun t := modification q t.val t.property
  left_inv _ := rfl
  right_inv _ := rfl

end Orbifolds.VerticalStack
