import SquareKit.Internal.PresheafFamilyClassification

/-! Name small families on a context one level higher by evaluating
them on raised representables. Their decoder acts on the original
small values before lifting the total display. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.RepresentableClassification.Charts
open CategoryTheory Opposite
universe u
variable {C : Type} [Category.{0} C] {Γ : Context.{u} C} {Ξ Ω : Context.{u+1} C}
def chart (x : Ξ.Elements) : raisedContext (representable.{u} x.obj.unop) ⟶ Ξ where
  app _ := TypeCat.ofHom (fun f => Ξ.map f.down.down.op x.val)
  naturality I J k := by
    apply ConcreteCategory.hom_ext
    intro f
    exact ConcreteCategory.congr_hom (Ξ.map_comp f.down.down.op k) x.val

theorem chart_pre {x y : Ξ.Elements} (f : x ⟶ y) :
    raisedSub (representableMap f.hom.unop) ≫ chart x = chart y := by
  apply NatTrans.ext
  funext J
  apply ConcreteCategory.hom_ext
  intro g
  exact (ConcreteCategory.congr_hom (Ξ.map_comp f.hom g.down.down.op) x.val).trans
    (congrArg (Ξ.map g.down.down.op) f.map_val)

theorem chart_post (σ : Ω ⟶ Ξ) (x : Ω.Elements) :
    chart (σ.mapElements.obj x) = chart x ≫ σ := by
  apply NatTrans.ext
  funext J
  apply ConcreteCategory.hom_ext
  intro g
  exact (σ.naturality_apply g.down.down.op x.val).symm

abbrev FamilyOn (Ξ : Context.{u+1} C) := Ξ.Elements ⥤ Type u
variable (U : FamilyOn Ξ) (σ : raisedContext Γ ⟶ Ξ)
abbrev restrict := raisedElements Γ ⋙ σ.mapElements ⋙ U

variable {S : System.{u} C}
def name (D : ∀ {Δ : Context.{u} C}, (raisedContext Δ ⟶ Ξ) → S.Data Δ)
    (h : ∀ {Δ Θ : Context.{u} C} (s : raisedContext Δ ⟶ Ξ) (t : Θ ⟶ Δ),
      S.restrict (D s) t = D (raisedSub t ≫ s)) : Ξ ⟶ S.codes where
  app I := TypeCat.ofHom fun x => D (chart (Ξ.elementsMk I x))
  naturality I J k := by
    apply ConcreteCategory.hom_ext
    intro x
    let f : Ξ.elementsMk I x ⟶ Ξ.elementsMk J (Ξ.map k x) := Functor.Elements.homMk k rfl
    exact ((h _ _).trans (congrArg D (chart_pre f))).symm

theorem name_pre (D : ∀ {Δ : Context.{u} C}, (raisedContext Δ ⟶ Ξ) → S.Data Δ)
    (h : ∀ {Δ Θ : Context.{u} C} (s : raisedContext Δ ⟶ Ξ) (t : Θ ⟶ Δ),
      S.restrict (D s) t = D (raisedSub t ≫ s)) :
    σ ≫ name D h = S.code (D σ) := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact (congrArg D (chart_post σ ((raisedContext Γ).elementsMk I x))).trans
    (h σ (represented (Γ.elementsMk I x.down))).symm

def chartCode (U : FamilyOn Ξ) : Ξ ⟶ PresheafFamily.system.{u}.codes :=
  name (S := PresheafFamily.system) (restrict U) (fun _ _ => rfl)

abbrev viewAt (x : Ξ.Elements) := raisedElements _ ⋙ (chart x).mapElements

theorem decodeMap_heq {x y : Ξ.Elements} (f : x ⟶ y)
    (a : ((chartCode U).mapElements ⋙ PresheafFamily.universalDecode).obj x) :
    HEq (((chartCode U).mapElements ⋙ PresheafFamily.universalDecode).map f a)
      (U.map ((viewAt x).map (representableGenericHom f.hom.unop)) a) :=
  cast_heq _ _

theorem chart_evaluation :
    CategoricalEvaluation U ((chartCode U).mapElements ⋙ PresheafFamily.universalDecode) where
  obj _ := rfl
  map := by
    intro x y f
    apply ConcreteCategory.hom_ext
    intro a
    have targetRel : (viewAt x).obj
        ((representableMap f.hom.unop).mapElements.obj (representableGeneric.{u} y.obj.unop)) =
          evaluatedElement y :=
      congrArg (fun (σ : raisedContext (representable.{u} y.obj.unop) ⟶ Ξ) =>
        (raisedElements _ ⋙ σ.mapElements).obj (representableGeneric.{u} y.obj.unop)) (chart_pre f)
    have hm := family_map_heq U (evaluatedMap f)
      ((viewAt x).map (representableGenericHom f.hom.unop)) targetRel.symm
      (heq_of_eq (by
        simp only [evaluatedMap, Functor.Elements.comp_hom, elements_eqToHom_hom]
        exact Category.comp_id f.hom)) a
    exact eq_of_heq ((decodeMap_heq U f a).trans hm.symm)

def chartRecovery : (chartCode U).mapElements ⋙ PresheafFamily.universalDecode ≅ U :=
  (chart_evaluation U).iso
end SquareKit.RepresentableClassification.Charts
