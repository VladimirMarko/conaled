import Applications.AlgebraicGeometry.BaseChange
import SquareKit.PresheafCompiler
import SquareKit.AmbientStaticFunction

/-! Selected polynomial affine spaces with all their over-base scheme maps,
embedded into ordinary presheaves. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AffineAmbientCompiler
open CategoryTheory Opposite FirstOrderCompiler AffinePolynomialCompiler
variable (R : Type) [CommRing R]

structure Space (R : Type) where
  type : Ty

instance : Category (Space R) where
  Hom A B := GeometricHom R A.type B.type
  id A := geometricIdentity R A.type
  comp f g := geometricComp R g f
  id_comp f := by apply Subtype.ext; exact Category.id_comp f.val
  comp_id f := by apply Subtype.ext; exact Category.comp_id f.val
  assoc f g h := by apply Subtype.ext; exact Category.assoc f.val g.val h.val

abbrev representable (a : Ty) := yoneda.obj (⟨a⟩ : Space R)
abbrev Ambient := SquareKit.PresheafCompiler.Ambient (Space R)

def encode {a b : Ty} (f : GeometricHom R a b) : representable R a ⟶ representable R b :=
  yoneda.map (C := Space R) f

def decode {a b : Ty} (f : representable R a ⟶ representable R b) : GeometricHom R a b :=
  SquareKit.PresheafCompiler.decode f

 @[simp] theorem decode_encode {a b : Ty} (f : GeometricHom R a b) : decode R (encode R f) = f :=
  SquareKit.PresheafCompiler.decode_map (C := Space R) (A := ⟨a⟩) (B := ⟨b⟩) f
 @[simp] theorem encode_decode {a b : Ty} (f : representable R a ⟶ representable R b) : encode R (decode R f) = f :=
  SquareKit.PresheafCompiler.map_decode f

theorem encode_reflects {a b : Ty} (f g : GeometricHom R a b) : encode R f = encode R g ↔ f = g :=
  SquareKit.PresheafCompiler.map_reflects (C := Space R) (A := ⟨a⟩) (B := ⟨b⟩) f g

theorem encode_comp {a b c : Ty} (f : GeometricHom R a b) (g : GeometricHom R b c) :
    encode R (geometricComp R g f) = encode R f ≫ encode R g := by
  ext U x
  apply Subtype.ext
  exact (Category.assoc x.val f.val g.val).symm

theorem decode_unique {a b : Ty} (f : representable R a ⟶ representable R b) :
    ∃! g : GeometricHom R a b, encode R g = f := by
  refine ⟨decode R f, encode_decode R f, ?_⟩
  intro g hg
  simpa using congrArg (decode R) hg

theorem decode_stage {a b : Ty} (f : representable R a ⟶ representable R b)
    (U : Space R) (x : GeometricHom R U.type a) :
    f.app (op U) x = geometricComp R (decode R f) x :=
  SquareKit.PresheafCompiler.decode_stage f x

open PolynomialMap SquareKit MonoidalCategory

theorem pair_comp {a b c d : Ty} (f : GeometricHom R b c) (g : GeometricHom R b d)
    (h : GeometricHom R a b) :
    geometricComp R (geometricPair R f g) h =
      geometricPair R (geometricComp R f h) (geometricComp R g h) := by
  apply geometricPair_unique R
  · apply Subtype.ext
    change (h.val ≫ (geometricPair R f g).val) ≫ _ = _
    rw [Category.assoc]
    exact congrArg (fun k => h.val ≫ k) (congrArg Subtype.val (geometricPair_first R f g))
  · apply Subtype.ext
    change (h.val ≫ (geometricPair R f g).val) ≫ _ = _
    rw [Category.assoc]
    exact congrArg (fun k => h.val ≫ k) (congrArg Subtype.val (geometricPair_second R f g))

def productIso (a b : Ty) : representable R (.prod a b) ≅ representable R a ⊗ representable R b where
  hom := {
    app U := ↾fun f => (geometricComp R (realize R (first R a b)) f,
      geometricComp R (realize R (second R a b)) f)
    naturality U V h := by
      ext f
      apply Prod.ext <;> apply Subtype.ext <;> exact Category.assoc h.unop.val f.val _ }
  inv := {
    app _ := ↾fun f => geometricPair R f.1 f.2
    naturality U V h := by
      ext ⟨f, g⟩
      exact (pair_comp R f g h.unop).symm }
  hom_inv_id := by
    ext U f
    exact (geometricPair_unique R _ _ f rfl rfl).symm
  inv_hom_id := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro f
    exact Prod.ext (geometricPair_first R f.1 f.2) (geometricPair_second R f.1 f.2)

theorem productIso_pair {a b c : Ty} (f : GeometricHom R a b) (g : GeometricHom R a c) :
    encode R (geometricPair R f g) ≫ (productIso R b c).hom =
      PresheafCompiler.products.pair (encode R f) (encode R g) := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  change (geometricComp R (realize R (first R b c)) (geometricComp R (geometricPair R f g) x),
    geometricComp R (realize R (second R b c)) (geometricComp R (geometricPair R f g) x)) = _
  rw [pair_comp R, geometricPair_first, geometricPair_second]
  rfl

theorem encode_comp_iff {a b c : Ty} (f : GeometricHom R a b) (g : GeometricHom R b c)
    (h : GeometricHom R a c) :
    encode R h = encode R f ≫ encode R g ↔ h = geometricComp R g f := by
  rw [← encode_comp, encode_reflects]

theorem encode_pair_iff {a b c : Ty} (f : GeometricHom R a b) (g : GeometricHom R a c)
    (h : GeometricHom R a (.prod b c)) :
    encode R h ≫ (productIso R b c).hom = PresheafCompiler.products.pair (encode R f) (encode R g) ↔
      h = geometricPair R f g := by
  rw [← productIso_pair, cancel_mono, encode_reflects]

theorem terminal_unique {a : Ty} (f g : GeometricHom R a .unit) : f = g := by
  apply Subtype.ext
  exact AffinePolynomialCompiler.terminal_unique R (baseMap R a) f.val g.val f.property g.property

def terminalIso : representable R .unit ≅ PresheafCompiler.terminal.unit where
  hom := { app _ := ↾fun _ => PUnit.unit }
  inv := {
    app U := ↾fun _ => (geometricTarget R).terminal (a := U.unop.type)
    naturality U V h := by ext x; exact terminal_unique R _ _ }
  hom_inv_id := by ext U f; exact terminal_unique R _ _
  inv_hom_id := by ext U x; rfl

open SquareKit.AmbientCompiler

abbrev object (a : CategoricalCompiler.Ty) (ha : Supported a) : Ambient R :=
  objects PresheafCompiler.terminal PresheafCompiler.products PresheafCompiler.closed (representable R .base) a ha

def endpointIso : (a : Ty) → representable R a ≅ object R (StaticFunction.sourceTy a) (supported_firstOrder a)
  | .base => Iso.refl _
  | .unit => terminalIso R
  | .prod a b => productIso R a b ≪≫ tensorIso (endpointIso a) (endpointIso b)

def primitive : {a b : CategoricalCompiler.Ty} → {ha : Supported a} → {hb : Supported b} →
    StaticFunction.SourcePrim (AffinePolynomialCompiler.Prim R) a b → (object R a ha ⟶ object R b hb)
  | _, _, _, _, .op (a := a) (b := b) p =>
    (endpointIso R a).inv ≫ encode R (realize R (AffinePolynomialCompiler.primitive R p)) ≫ (endpointIso R b).hom

def model : AmbientCompiler.Model (PresheafCompiler.ops (Space R))
    (StaticFunction.SourcePrim (AffinePolynomialCompiler.Prim R)) :=
  AmbientCompiler.closed PresheafCompiler.terminal PresheafCompiler.products PresheafCompiler.closed
    (representable R .base) (primitive R)

def compiledSource (e : StaticFunction.Expr (AffinePolynomialCompiler.Prim R) Γ a) :
    object R (CategoricalCompiler.context (StaticFunction.sourceCtx Γ)) (supported_context (supported_sourceCtx Γ)) ⟶
      object R (StaticFunction.sourceTy a) (supported_firstOrder a) :=
  AmbientCompiler.compile (model R) (supported_sourceCtx Γ) (supported_firstOrder a) (admitted_source e)

theorem compiledSource_residual (e : StaticFunction.Expr (AffinePolynomialCompiler.Prim R) Γ a) :
    compiledSource R e = AmbientCompiler.compile (model R) (supported_sourceCtx Γ) (supported_firstOrder a)
      (admitted_embed e.residual) := by
  unfold compiledSource model
  rw [← interpret_compile (primitive R) PresheafCompiler.terminal_laws
    PresheafCompiler.product_laws PresheafCompiler.closed_laws]
  rw [interpret_source_residual (primitive R) PresheafCompiler.terminal_laws
    PresheafCompiler.product_laws PresheafCompiler.closed_laws]
  exact interpret_compile (primitive R) PresheafCompiler.terminal_laws
    PresheafCompiler.product_laws PresheafCompiler.closed_laws _ _ _

def ambientMap : RawMap (FirstOrderCategory.ops (geometricTarget R)) (PresheafCompiler.ops (Space R)) where
  obj a := object R (StaticFunction.sourceTy a) (supported_firstOrder a)
  map {a b} f := (endpointIso R a).inv ≫ encode R f ≫ (endpointIso R b).hom

theorem ambientMap_laws : MapLaws (ambientMap R) (equality _) (equality _) where
  congr h := by cases h; rfl
  ident := by
    intro a
    change (endpointIso R _).inv ≫ encode R (geometricIdentity R _) ≫ (endpointIso R _).hom = 𝟙 _
    have e (a : Ty) : encode R (geometricIdentity R a) = 𝟙 (representable R a) := yoneda.map_id _
    simp only [e, Category.id_comp, Iso.inv_hom_id]
  comp g f := by
    change (endpointIso R _).inv ≫ encode R (geometricComp R g f) ≫ (endpointIso R _).hom = _
    rw [encode_comp]
    simp only [ambientMap, PresheafCompiler.ops, ofCategory, Category.assoc, Iso.hom_inv_id_assoc]

def firstOrderModel : FirstOrderNaturality.Model (PresheafCompiler.ops (Space R)) (Prim R) (ambientMap R).obj where
  terminal := PresheafCompiler.terminal.terminal
  fst := PresheafCompiler.products.fst
  snd := PresheafCompiler.products.snd
  pair := PresheafCompiler.products.pair
  primitive p := primitive R (.op p)

theorem firstOrder_preserves : FirstOrderNaturality.Preserves (ambientMap R) (equality _)
    (FirstOrderNaturality.ofTarget (geometricTarget R)) (firstOrderModel R) where
  terminal := by
    intro a
    dsimp [equality, PresheafCompiler.ops, ofCategory]
    ext U x
    change (_ : PUnit) = _
    exact Subsingleton.elim _ _
  fst := by
    intro a b
    dsimp [equality, PresheafCompiler.ops, ofCategory]
    apply (cancel_epi (endpointIso R _).hom).mp
    simp only [ambientMap, FirstOrderNaturality.ofTarget, geometricTarget, firstOrderModel,
      Iso.hom_inv_id_assoc]
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  snd := by
    intro a b
    dsimp [equality, PresheafCompiler.ops, ofCategory]
    apply (cancel_epi (endpointIso R _).hom).mp
    simp only [ambientMap, FirstOrderNaturality.ofTarget, geometricTarget, firstOrderModel,
      Iso.hom_inv_id_assoc]
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  pair f g := by
    dsimp [equality, PresheafCompiler.ops, ofCategory]
    apply (cancel_epi (endpointIso R _).hom).mp
    simp only [ambientMap, FirstOrderNaturality.ofTarget, geometricTarget, firstOrderModel,
      Iso.hom_inv_id_assoc]
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    change ((endpointIso R _).hom.app U (geometricComp R (realize R (first R _ _))
        (geometricComp R (geometricPair R f g) x)),
      (endpointIso R _).hom.app U (geometricComp R (realize R (second R _ _))
        (geometricComp R (geometricPair R f g) x))) = _
    rw [pair_comp R, geometricPair_first, geometricPair_second]
    dsimp [PresheafCompiler.products]
    simp only [Iso.hom_inv_id_app_apply]
    rfl
  primitive p := rfl

theorem compile_firstOrder (t : Term (Prim R) Γ a) :
    (ambientMap R).map (FirstOrderCompiler.compile (geometricTarget R) t) =
      FirstOrderNaturality.compile (firstOrderModel R) t := by
  have h := FirstOrderNaturality.naturality (ambientMap_laws R) (equality_congr _)
    ⟨by intros; subst_vars; rfl⟩ (firstOrder_preserves R) t
  change (ambientMap R).map (FirstOrderNaturality.compile (FirstOrderNaturality.ofTarget (geometricTarget R)) t) =
    FirstOrderNaturality.compile (firstOrderModel R) t at h
  rw [FirstOrderNaturality.compile_ofTarget] at h
  exact h

def contextIso : (Γ : Ctx) → (ambientMap R).obj (FirstOrderCompiler.context Γ) ≅
    object R (CategoricalCompiler.context (StaticFunction.sourceCtx Γ)) (supported_context (supported_sourceCtx Γ))
  | [] => Iso.refl _
  | _a :: Γ => tensorIso (contextIso Γ) (Iso.refl _)

theorem compileVar_embed (v : Var Γ a) :
    (contextIso R Γ).hom ≫ AmbientCompiler.compileVar (model R) (supported_sourceCtx Γ)
      (supported_firstOrder a) (StaticFunction.sourceVar v) =
    FirstOrderNaturality.compileVar (firstOrderModel R) v := by
  induction v with
  | here =>
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  | there v ih =>
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun k => k.app U x.1) ih

theorem compile_embed (t : Term (Prim R) Γ a) :
    (contextIso R Γ).hom ≫ AmbientCompiler.compile (model R) (supported_sourceCtx Γ)
      (supported_firstOrder a) (admitted_embed t) =
    FirstOrderNaturality.compile (firstOrderModel R) t := by
  induction t with
  | var v => exact compileVar_embed R v
  | unit =>
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  | pair t u it iu =>
    exact (AmbientCompiler.pair_comp PresheafCompiler.product_laws _ _ _).trans
      (congrArg₂ PresheafCompiler.products.pair it iu)
  | fst t it =>
    change (contextIso R _).hom ≫ AmbientCompiler.compile (model R) _ _ (admitted_embed t) ≫ PresheafCompiler.products.fst = _
    rw [← Category.assoc, it]
    rfl
  | snd t it =>
    change (contextIso R _).hom ≫ AmbientCompiler.compile (model R) _ _ (admitted_embed t) ≫ PresheafCompiler.products.snd = _
    rw [← Category.assoc, it]
    rfl
  | @letE Γ a b t u it iu =>
    let z := FirstOrderNaturality.compile (firstOrderModel R) t
    have he : PresheafCompiler.products.pair (contextIso R Γ).hom z =
        PresheafCompiler.products.pair (𝟙 _) z ≫ (contextIso R (a :: Γ)).hom := by
      apply NatTrans.ext
      funext U
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    change (contextIso R Γ).hom ≫ PresheafCompiler.products.pair (𝟙 _)
      (AmbientCompiler.compile (model R) _ _ (admitted_embed t)) ≫
      AmbientCompiler.compile (model R) _ _ (admitted_embed u) = _
    rw [← Category.assoc, AmbientCompiler.pair_comp PresheafCompiler.product_laws, Category.comp_id, it, he, Category.assoc, iu]
    rfl
  | prim p t it =>
    change (contextIso R _).hom ≫ AmbientCompiler.compile (model R) _ _ (admitted_embed t) ≫ primitive R (.op p) = _
    rw [← Category.assoc, it]
    rfl

/-- The geometric endpoint arrow, without representing any function intermediate. -/
def sourceArrow (e : StaticFunction.Expr (Prim R) Γ a) :
    representable R (FirstOrderCompiler.context Γ) ⟶ representable R a :=
  (endpointIso R _).hom ≫ (contextIso R Γ).hom ≫ compiledSource R e ≫ (endpointIso R a).inv

theorem sourceArrow_spec (e : StaticFunction.Expr (Prim R) Γ a) :
    sourceArrow R e = encode R (FirstOrderCompiler.compile (geometricTarget R) e.residual) := by
  unfold sourceArrow
  rw [compiledSource_residual, ← Category.assoc (contextIso R Γ).hom, compile_embed, ← compile_firstOrder]
  simp only [ambientMap, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

theorem recover_source (e : StaticFunction.Expr (Prim R) Γ a) :
    decode R (sourceArrow R e) = FirstOrderCompiler.compile (geometricTarget R) e.residual := by
  rw [sourceArrow_spec, decode_encode]

/-- #741 uses argument-first products; compilation uses environment-first products. -/
def swappedUnitBody {x b : Ty} (f : Code R (.prod .unit x) b) :
    object R (StaticFunction.sourceTy x) (supported_firstOrder x) ⊗ PresheafCompiler.terminal.unit ⟶
      object R (StaticFunction.sourceTy b) (supported_firstOrder b) :=
  PresheafCompiler.products.pair PresheafCompiler.products.snd PresheafCompiler.products.fst ≫
    (ambientMap R).map (realize R f)

theorem unit_curry_comparison {x b : Ty} (f : Code R (.prod .unit x) b) :
    PresheafCompiler.closed.curry (swappedUnitBody R f) ≫
      (PresheafCompiler.unitExponentialIso (object R (StaticFunction.sourceTy b) (supported_firstOrder b))).inv =
    (ambientMap R).map (realize R (unitCurryEquiv R x b f)) := by
  have hc := (ambientMap_laws R).comp (realize R (unitCurryEquiv R x b f)) (realize R (second R .unit x))
  change (ambientMap R).map (geometricComp R (realize R (unitCurryEquiv R x b f)) (realize R (second R .unit x))) =
    (ambientMap R).map (realize R (second R .unit x)) ≫ (ambientMap R).map (realize R (unitCurryEquiv R x b f)) at hc
  rw [← realize_comp, unitCurry_beta] at hc
  have hs := (firstOrder_preserves R).snd (a := .unit) (b := x)
  change (ambientMap R).map (realize R (second R .unit x)) = PresheafCompiler.products.snd at hs
  rw [hs] at hc
  unfold swappedUnitBody
  rw [hc]
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro y
  rw [PresheafCompiler.unitExponential_curry]
  rfl

end AffineAmbientCompiler
