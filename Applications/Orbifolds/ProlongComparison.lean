import Applications.Orbifolds.ProlongRegular

/-! Balanced tensor on the original and enlarged parameters. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Orbifolds.ProlongAction
open CategoryTheory Limits SquareKit SmoothOpenSite SheafGroupoid ProlongGroupoid ProlongTensor
open SmoothPresentationSite SheafGroupoid.Bundle
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "Op" => Operations SmoothOpenSite.topology
variable {G K : Op} [G.Laws] [K.Laws] {X Y : Sh}
open ThickBundles BalancedProduct BalancedFactorization Bibundle ThickDescent
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open Bicategory
open Opposite
def identification (G : Op) [G.Laws] (X : Sh) :
    realize G X ≅ (comparison G X).inverse :=
  Cat.Hom.toNatIso ((PseudofunctorCoherence.evaluation (ThickBundles.bundles G)
    (thin G) (.mk (op X))).mapIso (unique G))

variable (B : Bibundle G K)

def comparisonIso (X : Sh) :
    bundles G X ⋙ tensorComponent (bibundle B) ≅ tensorComponent B ⋙ bundles K X :=
  NatIso.ofComponents (fun V => tensorIso V B) (by
    intro V W f
    have e := tensor_natural f (𝟙 B)
    rw [show onBridge (𝟙 B) = 𝟙 (bibundle B) from rfl] at e
    rw [TensorMaps.map_right_ident,TensorMaps.map_right_ident] at e
    exact e)

def realizedTensor (X : Sh) :
    realize G X ⋙ tensorComponent (bibundle B) ≅ tensorComponent B ⋙ realize K X :=
  Functor.isoWhiskerLeft (bundles G (thick X)) (tensorBaseChange (bibundle B) (generic X)) ≪≫
    Functor.isoWhiskerRight (comparisonIso B (thick X)) (Bundle.restriction (generic X))

def throughInverse (X : Sh) :
    (comparison G X).inverse ⋙ tensorComponent (bibundle B) ≅
      tensorComponent B ⋙ (comparison K X).inverse :=
  Functor.isoWhiskerRight (identification G X).symm _ ≪≫ realizedTensor B X ≪≫
    Functor.isoWhiskerLeft _ (identification K X)

/-- Evaluate the chosen stack modification itself so that the component
comparison agrees with the stack comparison in `at_parameter`. -/
def stackUnit (G : Op) [G.Laws] (X : Sh) :
    𝟭 (Principal (prolonged G) X) ≅
      (comparison G X).functor ⋙ (comparison G X).inverse :=
  Cat.Hom.toNatIso ((PseudofunctorCoherence.evaluation (thin G)
    (thin G) (.mk (op X))).mapIso (recoverThin G).symm)

def represents (X : Sh) : tensorComponent (X := X) (bibundle B) ≅ transport B X :=
  Functor.isoWhiskerRight (stackUnit G X) (tensorComponent (bibundle B)) ≪≫
    Functor.isoWhiskerLeft (comparison G X).functor (throughInverse B X)

theorem bridge_square {B C : Bibundle G K} (g : B ⟶ C) (P : Principal G X) :
    (TensorMaps.tensorNatTrans (onBridge g)).app (principal P) ≫ (comparisonIso C X).hom.app P =
    (comparisonIso B X).hom.app P ≫ (bundles K X).map ((TensorMaps.tensorNatTrans g).app P) :=
  tensor_natural (𝟙 P) g

theorem realized_square {B C : Bibundle G K} (g : B ⟶ C) (V : Principal G (thick X)) :
    (TensorMaps.tensorNatTrans (onBridge g)).app ((realize G X).obj V) ≫
      (realizedTensor C X).hom.app V =
    (realizedTensor B X).hom.app V ≫ (realize K X).map ((TensorMaps.tensorNatTrans g).app V) := by
  let r := generic X
  let a := (tensorBaseChange (bibundle B) r).hom.app (principal V)
  let b := (tensorBaseChange (bibundle C) r).hom.app (principal V)
  have e : (TensorMaps.tensorNatTrans (onBridge g)).app ((realize G X).obj V) ≫ b =
      a ≫ (Bundle.restriction r).map ((TensorMaps.tensorNatTrans (onBridge g)).app (principal V)) :=
    TensorMaps.map_baseChange (Bundle.Map.ident (principal V)) (onBridge g) r
  change _ ≫ b ≫ (Bundle.restriction r).map ((comparisonIso C _).hom.app V) =
    (a ≫ (Bundle.restriction r).map ((comparisonIso B _).hom.app V)) ≫
      (Bundle.restriction r).map ((bundles K _).map _)
  rw [← Category.assoc,e,Category.assoc,Category.assoc,← Functor.map_comp,← Functor.map_comp,bridge_square]

theorem inverse_square {B C : Bibundle G K} (g : B ⟶ C) (V : Principal G (thick X)) :
    (TensorMaps.tensorNatTrans (onBridge g)).app ((comparison G X).inverse.obj V) ≫
      (throughInverse C X).hom.app V =
    (throughInverse B X).hom.app V ≫
      (comparison K X).inverse.map ((TensorMaps.tensorNatTrans g).app V) := by
  change _ ≫ (tensorComponent (bibundle C)).map ((identification G X).inv.app V) ≫
    (realizedTensor C X).hom.app V ≫ (identification K X).hom.app _ =
    (_ ≫ (realizedTensor B X).hom.app V ≫ (identification K X).hom.app _) ≫ _
  rw [← Category.assoc,← NatTrans.naturality,Category.assoc,
    ← Category.assoc _ ((realizedTensor C X).hom.app V),realized_square,
    Category.assoc,Category.assoc,Category.assoc,NatTrans.naturality]
  rfl

theorem represents_map {B C : Bibundle G K} (g : B ⟶ C) (P : Principal (prolonged G) X) :
    (TensorMaps.tensorNatTrans (onBridge g)).app P ≫ (represents C X).hom.app P =
      (represents B X).hom.app P ≫ (transportMap g X).app P := by
  let V := (comparison G X).functor.obj P
  change _ ≫ (tensorComponent (bibundle C)).map ((stackUnit G X).hom.app P) ≫
    (throughInverse C X).hom.app V =
    ((tensorComponent (bibundle B)).map ((stackUnit G X).hom.app P) ≫
      (throughInverse B X).hom.app V) ≫ _
  rw [← Category.assoc, ← NatTrans.naturality,Category.assoc,Category.assoc]
  exact congrArg (_ ≫ ·) (inverse_square g V)

theorem reindex_tensor (r : Y ⟶ X) (P : Principal G X) :
    (tensorBaseChange (bibundle B) (ProlongTensor.map r)).hom.app (principal P) ≫
        (Bundle.restriction (ProlongTensor.map r)).map (compareTensor P B) =
      compareTensor (reindex P r) B ≫ onMap ((tensorBaseChange B r).hom.app P) := by
  apply tensor_bundle_map_ext
  intro y m p k q
  change (comparisonFamily P B).app _ ((baseChangeFamily (principal P) (bibundle B).right
    (bibundle B).left (ProlongTensor.map r)).app _ _) =
      (baseChangeFamily P B.right B.left r).app _ ((comparisonFamily (reindex P r) B).app _ _)
  let x := (ProlongTensor.map r).hom.mapElements.obj y
  have e := baseChangeFamily_tensorPoint (principal P) (bibundle B).right (bibundle B).left
    (ProlongTensor.map r) y m p k q
  have d := baseChangeFamily_tensorPoint P B.right B.left r ((liftElements Y).obj y) (up m) p (up k) q
  exact ((congrArg ((comparisonFamily P B).app (point _ _ x k)) e).trans
    (on_pair P B x m p k q)).trans ((congrArg
      ((baseChangeFamily P B.right B.left r).app (point _ _ ((liftElements Y).obj y) (up k)))
      (on_pair (reindex P r) B y m p k q)).trans d).symm
end Orbifolds.ProlongAction
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Orbifolds.ProlongAction
open CategoryTheory Limits SquareKit SmoothOpenSite SheafGroupoid ProlongGroupoid ProlongTensor
open SmoothPresentationSite SheafGroupoid.Bundle
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "Op" => Operations SmoothOpenSite.topology
variable {G K : Op} [G.Laws] [K.Laws] {X Y : Sh}
open ThickBundles BalancedProduct BalancedFactorization Bibundle ThickDescent
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open Bicategory
open Opposite

variable (B : Bibundle G K) {Z : Sh}

def enlarged : ThickBundles.bundles G ⟶ ThickBundles.bundles K where
  app X := (tensorComponent B (X := thick X.as.unop)).toCatHom
  naturality r := Cat.Hom.isoMk (tensorBaseChange B (expand r.as.unop))
  naturality_naturality := by
    intro X Y f g h
    obtain rfl := LocallyDiscrete.eq_of_hom h
    have hh : h = 𝟙 f := Subsingleton.elim _ _
    subst h
    simp only [PrelaxFunctor.map₂_id]
    apply Cat.Hom₂.ext
    ext T
    simp
  naturality_id U := (tensorTransformation B).naturality_id (.mk (thickening.op.obj U.as))
  naturality_comp f g := (tensorTransformation B).naturality_comp
    (thickening.op.map f.as).toLoc (thickening.op.map g.as).toLoc

def shift (G : Op) [G.Laws] (r : Y ⟶ X) (V : Principal G (thick X)) :
    (realize G Y).obj (reindex V (expand r)) ≅ reindex ((realize G X).obj V) r :=
  eqToIso (congrArg (fun F => F.obj V) (base_equal r))

theorem bc_comp (V : Principal G X) (r : Y ⟶ X) (s : Z ⟶ Y) :
    (tensorBaseChange B (s ≫ r)).hom.app V =
      (tensorBaseChange B s).hom.app (reindex V r) ≫
        (Bundle.restriction s).map ((tensorBaseChange B r).hom.app V) :=
  tensorBaseChange_comp B V r s

def reassign (V : Principal G X) {r s : Y ⟶ X} (e : r = s) :
    reindex V r ≅ reindex V s :=
  eqToIso (congrArg (reindex V) e)

theorem bc_transport (V : Principal G X) {r s : Y ⟶ X} (e : r = s) :
    (tensorComponent B).map (reassign V e).hom ≫ (tensorBaseChange B s).hom.app V =
    (tensorBaseChange B r).hom.app V ≫ (reassign ((tensorComponent B).obj V) e).hom := by
  subst s
  simp [reassign]
  exact (Category.comp_id _).symm

theorem cast_natural {V W : Principal G X} (f : V ⟶ W) {r s : Y ⟶ X} (e : r = s) :
    (reassign V e).hom ≫ (Bundle.restriction s).map f =
      (Bundle.restriction r).map f ≫ (reassign W e).hom := by
  subst s
  simp [reassign]
  exact (Category.comp_id _).symm

private theorem paste {W : Type*} [Category W] {A B C D E F L M N : W}
    {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ D} {d : A ⟶ E} {f : E ⟶ F} {g : F ⟶ D}
    {k : D ⟶ M} {l : F ⟶ L} {m : L ⟶ M} {n : E ⟶ N} {o : N ⟶ L}
    (e : a ≫ b ≫ c = d ≫ f ≫ g) (t : g ≫ k = l ≫ m) (p : f ≫ l = n ≫ o) :
    a ≫ b ≫ c ≫ k = (d ≫ n) ≫ o ≫ m := by
  rw [← Category.assoc b,← Category.assoc a,e,Category.assoc,Category.assoc,t,
    ← Category.assoc f,p,Category.assoc,Category.assoc]

theorem compatible {X' Y' : Sh} (V : Principal G X) (r : Y ⟶ X)
    (i : X' ⟶ T X) (j : Y' ⟶ T Y) (s : Y' ⟶ X') (h : j ≫ ProlongTensor.map r = s ≫ i) :
    (tensorComponent (bibundle B)).map (reassign (principal V) h).hom ≫
      (tensorBaseChange (bibundle B) s).hom.app (reindex (principal V) i) ≫
      (Bundle.restriction s).map
        ((tensorBaseChange (bibundle B) i).hom.app (principal V) ≫
          (Bundle.restriction i).map (compareTensor V B)) =
    ((tensorBaseChange (bibundle B) j).hom.app (reindex (principal V) (ProlongTensor.map r)) ≫
      (Bundle.restriction j).map (compareTensor (reindex V r) B)) ≫
      (Bundle.restriction j).map (onMap ((tensorBaseChange B r).hom.app V)) ≫
      (reassign (principal ((tensorComponent B).obj V)) h).hom := by
  have e := bc_transport (bibundle B) (principal V) h
  rw [bc_comp,bc_comp,Category.assoc] at e
  have d := cast_natural (compareTensor V B) h
  have c := congrArg (Bundle.restriction j).map (reindex_tensor B r V)
  rw [Functor.map_comp,Functor.map_comp] at c
  rw [Functor.map_comp]
  exact paste e d c
theorem realized_base (r : Y ⟶ X) (V : Principal G (thick X)) :
    (tensorComponent (bibundle B)).map (shift G r V).hom ≫
      (tensorBaseChange (bibundle B) r).hom.app ((realize G X).obj V) ≫
      (Bundle.restriction r).map ((realizedTensor B X).hom.app V) =
    (realizedTensor B Y).hom.app (reindex V (expand r)) ≫
      (realize K Y).map ((tensorBaseChange B (expand r)).hom.app V) ≫
      (shift K r ((tensorComponent B).obj V)).hom := by
  exact compatible B V (expand r) (generic X) (generic Y) r (generic_natural r).symm
end Orbifolds.ProlongAction
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Orbifolds.ProlongAction
open CategoryTheory Limits SquareKit SmoothOpenSite SheafGroupoid ProlongGroupoid ProlongTensor
open SmoothPresentationSite SheafGroupoid.Bundle
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "Op" => Operations SmoothOpenSite.topology
variable {G K : Op} [G.Laws] [K.Laws] {X Y : Sh}
open ThickBundles BalancedProduct BalancedFactorization Bibundle ThickDescent
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open Bicategory
open Opposite

section
variable {A B C : Pseudofunctor (LocallyDiscrete Shᵒᵖ) Cat.{0,1}}
theorem on_composite (a : A ⟶ B) (b : B ⟶ C)
    {x y : LocallyDiscrete Shᵒᵖ} (f : x ⟶ y) (P : A.obj x) :
    ((a ≫ b).naturality f).hom.toNatTrans.app P =
      (b.app y).toFunctor.map ((a.naturality f).hom.toNatTrans.app P) ≫
        (b.naturality f).hom.toNatTrans.app ((a.app x).toFunctor.obj P) := by
  simp [Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
    Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans]

theorem rigid_at {a : A ⟶ B} (h : Rigid a) {x y : LocallyDiscrete Shᵒᵖ} (f : x ⟶ y)
    (P : A.obj x)
    (e : (a.app y).toFunctor.obj ((A.map f).toFunctor.obj P) =
      (B.map f).toFunctor.obj ((a.app x).toFunctor.obj P)) :
    (a.naturality f).hom.toNatTrans.app P = eqToHom e := by
  obtain ⟨q,t⟩ := h f
  rw [t,Cat.eqToHom_app]

variable {D : Pseudofunctor (LocallyDiscrete Shᵒᵖ) Cat.{0,1}}
/-- Assemble a modification from the squares on objects. Rigidity of the
opposite sides a and d lets the base-change equation use equality transport. -/
def squareIso (a : A ⟶ B) (b : B ⟶ D) (c : A ⟶ C) (d : C ⟶ D)
    (u : Rigid a) (v : Rigid d)
    (e : ∀ x, (a.app x).toFunctor ⋙ (b.app x).toFunctor ≅
      (c.app x).toFunctor ⋙ (d.app x).toFunctor)
    (h : ∀ {x y} (f : x ⟶ y) (P : A.obj x)
      (l : (a.app y).toFunctor.obj ((A.map f).toFunctor.obj P) =
        (B.map f).toFunctor.obj ((a.app x).toFunctor.obj P))
      (r : (d.app y).toFunctor.obj ((C.map f).toFunctor.obj ((c.app x).toFunctor.obj P)) =
        (D.map f).toFunctor.obj ((d.app x).toFunctor.obj ((c.app x).toFunctor.obj P))),
      (b.app y).toFunctor.map (eqToHom l) ≫
        (b.naturality f).hom.toNatTrans.app ((a.app x).toFunctor.obj P) ≫
        (D.map f).toFunctor.map ((e x).hom.app P) =
      (e y).hom.app ((A.map f).toFunctor.obj P) ≫
        (d.app y).toFunctor.map ((c.naturality f).hom.toNatTrans.app P) ≫ eqToHom r) :
    a ≫ b ≅ c ≫ d :=
  Pseudofunctor.StrongTrans.isoMk (fun x => Cat.Hom.isoMk (e x)) (by
    intro x y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext P
    obtain ⟨l,_⟩ := u f
    obtain ⟨r,_⟩ := v f
    let l' := congrArg (fun Q => Cat.Hom.toFunctor Q |>.obj P) l
    let r' := congrArg (fun Q => Cat.Hom.toFunctor Q |>.obj ((c.app x).toFunctor.obj P)) r
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, on_composite,
      rigid_at u f P l', rigid_at v f _ r', Category.assoc]
    exact (h f P l' r').symm)
end

def realizedStack (B : Bibundle G K) :
    direct G ≫ tensorTransformation (bibundle B) ≅ enlarged B ≫ direct K :=
  squareIso (direct G) (tensorTransformation (bibundle B)) (enlarged B) (direct K)
    (rigid_direct G) (rigid_direct K) (fun x => realizedTensor B x.as.unop)
    (fun f V _ _ => realized_base B f.as.unop V)

def inverseStack (B : Bibundle G K) :
    fromThick G ≫ tensorTransformation (bibundle B) ≅ enlarged B ≫ fromThick K :=
  whiskerRightIso (unique G).symm _ ≪≫ realizedStack B ≪≫ whiskerLeftIso _ (unique K)

def representedStack (B : Bibundle G K) :
    tensorTransformation (bibundle B) ≅ toThick G ≫ enlarged B ≫ fromThick K :=
  (Bicategory.leftUnitor _).symm ≪≫ whiskerRightIso (recoverThin G).symm _ ≪≫
    Bicategory.associator _ _ _ ≪≫ whiskerLeftIso _ (inverseStack B)

theorem at_parameter (B : Bibundle G K) (P : Principal (prolonged G) X) :
    ((representedStack B).hom.as.app (.mk (op X))).toNatTrans.app P =
      (represents B X).hom.app P := by
  let V := (comparison G X).functor.obj P
  let a := (tensorComponent (bibundle B)).map ((stackUnit G X).hom.app P)
  let b := (tensorComponent (bibundle B)).map ((identification G X).inv.app V)
  let c := (realizedTensor B X).hom.app V
  let d := (identification K X).hom.app ((tensorComponent B).obj V)
  change 𝟙 _ ≫ a ≫ 𝟙 _ ≫ b ≫ c ≫ d = a ≫ b ≫ c ≫ d
  rw [Category.id_comp, Category.id_comp]
end Orbifolds.ProlongAction
end
