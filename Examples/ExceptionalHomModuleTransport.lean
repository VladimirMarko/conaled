import SquareKit.ExceptionalHomTransport
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! Exceptional-Hom transport for two families of rational modules. The tensor
is the native module tensor, and the exceptional image is a binary direct sum. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.TwoSquare
namespace Examples.ExceptionalHomModuleTransport
open ExceptionalInternalHom
abbrev Modules := ModuleCat ℚ
abbrev Families := Bool → Modules

def pull : Modules ⥤ Families where
  obj B _ := B
  map h _ := h

def pair : Families ⥤ Modules where
  obj A := ModuleCat.of ℚ (A false × A true)
  map h := ModuleCat.ofHom ((h false).hom.prodMap (h true).hom)

def ordinary : pull ⊣ pair := Adjunction.mkOfHomEquiv {
  homEquiv B A := {
    toFun h := ModuleCat.ofHom ((h false).hom.prod (h true).hom)
    invFun k b := match b with
      | false => ModuleCat.ofHom ((LinearMap.fst ℚ (A false) (A true)).comp k.hom)
      | true => ModuleCat.ofHom ((LinearMap.snd ℚ (A false) (A true)).comp k.hom)
    left_inv h := by funext b; cases b <;> rfl
    right_inv k := by rfl }
  homEquiv_naturality_left_symm _ _ := by funext b; cases b <;> rfl
  homEquiv_naturality_right _ _ := rfl }

def exceptional : pair ⊣ pull := Adjunction.mkOfHomEquiv {
  homEquiv A B := {
    toFun h b := match b with
      | false => ModuleCat.ofHom (h.hom.comp (LinearMap.inl ℚ (A false) (A true)))
      | true => ModuleCat.ofHom (h.hom.comp (LinearMap.inr ℚ (A false) (A true)))
    invFun k := ModuleCat.ofHom ((k false).hom.coprod (k true).hom)
    left_inv h := by
      apply ModuleCat.hom_ext
      exact LinearMap.coprod_comp_inl_inr
        (show (A false × A true) →ₗ[ℚ] B from h.hom)
    right_inv k := by
      funext b
      cases b
      · apply ModuleCat.hom_ext
        exact LinearMap.coprod_inl (k false).hom (k true).hom
      · apply ModuleCat.hom_ext
        exact LinearMap.coprod_inr (k false).hom (k true).hom }
  homEquiv_naturality_left_symm f g := by
    ext x
    rfl
  homEquiv_naturality_right f g := by
    funext b
    cases b <;> rfl }

/-- The native tensor distributes over the actual two-summand image. -/
def pfIso (A : Families) (T : Modules) :
    pair.obj ((tensorRight A).obj (pull.obj T)) ≅ T ⊗ pair.obj A :=
  (TensorProduct.prodRight ℚ ℚ T (A false) (A true)).symm.toModuleIso

/-- Distribution is natural in the test module. -/
def projectionFormula : ProjectionFormula pull pair where
  iso A := (NatIso.ofComponents (fun T => (pfIso A T).symm) (by
    intro X Y f
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x a
    rfl)).symm
  naturality {A A'} a T := by
    apply (cancel_epi (pfIso A T).inv).mp
    apply (cancel_mono (pfIso A' T).inv).mp
    simp only [Iso.symm_hom, Iso.symm_inv,
      NatIso.ofComponents_inv_app, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro t x
    rfl

/-- Swapping summands is a nonidentity interpretation. -/
def swap : Families ⥤ Families where
  obj A b := A (!b)
  map h b := h (!b)

def swapPull : TwoSquare (𝟭 Modules) pull pull swap where
  app _ _ := 𝟙 _

def swapPair : TwoSquare swap pair pair (𝟭 Modules) where
  app A := ModuleCat.ofHom (LinearEquiv.prodComm ℚ (A true) (A false)).toLinearMap

def swapTensor : TensorComparison swap where
  square _ := { app := fun _ _ => 𝟙 _ }
  naturality _ _ := rfl

def targetTensor : TensorComparison (𝟭 Modules) := TensorComparison.identity

/-- Distribution commutes with the actual exchange of the two summands. -/
theorem swap_compatible : Transport.Compatible targetTensor swapTensor swapPull swapPair
    projectionFormula projectionFormula := by
  intro A T
  simp only [Transport.rightSquare, Transport.leftSquare, TwoSquare.vComp_app,
    TwoSquare.whiskerRight_app, swapPull, swapTensor, targetTensor, TensorComparison.identity,
    projectionFormula, Iso.symm_hom, NatIso.ofComponents_inv_app, Iso.symm_inv, Functor.id_obj,
    Functor.id_map]
  change (((tensorRight (swap.obj A) ⋙ pair).map (𝟙 (pull.obj T)) ≫
    pair.map (𝟙 ((tensorRight (swap.obj A)).obj (pull.obj T)))) ≫
    swapPair.app ((tensorRight A).obj (pull.obj T))) ≫ (pfIso A T).hom =
      (pfIso (swap.obj A) T).hom ≫ ((T ◁ swapPair.app A) ≫ 𝟙 _)
  rw [(tensorRight (swap.obj A) ⋙ pair).map_id (pull.obj T),
    pair.map_id ((tensorRight (swap.obj A)).obj (pull.obj T))]
  simp only [Category.id_comp, Category.comp_id]
  change swapPair.app ((tensorRight A).obj (pull.obj T)) ≫ (pfIso A T).hom =
    (pfIso (swap.obj A) T).hom ≫ (T ◁ swapPair.app A)
  have hd : (pfIso (swap.obj A) T).inv ≫ swapPair.app ((tensorRight A).obj (pull.obj T)) =
      (T ◁ swapPair.app A) ≫ (pfIso A T).inv := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro t x
    rfl
  apply (pfIso (swap.obj A) T).inv_comp_eq.mp
  calc
    (pfIso (swap.obj A) T).inv ≫
        (swapPair.app ((tensorRight A).obj (pull.obj T)) ≫ (pfIso A T).hom) =
      ((pfIso (swap.obj A) T).inv ≫ swapPair.app ((tensorRight A).obj (pull.obj T))) ≫
        (pfIso A T).hom := (Category.assoc _ _ _).symm
    _ = ((T ◁ swapPair.app A) ≫ (pfIso A T).inv) ≫ (pfIso A T).hom :=
      congrArg (fun f => f ≫ (pfIso A T).hom) hd
    _ = T ◁ swapPair.app A := by
      rw [Category.assoc, (pfIso A T).inv_hom_id]
      exact Category.comp_id _

/-- Exceptional internal Hom for the actual two-summand module image. -/
def homIso (A : Families) := ExceptionalInternalHom.iso ordinary exceptional projectionFormula A

/-- The generic transport theorem acts on the native module internal Hom. -/
theorem swap_transport (A : Families) (B : Modules) :
    (homIso A).hom.app B ≫
      Transport.rightEndpoint ordinary exceptional ordinary exceptional swapTensor swapPull swapPair A B =
      Transport.leftEndpoint targetTensor swapPair A B ≫ (homIso (swap.obj A)).hom.app B :=
  Transport.hom_transport ordinary exceptional ordinary exceptional targetTensor swapTensor
    swapPull swapPair projectionFormula projectionFormula swap_compatible A B

/-- The left comparison precomposes the complete linear map by the summand permutation. -/
theorem left_apply (A : Families) (B : Modules) (h : pair.obj A ⟶ B) :
    (Transport.leftEndpoint targetTensor swapPair A B).hom h = swapPair.app A ≫ h := by
  rfl

private theorem delta_apply (B : Modules) (b : Bool) :
    ((mateEquiv exceptional exceptional swapPair).app B) b = 𝟙 B := by
  cases b
  · exact ModuleCat.hom_ext (LinearMap.ext (fun x => zero_add (show B from x)))
  · exact ModuleCat.hom_ext (LinearMap.ext (fun x => add_zero (show B from x)))

/-- The right comparison exchanges the two full linear maps. -/
theorem right_apply (A : Families) (B : Modules)
    (h : ((ihom (A false)).obj B) × ((ihom (A true)).obj B)) :
    (Transport.rightEndpoint ordinary exceptional ordinary exceptional swapTensor swapPull swapPair A B).hom h =
      (h.2, h.1) := by
  have hd : (mateEquiv exceptional exceptional swapPair).app B = 𝟙 (pull.obj B) := by
    funext b
    exact delta_apply B b
  unfold Transport.rightEndpoint
  rw [hd]
  rfl

/-- Both restrictions of every linear map transport through the generic theorem. -/
theorem swap_hom (A : Families) (B : Modules) (h : pair.obj A ⟶ B) :
    ((homIso (swap.obj A)).hom.app B).hom (swapPair.app A ≫ h) =
      (((homIso A).hom.app B).hom h).swap := by
  have e := congrArg (fun f => f.hom h) (swap_transport A B)
  change (Transport.rightEndpoint ordinary exceptional ordinary exceptional swapTensor swapPull swapPair A B).hom
    (((homIso A).hom.app B).hom h) =
    ((homIso (swap.obj A)).hom.app B).hom (swapPair.app A ≫ h) at e
  exact e.symm.trans (right_apply A B (((homIso A).hom.app B).hom h))

/-- The local generic H map restricts a linear map to its first summand. -/
theorem hom_first (A : Families) (B : Modules) (h : pair.obj A ⟶ B) (x : A false) :
    ((((homIso A).hom.app B).hom h).1).hom x = h.hom (x, 0) := by
  have e := hom_eq_chain ordinary exceptional projectionFormula A B
    ((ihom (pair.obj A)).obj B) (𝟙 _)
  simp only [Category.id_comp] at e
  change ((((ExceptionalInternalHom.iso ordinary exceptional projectionFormula A).hom.app B).hom h).1).hom x = _
  rw [e]
  rfl

/-- The second summand is retained independently. -/
theorem hom_second (A : Families) (B : Modules) (h : pair.obj A ⟶ B) (x : A true) :
    ((((homIso A).hom.app B).hom h).2).hom x = h.hom (0, x) := by
  have e := hom_eq_chain ordinary exceptional projectionFormula A B
    ((ihom (pair.obj A)).obj B) (𝟙 _)
  simp only [Category.id_comp] at e
  change ((((ExceptionalInternalHom.iso ordinary exceptional projectionFormula A).hom.app B).hom h).2).hom x = _
  rw [e]
  rfl

/-- Two distinct scalar coefficients provide observable nontrivial linear maps. -/
def coefficient : Families := fun _ => ModuleCat.of ℚ ℚ

def observe : pair.obj coefficient ⟶ ModuleCat.of ℚ ℚ :=
  ModuleCat.ofHom ((2 • LinearMap.id : ℚ →ₗ[ℚ] ℚ).coprod (3 • LinearMap.id))

/-- Swapping the whole map exchanges its 2 and 3 restrictions. -/
theorem swapped_restrictions :
    (((homIso (swap.obj coefficient)).hom.app (ModuleCat.of ℚ ℚ)).hom
      (swapPair.app coefficient ≫ observe)) =
    (((homIso coefficient).hom.app (ModuleCat.of ℚ ℚ)).hom observe).swap :=
  swap_hom coefficient (ModuleCat.of ℚ ℚ) observe

example (x : ℚ) :
    ((((homIso (swap.obj coefficient)).hom.app (ModuleCat.of ℚ ℚ)).hom
      (swapPair.app coefficient ≫ observe)).1).hom x = 3 * x := by
  rw [swapped_restrictions]
  change ((((homIso coefficient).hom.app (ModuleCat.of ℚ ℚ)).hom observe).2).hom x = _
  exact (hom_second coefficient (ModuleCat.of ℚ ℚ) observe x).trans (by
    change 2 * 0 + 3 * x = 3 * x
    simp)

example (x : ℚ) :
    ((((homIso (swap.obj coefficient)).hom.app (ModuleCat.of ℚ ℚ)).hom
      (swapPair.app coefficient ≫ observe)).2).hom x = 2 * x := by
  rw [swapped_restrictions]
  change ((((homIso coefficient).hom.app (ModuleCat.of ℚ ℚ)).hom observe).1).hom x = _
  exact (hom_first coefficient (ModuleCat.of ℚ ℚ) observe x).trans (by
    change 2 * x + 3 * 0 = 2 * x
    simp)

/-- The tensor unit is not terminal: zero and identity remain distinct. -/
theorem tensor_unit_not_terminal : ¬ Nonempty (Limits.IsTerminal (𝟙_ Modules)) := by
  rintro ⟨h⟩
  have e : (𝟙 (𝟙_ Modules)) = (0 : (𝟙_ Modules) ⟶ (𝟙_ Modules)) := h.hom_ext _ _
  have he := congrArg (fun f => f.hom (1 : ℚ)) e
  exact (one_ne_zero : (1 : ℚ) ≠ 0) he

end Examples.ExceptionalHomModuleTransport
