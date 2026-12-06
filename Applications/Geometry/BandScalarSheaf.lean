import Applications.Geometry.BandSpace
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # Pointed scalar sheaves

The carrier has zero and a scalar action, but no chosen unit or internal
multiplication. Morphisms include every pointed equivariant natural map.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TopologicalSpace Opposite
open Applications.Matroid.Coefficients
open PointedMonoidAlgebra
universe u v w

namespace BandScalarSheaf

/-- Maps of the regular pointed scalar action. -/
structure RegularMap (B : Type v) [CommMonoidWithZero B] where
  toFun : B → B
  map_zero : toFun 0 = 0
  map_smul : ∀ a x, toFun (a * x) = a * toFun x

namespace RegularMap
variable {B : Type v} [CommMonoidWithZero B]

def mul (a : B) : RegularMap B where
  toFun x := x * a
  map_zero := zero_mul a
  map_smul a x := mul_assoc a x _

theorem apply_eq (f : RegularMap B) (x : B) : f.toFun x = x * f.toFun 1 := by
  simpa using f.map_smul x 1

theorem existsUnique_multiplier (f : RegularMap B) :
    ∃! a, ∀ x, f.toFun x = x * a := by
  refine ⟨f.toFun 1, apply_eq f, ?_⟩
  intro a ha
  simpa using (ha 1).symm

theorem bijective_iff (f : RegularMap B) :
    Function.Bijective f.toFun ↔ IsUnit (f.toFun 1) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h.2 1
    exact isUnit_iff_exists_inv.mpr ⟨a, by rw [mul_comm, ← apply_eq f]; exact ha⟩
  · rintro ⟨a, ha⟩
    have hf : f.toFun = fun x => x * (a : B) := by funext x; rw [apply_eq, ha]
    rw [hf]
    constructor
    · intro x y h
      have := congrArg (fun z => z * (↑a⁻¹ : B)) h
      simpa [mul_assoc] using this
    · intro y
      exact ⟨y * ↑a⁻¹, by simp [mul_assoc]⟩

theorem map_null [NullRelation B] [Band B] (f : RegularMap B)
    {s : Multiset B} (h : IsNull s) : IsNull (s.map f.toFun) := by
  have hf : f.toFun = fun x => f.toFun 1 * x := by
    funext x
    rw [apply_eq, mul_comm]
  rw [hf]
  exact Band.scale _ h

end RegularMap

theorem unit_null_iff {B : Type v} [CommMonoidWithZero B] [NullRelation B] [Band B]
    (a : Bˣ) (s : Multiset B) :
    IsNull (s.map (fun x => (a : B) * x)) ↔ IsNull s := by
  constructor
  · intro h
    have h' := Band.scale (↑a⁻¹ : B) h
    simpa [Multiset.map_map, Function.comp_def, ← mul_assoc] using h'
  · exact Band.scale _

theorem equiv_null_iff {B : Type v} [CommMonoidWithZero B] [NullRelation B] [Band B]
    (e : B ≃ B) (he : ∀ a x, e (a * x) = a * e x) (s : Multiset B) :
    IsNull (s.map e) ↔ IsNull s := by
  let f : RegularMap B := ⟨e, by simpa using he 0 1, he⟩
  obtain ⟨a, ha⟩ := (RegularMap.bijective_iff f).mp e.bijective
  have hh : (e : B → B) = fun x => (a : B) * x := by
    funext x
    calc e x = x * e 1 := RegularMap.apply_eq f x
         _ = (a : B) * x := by change x * f.toFun 1 = _; rw [← ha, mul_comm]
  rw [hh]
  exact unit_null_iff a s

variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{v} X)

/-- Pointed sheaves acted on by the scalar sheaf. Scalar and carrier universes
are independent of the universe of the space. -/
structure Action where
  sheaf : TopCat.Sheaf (Type w) X
  zero (U : Opens X) : sheaf.1.obj (op U)
  smul (U : Opens X) : O.1.obj (op U) → sheaf.1.obj (op U) → sheaf.1.obj (op U)
  one_smul (U) (x) : smul U 1 x = x
  mul_smul (U) (a b) (x) : smul U (a * b) x = smul U a (smul U b x)
  zero_smul (U) (x) : smul U 0 x = zero U
  smul_zero (U) (a) : smul U a (zero U) = zero U
  restrict_zero {U V : Opens X} (i : U ⟶ V) :
    sheaf.1.map i.op (zero V) = zero U
  restrict_smul {U V : Opens X} (i : U ⟶ V) (a) (x) :
    sheaf.1.map i.op (smul V a x) = smul U (O.1.map i.op a) (sheaf.1.map i.op x)

variable {O}
namespace Action

abbrev Sections (L : Action.{u,v,w} O) (U : Opens X) := L.sheaf.1.obj (op U)

def restrict (L : Action O) {U V : Opens X} (h : U ≤ V) :
    L.Sections V → L.Sections U := L.sheaf.1.map (homOfLE h).op

@[simp] theorem restrict_refl (L : Action O) (U : Opens X) (x : L.Sections U) :
    L.restrict le_rfl x = x := by
  exact ConcreteCategory.congr_hom (L.sheaf.1.map_id (op U)) x

theorem restrict_restrict (L : Action O) {U V W : Opens X}
    (h : U ≤ V) (k : V ≤ W) (x : L.Sections W) :
    L.restrict h (L.restrict k x) = L.restrict (h.trans k) x := by
  exact (ConcreteCategory.congr_hom
    (L.sheaf.1.map_comp (homOfLE k).op (homOfLE h).op) x).symm

/-- All pointed scalar-linear maps, with no invertibility condition. -/
structure Hom (L M : Action.{u,v,w} O) where
  hom : L.sheaf.1 ⟶ M.sheaf.1
  map_zero (U) : hom.app (op U) (L.zero U) = M.zero U
  map_smul (U) (a) (x) :
    hom.app (op U) (L.smul U a x) = M.smul U a (hom.app (op U) x)

theorem Hom.naturality {L M : Action O} (f : Hom L M) {U V : Opens X}
    (h : U ≤ V) (x : L.Sections V) :
    f.hom.app (op U) (L.restrict h x) = M.restrict h (f.hom.app (op V) x) :=
  ConcreteCategory.congr_hom (f.hom.naturality (homOfLE h).op) x

@[ext] theorem Hom.ext {L M : Action O} {f g : Hom L M}
    (h : ∀ U x, f.hom.app (op U) x = g.hom.app (op U) x) : f = g := by
  have hh : f.hom = g.hom := by
    ext U x
    exact h U.unop x
  cases f
  cases g
  cases hh
  rfl

def Hom.id (L : Action O) : Hom L L where
  hom := 𝟙 _
  map_zero _ := rfl
  map_smul _ _ _ := rfl

def Hom.comp {L M N : Action O} (g : Hom M N) (f : Hom L M) : Hom L N where
  hom := f.hom ≫ g.hom
  map_zero U := by change g.hom.app _ (f.hom.app _ _) = _; rw [f.map_zero, g.map_zero]
  map_smul U a x := by
    change g.hom.app _ (f.hom.app _ _) = _
    rw [f.map_smul, g.map_smul]
    rfl

def Hom.zero (L M : Action O) : Hom L M where
  hom := {
    app U := TypeCat.ofHom fun _ => M.zero U.unop
    naturality U V i := by ext x; exact (M.restrict_zero i.unop).symm }
  map_zero _ := rfl
  map_smul U a _ := (M.smul_zero U a).symm

instance : Category (Action.{u,v,w} O) where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp g f
  id_comp _ := Hom.ext fun _ _ => rfl
  comp_id _ := Hom.ext fun _ _ => rfl
  assoc _ _ _ := Hom.ext fun _ _ => rfl

/-- Componentwise bijectivity of an independently given linear map supplies
its inverse linear natural map. -/
def isoOfBijective {L M : Action.{u,v,w} O} (f : L ⟶ M)
    (hf : ∀ U, Function.Bijective (f.hom.app (op U))) : L ≅ M := by
  let e (U : Opens X) := Equiv.ofBijective (f.hom.app (op U)) (hf U)
  let g : M ⟶ L := {
    hom := {
      app U := TypeCat.ofHom (e U.unop).symm
      naturality U V i := by
        apply ConcreteCategory.hom_ext
        intro x
        apply (hf V.unop).injective
        change e V.unop ((e V.unop).symm (M.sheaf.1.map i x)) =
          f.hom.app V (L.sheaf.1.map i ((e U.unop).symm x))
        rw [Equiv.apply_symm_apply]
        calc
          _ = M.sheaf.1.map i (e U.unop ((e U.unop).symm x)) := by rw [Equiv.apply_symm_apply]
          _ = _ := (ConcreteCategory.congr_hom (f.hom.naturality i) _).symm }
    map_zero U := by
      apply (e U).injective
      change (e U) ((e U).symm (M.zero U)) = (e U) (L.zero U)
      rw [Equiv.apply_symm_apply]
      exact (f.map_zero U).symm
    map_smul U a x := by
      apply (e U).injective
      change (e U) ((e U).symm (M.smul U a x)) = (e U) (L.smul U a ((e U).symm x))
      rw [Equiv.apply_symm_apply]
      change M.smul U a x = f.hom.app (op U) (L.smul U a ((e U).symm x))
      rw [f.map_smul]
      exact congrArg (M.smul U a) ((e U).apply_symm_apply x).symm }
  exact {
    hom := f
    inv := g
    hom_inv_id := Hom.ext fun U x => (e U).symm_apply_apply x
    inv_hom_id := Hom.ext fun U x => (e U).apply_symm_apply x }

end Action

/-- A frame is a natural scalar equivalence on every subopen, not merely a
bijection of sections on its largest open. -/
structure Frame (L : Action.{u,v,w} O) (U : Opens X) where
  equiv (V : Opens X) (h : V ≤ U) : O.1.obj (op V) ≃ L.Sections V
  map_smul (V) (h : V ≤ U) (a b) :
    equiv V h (a * b) = L.smul V a (equiv V h b)
  naturality {V W : Opens X} (i : V ≤ W) (h : W ≤ U) (a) :
    L.restrict i (equiv W h a) = equiv V (i.trans h) (O.1.map (homOfLE i).op a)

namespace Frame
variable {L : Action.{u,v,w} O} {U : Opens X}

def restrict (e : Frame L U) {V : Opens X} (h : V ≤ U) : Frame L V where
  equiv W k := e.equiv W (k.trans h)
  map_smul W k := e.map_smul W (k.trans h)
  naturality i k := e.naturality i (k.trans h)

/-- A unit section changes a full frame naturally on all subopens. -/
def scale (e : Frame L U) (a : (O.1.obj (op U))ˣ) : Frame L U where
  equiv V h := (Units.mulRight (Units.map (O.1.map (homOfLE h).op).toMonoidWithZeroHom.toMonoidHom a)).trans
    (e.equiv V h)
  map_smul V h b c := by
    change e.equiv V h ((b * c) * O.1.map (homOfLE h).op a) =
      L.smul V b (e.equiv V h (c * O.1.map (homOfLE h).op a))
    rw [mul_assoc, e.map_smul]
  naturality i h b := by
    change L.restrict i (e.equiv _ h (b * O.1.map (homOfLE h).op a)) =
      e.equiv _ _ (O.1.map (homOfLE i).op b * O.1.map (homOfLE (i.trans h)).op a)
    rw [e.naturality, map_mul]
    congr 1
    apply congrArg (fun c => O.1.map (homOfLE i).op b * c)
    exact (congrArg (fun k => k a) (O.1.map_comp (homOfLE h).op (homOfLE i).op)).symm

theorem scale_one (e : Frame L U) (a : (O.1.obj (op U))ˣ) :
    (e.scale a).equiv U le_rfl 1 = e.equiv U le_rfl a := by
  change e.equiv U le_rfl (1 * O.1.map (homOfLE le_rfl).op a) = _
  apply congrArg (e.equiv U le_rfl)
  exact (one_mul _).trans (congrArg (fun k => k a) (O.1.map_id (op U)))

@[simp] theorem map_zero (e : Frame L U) (V : Opens X) (h : V ≤ U) :
    e.equiv V h 0 = L.zero V := by
  simpa only [zero_mul, L.zero_smul] using e.map_smul V h 0 1

@[simp] theorem symm_zero (e : Frame L U) (V : Opens X) (h : V ≤ U) :
    (e.equiv V h).symm (L.zero V) = 0 :=
  (e.equiv V h).symm_apply_eq.mpr (e.map_zero V h).symm

theorem symm_smul (e : Frame L U) (V : Opens X) (h : V ≤ U) (a) (x) :
    (e.equiv V h).symm (L.smul V a x) = a * (e.equiv V h).symm x := by
  apply (e.equiv V h).injective
  simp only [Equiv.apply_symm_apply, e.map_smul]

theorem symm_naturality (e : Frame L U) {V W : Opens X}
    (i : V ≤ W) (h : W ≤ U) (x) :
    (e.equiv V (i.trans h)).symm (L.restrict i x) =
      O.1.map (homOfLE i).op ((e.equiv W h).symm x) := by
  apply (e.equiv V (i.trans h)).injective
  rw [Equiv.apply_symm_apply, ← e.naturality i h, Equiv.apply_symm_apply]

/-- Agreement on a frame generator determines scalar-linear maps on every
subopen, with no local-freeness condition on the target action. -/
theorem hom_apply_eq {M : Action.{u,v,w} O} (e : Frame L U) (f g : L ⟶ M)
    (he : f.hom.app (op U) (e.equiv U le_rfl 1) = g.hom.app (op U) (e.equiv U le_rfl 1))
    {V : Opens X} (h : V ≤ U) (x : L.Sections V) :
    f.hom.app (op V) x = g.hom.app (op V) x := by
  have hn := congrArg (M.restrict h) he
  rw [← f.naturality, ← g.naturality, e.naturality h le_rfl,
    (O.1.map (homOfLE h).op).map_one] at hn
  have hx : x = L.smul V ((e.equiv V h).symm x) (e.equiv V h 1) := by
    rw [← e.map_smul, mul_one, Equiv.apply_symm_apply]
  rw [hx, f.map_smul, g.map_smul, hn]

/-- Coordinate changes are regular scalar maps. -/
def transition (e f : Frame L U) (V : Opens X) (h : V ≤ U) :
    RegularMap (O.1.obj (op V)) where
  toFun a := (e.equiv V h).symm (f.equiv V h a)
  map_zero := by simp only [map_zero]; exact (e.equiv V h).symm_apply_eq.mpr (e.map_zero V h).symm
  map_smul a b := by rw [f.map_smul, e.symm_smul]

theorem transition_isUnit (e f : Frame L U) (V : Opens X) (h : V ≤ U) :
    IsUnit ((transition e f V h).toFun 1) :=
  (RegularMap.bijective_iff _).mp ((e.equiv V h).symm.bijective.comp (f.equiv V h).bijective)

def transitionUnit (e f : Frame L U) (V : Opens X) (h : V ≤ U) : (O.1.obj (op V))ˣ :=
  (transition_isUnit e f V h).unit

theorem transitionUnit_val (e f : Frame L U) (V : Opens X) (h : V ≤ U) :
    (transitionUnit e f V h : O.1.obj (op V)) = (e.equiv V h).symm (f.equiv V h 1) :=
  IsUnit.unit_spec _

theorem coefficient_change (e f : Frame L U) (V : Opens X) (h : V ≤ U)
    (x : L.Sections V) :
    (e.equiv V h).symm x = (transitionUnit e f V h : O.1.obj (op V)) *
      (f.equiv V h).symm x := by
  have hh := RegularMap.apply_eq (transition e f V h) ((f.equiv V h).symm x)
  change (e.equiv V h).symm (f.equiv V h ((f.equiv V h).symm x)) =
    (f.equiv V h).symm x * (e.equiv V h).symm (f.equiv V h 1) at hh
  rw [Equiv.apply_symm_apply] at hh
  rw [transitionUnit_val, mul_comm]
  exact hh

theorem existsUnique_unit (e f : Frame L U) (V : Opens X) (h : V ≤ U) :
    ∃! a : (O.1.obj (op V))ˣ, ∀ b, f.equiv V h b = e.equiv V h (b * a) := by
  obtain ⟨a, ha⟩ := transition_isUnit e f V h
  refine ⟨a, ?_, ?_⟩
  · intro b
    apply (e.equiv V h).symm.injective
    simpa only [Equiv.symm_apply_apply, ha, transition] using RegularMap.apply_eq (transition e f V h) b
  · intro b hb
    apply Units.ext
    have hh := congrArg (e.equiv V h).symm (hb 1)
    have ha' : (a : O.1.obj (op V)) = (e.equiv V h).symm (f.equiv V h 1) := ha
    simpa only [one_mul, Equiv.symm_apply_apply, ha'] using hh.symm

theorem null_iff (e f : Frame L U) (V : Opens X) (h : V ≤ U)
    (s : Multiset (L.Sections V)) :
    IsNull (s.map (e.equiv V h).symm) ↔ IsNull (s.map (f.equiv V h).symm) := by
  let t := (f.equiv V h).trans (e.equiv V h).symm
  have ht : ∀ a b, t (a * b) = a * t b := by
    intro a b
    exact (transition e f V h).map_smul a b
  have hh := equiv_null_iff t ht (s.map (f.equiv V h).symm)
  simpa only [t, Multiset.map_map, Function.comp_def, Equiv.trans_apply,
    Equiv.apply_symm_apply] using hh

end Frame

/-- Express every linear map in two frames as an arbitrary scalar multiplier. -/
def Action.Hom.inFrames {L M : Action.{u,v,w} O} (f : Action.Hom L M)
    {U : Opens X} (e : Frame L U) (d : Frame M U) :
    RegularMap (O.1.obj (op U)) where
  toFun a := (d.equiv U le_rfl).symm (f.hom.app (op U) (e.equiv U le_rfl a))
  map_zero := by
    rw [e.map_zero, f.map_zero]
    exact (d.equiv U le_rfl).symm_apply_eq.mpr (d.map_zero U le_rfl).symm
  map_smul a b := by rw [e.map_smul, f.map_smul, d.symm_smul]

/-- The regular scalar action, in the common universe used by band geometry. -/
def regular {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) : Action O where
  sheaf := (sheafCompose (Opens.grothendieckTopology X)
    (BandCat.toPointed ⋙ forget PointedCommMonCat)).obj O
  zero U := (0 : O.1.obj (op U))
  smul U a x := by
    change O.1.obj (op U) at x ⊢
    exact a * x
  one_smul U x := @one_mul (O.1.obj (op U)) _ x
  mul_smul U a b x := @mul_assoc (O.1.obj (op U)) _ a b x
  zero_smul U x := @zero_mul (O.1.obj (op U)) _ x
  smul_zero U a := @mul_zero (O.1.obj (op U)) _ a
  restrict_zero i := (O.1.map i.op).map_zero
  restrict_smul i a x := (O.1.map i.op).map_mul a x

def regularFrame {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X)
    (U : Opens X) : Frame (regular O) U where
  equiv _ _ := Equiv.refl _
  map_smul _ _ _ _ := rfl
  naturality _ _ _ := rfl

/-- A global section represents a unique scalar-linear map out of the regular
scalar action. No invertibility or nullity hypothesis is required. -/
def Action.fromSection {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
    (L : Action.{u,u,u} O) (s : L.Sections ⊤) : regular O ⟶ L where
  hom := {
    app U := TypeCat.ofHom fun a => L.smul U.unop a (L.restrict le_top s)
    naturality U V i := by
      apply ConcreteCategory.hom_ext
      intro a
      change L.smul V.unop (O.1.map i a) (L.restrict le_top s) =
        L.restrict i.unop.le (L.smul U.unop a (L.restrict le_top s))
      exact (congrArg (L.smul V.unop (O.1.map i a))
        (L.restrict_restrict i.unop.le le_top s).symm).trans
          (L.restrict_smul i.unop a (L.restrict le_top s)).symm }
  map_zero U := L.zero_smul U _
  map_smul U a b := L.mul_smul U a b _

theorem Action.fromSection_one {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
    (L : Action.{u,u,u} O) (s : L.Sections ⊤) :
    (L.fromSection s).hom.app (op ⊤) (1 : O.1.obj (op ⊤)) = s := by
  change L.smul ⊤ 1 (L.restrict le_rfl s) = s
  rw [L.one_smul, L.restrict_refl]

def Action.sectionEquiv {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
    (L : Action.{u,u,u} O) : (regular O ⟶ L) ≃ L.Sections ⊤ where
  toFun a := a.hom.app (op ⊤) (1 : O.1.obj (op ⊤))
  invFun := L.fromSection
  left_inv a := by
    apply Action.Hom.ext
    intro V x
    exact (regularFrame O ⊤).hom_apply_eq _ _ (L.fromSection_one _) le_top x
  right_inv := L.fromSection_one

/-- Native restriction changes the open site to the actual open subspace. -/
def onOpen {Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    (O : TopCat.Sheaf BandCat.{v} X) : TopCat.Sheaf BandCat.{v} Y :=
  ⟨hj.functor.op ⋙ O.1, TopCat.Presheaf.isSheaf_of_isOpenEmbedding hj O.2⟩

/-- The native open restriction has an actual scalar map on inverse-image
opens, obtained from the image/preimage adjunction. -/
def openRestrictionHom {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (O : TopCat.Sheaf BandCat.{v} X) :
    O.1 ⟶ (Opens.map j).op ⋙ (onOpen hj O).1 :=
  Functor.whiskerRight (NatTrans.op hj.isOpenMap.adjunction.counit) O.1

/-- Direct image of a native local scalar action, with ambient scalars acting
through the restriction morphism. This is an ambient presentation of the
local object, not an extension by a presumed global frame. -/
def Action.openDirectImage {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (O : TopCat.Sheaf BandCat.{u} X)
    (L : Action.{u,u,u} (BandScalarSheaf.onOpen hj O)) : Action.{u,u,u} O where
  sheaf := (TopCat.Sheaf.pushforward (Type u) j).obj L.sheaf
  zero U := L.zero ((Opens.map j).obj U)
  smul U a x := L.smul ((Opens.map j).obj U) ((openRestrictionHom hj O).app (op U) a) x
  one_smul U x := by rw [((openRestrictionHom hj O).app (op U)).map_one, L.one_smul]
  mul_smul U a b x := by rw [((openRestrictionHom hj O).app (op U)).map_mul, L.mul_smul]
  zero_smul U x := by rw [((openRestrictionHom hj O).app (op U)).map_zero, L.zero_smul]
  smul_zero U a := L.smul_zero _ _
  restrict_zero i := L.restrict_zero ((Opens.map j).map i)
  restrict_smul i a x := by
    have h := L.restrict_smul ((Opens.map j).map i) ((openRestrictionHom hj O).app _ a) x
    refine h.trans ?_
    apply congrArg (fun c => L.smul _ c _)
    exact congrArg (fun q : O.1.obj _ ⟶ (onOpen hj O).1.obj _ => q a)
      ((openRestrictionHom hj O).naturality i.op).symm

def Action.onOpen {Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    (L : Action.{u,v,w} O) : Action (onOpen hj O) where
  sheaf := ⟨hj.functor.op ⋙ L.sheaf.1,
    TopCat.Presheaf.isSheaf_of_isOpenEmbedding hj L.sheaf.2⟩
  zero U := L.zero (hj.functor.obj U)
  smul U := L.smul (hj.functor.obj U)
  one_smul U := L.one_smul (hj.functor.obj U)
  mul_smul U := L.mul_smul (hj.functor.obj U)
  zero_smul U := L.zero_smul (hj.functor.obj U)
  smul_zero U := L.smul_zero (hj.functor.obj U)
  restrict_zero i := L.restrict_zero (hj.functor.map i)
  restrict_smul i := L.restrict_smul (hj.functor.map i)

def Action.openDirectImageRecoveryMap {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (O : TopCat.Sheaf BandCat.{u} X)
    (L : Action.{u,u,u} (BandScalarSheaf.onOpen hj O)) : (L.openDirectImage hj O).onOpen hj ⟶ L where
  hom := Functor.whiskerRight (NatTrans.op hj.isOpenMap.adjunction.unit) L.sheaf.1
  map_zero U := L.restrict_zero (hj.isOpenMap.adjunction.unit.app U)
  map_smul U a x := by
    have h := L.restrict_smul (hj.isOpenMap.adjunction.unit.app U)
      ((openRestrictionHom hj O).app (op (hj.functor.obj U)) a) x
    refine h.trans ?_
    apply congrArg (fun b => L.smul U b _)
    change (O.1.map (hj.isOpenMap.adjunction.counit.app (hj.functor.obj U)).op ≫
      O.1.map (hj.functor.map (hj.isOpenMap.adjunction.unit.app U)).op) a = a
    rw [← O.1.map_comp]
    have he : (hj.isOpenMap.adjunction.counit.app (hj.functor.obj U)).op ≫
        (hj.functor.map (hj.isOpenMap.adjunction.unit.app U)).op = 𝟙 (op (hj.functor.obj U)) :=
      Subsingleton.elim _ _
    rw [he]
    exact congrArg (fun q : O.1.obj (op (hj.functor.obj U)) ⟶ O.1.obj (op (hj.functor.obj U)) => q a)
      (O.1.map_id _)

/-- Native restriction recovers every local scalar action from its ambient
direct-image presentation, including all its zero and scalar operations. -/
def Action.openDirectImageRecovery {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (O : TopCat.Sheaf BandCat.{u} X)
    (L : Action.{u,u,u} (BandScalarSheaf.onOpen hj O)) : (L.openDirectImage hj O).onOpen hj ≅ L :=
  Action.isoOfBijective (L.openDirectImageRecoveryMap hj O) (by
    intro U
    let e : U ≅ (Opens.map j).obj (hj.functor.obj U) :=
      eqToIso (Opens.map_functor_eq' j hj U).symm
    have he : hj.isOpenMap.adjunction.unit.app U = e.hom := Subsingleton.elim _ _
    change Function.Bijective (L.sheaf.1.map (hj.isOpenMap.adjunction.unit.app U).op)
    rw [he]
    apply (isIso_iff_bijective _).mp
    infer_instance)

def Action.Hom.onOpen {L M : Action.{u,v,w} O} (f : Action.Hom L M)
    {Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j) :
    Action.Hom (L.onOpen hj) (M.onOpen hj) where
  hom := Functor.whiskerLeft hj.functor.op f.hom
  map_zero U := f.map_zero (hj.functor.obj U)
  map_smul U := f.map_smul (hj.functor.obj U)

/-- Native restriction retains every map and its composition. -/
def restrictionFunctor {Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j) :
    Action.{u,v,w} O ⥤ Action (onOpen hj O) where
  obj L := L.onOpen hj
  map f := f.onOpen hj
  map_id _ := Action.Hom.ext fun _ _ => rfl
  map_comp _ _ := Action.Hom.ext fun _ _ => rfl

def Action.Hom.openDirectImage {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (O : TopCat.Sheaf BandCat.{u} X)
    {L M : Action.{u,u,u} (BandScalarSheaf.onOpen hj O)} (a : L ⟶ M) :
    L.openDirectImage hj O ⟶ M.openDirectImage hj O where
  hom := Functor.whiskerLeft (Opens.map j).op a.hom
  map_zero U := a.map_zero ((Opens.map j).obj U)
  map_smul U b x := a.map_smul ((Opens.map j).obj U) ((openRestrictionHom hj O).app (op U) b) x

def openDirectImageFunctor {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (O : TopCat.Sheaf BandCat.{u} X) :
    Action.{u,u,u} (onOpen hj O) ⥤ Action.{u,u,u} O where
  obj L := L.openDirectImage hj O
  map a := Action.Hom.openDirectImage hj O a
  map_id _ := Action.Hom.ext fun _ _ => rfl
  map_comp _ _ := Action.Hom.ext fun _ _ => rfl

/-- Native-open recovery retains every scalar-linear map, rather than only
its isomorphism class or underlying carrier sheaf. -/
def openDirectImageRecoveryNatIso {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (O : TopCat.Sheaf BandCat.{u} X) :
    openDirectImageFunctor hj O ⋙ restrictionFunctor hj ≅ 𝟭 (Action.{u,u,u} (onOpen hj O)) :=
  NatIso.ofComponents (fun L => L.openDirectImageRecovery hj O) (by
    intro L M a
    apply Action.Hom.ext
    intro V x
    exact (a.naturality (hj.isOpenMap.adjunction.unit.app V).le x).symm)

theorem openImagePreEq {Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    (W : Opens X) (hW : W ≤ hj.functor.obj ⊤) :
    hj.functor.obj ((Opens.map j).obj W) = W := by
  apply le_antisymm (hj.isOpenMap.adjunction.counit.app W).le
  intro x hx
  obtain ⟨y, _, rfl⟩ := hW hx
  exact ⟨y, hx, rfl⟩

theorem openPre_le_of_le_image {Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    {W : Opens X} {V : Opens Y} (h : W ≤ hj.functor.obj V) : (Opens.map j).obj W ≤ V := by
  have hh := ((Opens.map j).map (homOfLE h)).le
  rw [Opens.map_functor_eq' j hj V] at hh
  exact hh

/-- Restriction to the inverse image and back is bijective on any ambient
open contained in the image, for arbitrary pointed action sheaves. -/
def Action.openRestrictionEquiv {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (L : Action.{u,v,w} O)
    (W : Opens X) (hW : W ≤ hj.functor.obj ⊤) :
    L.Sections W ≃ L.Sections (hj.functor.obj ((Opens.map j).obj W)) :=
  Equiv.ofBijective (L.sheaf.1.map (hj.isOpenMap.adjunction.counit.app W).op) (by
    let e : hj.functor.obj ((Opens.map j).obj W) ≅ W := eqToIso (openImagePreEq hj W hW)
    have he : hj.isOpenMap.adjunction.counit.app W = e.hom := Subsingleton.elim _ _
    rw [he]
    apply (isIso_iff_bijective _).mp
    infer_instance)

theorem Action.openRestrictionEquiv_naturality {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (L : Action.{u,v,w} O)
    {V W : Opens X} (h : V ≤ W) (hW : W ≤ hj.functor.obj ⊤) (s : L.Sections W) :
    L.openRestrictionEquiv hj V (h.trans hW) (L.restrict h s) =
      L.restrict (hj.functor.map ((Opens.map j).map (homOfLE h))).le
        (L.openRestrictionEquiv hj W hW s) := by
  change L.restrict _ (L.restrict _ s) = L.restrict _ (L.restrict _ s)
  rw [Action.restrict_restrict, Action.restrict_restrict]

/-- The actual restriction map into the ambient presentation of a native
restriction. It is an isomorphism locally on the embedding image. -/
def Action.openUnit {O : TopCat.Sheaf BandCat.{u} X} {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (L : Action.{u,u,u} O) :
    L ⟶ (L.onOpen hj).openDirectImage hj O where
  hom := Functor.whiskerRight (NatTrans.op hj.isOpenMap.adjunction.counit) L.sheaf.1
  map_zero _W := L.restrict_zero _
  map_smul _W a s := L.restrict_smul _ a s

theorem Action.openUnit_bijective {O : TopCat.Sheaf BandCat.{u} X} {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (L : Action.{u,u,u} O)
    (W : Opens X) (hW : W ≤ hj.functor.obj ⊤) :
    Function.Bijective ((L.openUnit hj).hom.app (op W)) :=
  (L.openRestrictionEquiv hj W hW).bijective

def openUnitNatTrans {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (O : TopCat.Sheaf BandCat.{u} X) :
    𝟭 (Action.{u,u,u} O) ⟶ restrictionFunctor hj ⋙ openDirectImageFunctor hj O where
  app L := L.openUnit hj
  naturality L M f := by
    apply Action.Hom.ext
    intro W s
    exact (f.naturality (hj.isOpenMap.adjunction.counit.app W).le s).symm

/-- Native restriction is left adjoint to the ambient direct-image scalar
action. Both triangles are proved on actual section restrictions. -/
def openRestrictionAdjunction {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (O : TopCat.Sheaf BandCat.{u} X) :
    restrictionFunctor hj ⊣ openDirectImageFunctor hj O where
  unit := openUnitNatTrans hj O
  counit := (openDirectImageRecoveryNatIso hj O).hom
  left_triangle_components L := by
    apply Action.Hom.ext
    intro V s
    change L.restrict (hj.functor.map (hj.isOpenMap.adjunction.unit.app V)).le
      (L.restrict (hj.isOpenMap.adjunction.counit.app (hj.functor.obj V)).le s) = s
    rw [Action.restrict_restrict, Action.restrict_refl]
  right_triangle_components N := by
    apply Action.Hom.ext
    intro W s
    change N.restrict (hj.isOpenMap.adjunction.unit.app ((Opens.map j).obj W)).le
      (N.restrict ((Opens.map j).map (hj.isOpenMap.adjunction.counit.app W)).le s) = s
    rw [Action.restrict_restrict, Action.restrict_refl]

def Frame.onOpen {L : Action.{u,v,w} O} {U : Opens X} (e : Frame L U)
    {Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    (V : Opens Y) (h : hj.functor.obj V ≤ U) : Frame (L.onOpen hj) V where
  equiv W k := e.equiv (hj.functor.obj W) ((hj.functor.map (homOfLE k)).le.trans h)
  map_smul _W _k := e.map_smul _ _
  naturality i _k := e.naturality (hj.functor.map (homOfLE i)).le _

/-- Transport a frame along an actual scalar-action isomorphism. -/
def Frame.mapIso {L M : Action.{u,v,w} O} {U : Opens X} (e : Frame L U) (f : L ≅ M) :
    Frame M U where
  equiv V h := (e.equiv V h).trans {
    toFun := f.hom.hom.app (op V)
    invFun := f.inv.hom.app (op V)
    left_inv x := congrArg (fun q : L ⟶ L => q.hom.app (op V) x) f.hom_inv_id
    right_inv x := congrArg (fun q : M ⟶ M => q.hom.app (op V) x) f.inv_hom_id }
  map_smul V h a b := by
    change f.hom.hom.app (op V) (e.equiv V h (a * b)) = _
    rw [e.map_smul, f.hom.map_smul]
    rfl
  naturality h hU a := by
    change M.restrict h (f.hom.hom.app _ (e.equiv _ hU a)) = _
    rw [← f.hom.naturality, e.naturality]
    rfl

/-- The coordinate equivalence of a native frame, on its ambient image. -/
def Frame.ambientEquiv {X Y : TopCat.{u}} {j : Y ⟶ X}
    {O : TopCat.Sheaf BandCat.{u} X} {L : Action.{u,u,u} O}
    (hj : Topology.IsOpenEmbedding j) {V : Opens Y} (e : Frame (L.onOpen hj) V)
    (W : Opens X) (h : W ≤ hj.functor.obj V) : O.1.obj (op W) ≃ L.Sections W :=
  let ht := h.trans (hj.functor.map (homOfLE le_top)).le
  ((regular O).openRestrictionEquiv hj W ht).trans
    ((e.equiv ((Opens.map j).obj W) (openPre_le_of_le_image hj h)).trans
      (L.openRestrictionEquiv hj W ht).symm)

/-- Local regularity on the native open site gives local regularity on the
ambient image; restriction bijectivity supplies the coordinate transport. -/
def Frame.ofOnOpen {X Y : TopCat.{u}} {j : Y ⟶ X}
    {O : TopCat.Sheaf BandCat.{u} X} {L : Action.{u,u,u} O}
    (hj : Topology.IsOpenEmbedding j) {V : Opens Y} (e : Frame (L.onOpen hj) V) :
    Frame L (hj.functor.obj V) where
  equiv := e.ambientEquiv hj
  map_smul W h a b := by
    let ht := h.trans (hj.functor.map (homOfLE le_top)).le
    apply (L.openRestrictionEquiv hj W ht).injective
    change L.openRestrictionEquiv hj W ht
      ((L.openRestrictionEquiv hj W ht).symm (e.equiv _ _
        ((regular O).openRestrictionEquiv hj W ht (a * b)))) = _
    rw [Equiv.apply_symm_apply]
    change e.equiv _ _ ((regular O).openRestrictionEquiv hj W ht (a * b)) =
      L.restrict (hj.isOpenMap.adjunction.counit.app W).le
        (L.smul W a ((L.openRestrictionEquiv hj W ht).symm
          (e.equiv _ _ ((regular O).openRestrictionEquiv hj W ht b))))
    refine Eq.trans ?_ (L.restrict_smul (hj.isOpenMap.adjunction.counit.app W) a
      ((L.openRestrictionEquiv hj W ht).symm
        (e.equiv ((Opens.map j).obj W) (openPre_le_of_le_image hj h)
          ((regular O).openRestrictionEquiv hj W ht b)))).symm
    change e.equiv _ _ ((regular O).openRestrictionEquiv hj W ht (a * b)) =
      L.smul _ ((regular O).openRestrictionEquiv hj W ht a)
        (L.openRestrictionEquiv hj W ht ((L.openRestrictionEquiv hj W ht).symm
          (e.equiv _ _ ((regular O).openRestrictionEquiv hj W ht b))))
    rw [Equiv.apply_symm_apply]
    change e.equiv _ _ ((O.1.map (hj.isOpenMap.adjunction.counit.app W).op) (a * b)) = _
    rw [(O.1.map (hj.isOpenMap.adjunction.counit.app W).op).map_mul]
    exact e.map_smul _ _ _ _
  naturality {W T} h hT a := by
    let ht := hT.trans (hj.functor.map (homOfLE le_top)).le
    apply (L.openRestrictionEquiv hj W (h.trans ht)).injective
    change L.openRestrictionEquiv hj W (h.trans ht)
      (L.restrict h ((L.openRestrictionEquiv hj T ht).symm
        (e.equiv _ _ ((regular O).openRestrictionEquiv hj T ht a)))) =
      L.openRestrictionEquiv hj W (h.trans ht)
        ((L.openRestrictionEquiv hj W (h.trans ht)).symm
          (e.equiv _ _ ((regular O).openRestrictionEquiv hj W (h.trans ht)
            ((O.1.map (homOfLE h).op) a))))
    rw [L.openRestrictionEquiv_naturality hj h ht, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change (L.onOpen hj).restrict ((Opens.map j).map (homOfLE h)).le
      (e.equiv _ _ ((regular O).openRestrictionEquiv hj T ht a)) = _
    rw [e.naturality]
    exact congrArg (e.equiv _ _) ((regular O).openRestrictionEquiv_naturality hj h ht a).symm

/-- Multiplication by any global scalar is an endomorphism of every action
sheaf. No unit or nonzero condition is imposed. -/
def Action.scalar (L : Action.{u,v,w} O) (a : O.1.obj (op ⊤)) : L ⟶ L where
  hom := {
    app U := TypeCat.ofHom fun x => L.smul U.unop (O.1.map (homOfLE le_top).op a) x
    naturality U V i := by
      ext x
      change L.smul V.unop _ (L.sheaf.1.map i x) = L.sheaf.1.map i (L.smul U.unop _ x)
      calc
        _ = L.smul V.unop (O.1.map i (O.1.map (homOfLE le_top).op a))
            (L.sheaf.1.map i x) := by
              congr 1
              exact congrArg (fun f => f a) (O.1.map_comp (homOfLE le_top).op i)
        _ = _ := (L.restrict_smul i.unop _ x).symm }
  map_zero U := L.smul_zero U _
  map_smul U b x := by
    change L.smul U _ (L.smul U b x) = L.smul U b (L.smul U _ x)
    rw [← L.mul_smul, ← L.mul_smul, mul_comm]

@[simp] theorem Action.scalar_top (L : Action.{u,v,w} O) (a : O.1.obj (op ⊤))
    (x : L.Sections ⊤) : (L.scalar a).hom.app (op ⊤) x = L.smul ⊤ a x := by
  change L.smul ⊤ (O.1.map (𝟙 (op ⊤)) a) x = _
  rw [O.1.map_id]
  rfl

/-- The sectionwise regular map underlying an arbitrary endomorphism of the
free sheaf, including its noninvertible endomorphisms. -/
def regularComponent {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
    (f : regular O ⟶ regular O) (U : Opens X) : RegularMap (O.1.obj (op U)) where
  toFun := f.hom.app (op U)
  map_zero := f.map_zero U
  map_smul := f.map_smul U

theorem regular_scalar_bijective_iff {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X)
    (a : O.1.obj (op ⊤)) :
    Function.Bijective (((regular O).scalar a).hom.app (op ⊤)) ↔ IsUnit a := by
  have h := RegularMap.bijective_iff (regularComponent ((regular O).scalar a) ⊤)
  have hm : (regularComponent ((regular O).scalar a) ⊤).toFun 1 = a := by
    change ((regular O).scalar a).hom.app (op ⊤) (1 : O.1.obj (op ⊤)) = a
    rw [Action.scalar_top]
    exact mul_one a
  rwa [hm] at h

end BandScalarSheaf

namespace BandScalarSheaf.Action
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{v} X}
/-- A global unit acts invertibly on every pointed scalar-action sheaf. -/
def scalarIso (L : Action.{u,v,w} O) (a : (O.1.obj (op ⊤))ˣ) : L ≅ L where
  hom := L.scalar a
  inv := L.scalar ↑(a⁻¹)
  hom_inv_id := by
    apply Hom.ext
    intro U s
    change L.smul U (O.1.map (homOfLE le_top).op ↑(a⁻¹))
      (L.smul U (O.1.map (homOfLE le_top).op ↑a) s) = s
    rw [← L.mul_smul, ← (O.1.map (homOfLE le_top).op).map_mul, Units.inv_mul, map_one, L.one_smul]
  inv_hom_id := by
    apply Hom.ext
    intro U s
    change L.smul U (O.1.map (homOfLE le_top).op ↑a)
      (L.smul U (O.1.map (homOfLE le_top).op ↑(a⁻¹)) s) = s
    rw [← L.mul_smul, ← (O.1.map (homOfLE le_top).op).map_mul, Units.mul_inv, map_one, L.one_smul]
end BandScalarSheaf.Action

namespace BandScalarSheaf.Action
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{v} X} {L M : Action.{u,v,w} O}
theorem iso_map_eq_zero_iff (e : L ≅ M) (W : Opens X) (s : L.Sections W) :
    e.hom.hom.app (op W) s = M.zero W ↔ s = L.zero W := by
  constructor
  · intro h
    have hc := congrArg (fun a : L ⟶ L => a.hom.app (op W) s) e.hom_inv_id
    exact hc.symm.trans ((congrArg (e.inv.hom.app (op W)) h).trans (e.inv.map_zero W))
  · rintro rfl
    exact e.hom.map_zero W
end BandScalarSheaf.Action

namespace BandScalarSheaf
variable {X : TopCat.{u}}
/-- Forget the scalar operations while retaining every natural map. -/
def Action.carrierFunctor (O : TopCat.Sheaf BandCat.{v} X) :
    Action.{u,v,w} O ⥤ TopCat.Sheaf (Type w) X where
  obj L := L.sheaf
  map f := ⟨f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl
instance (O : TopCat.Sheaf BandCat.{v} X) : (Action.carrierFunctor.{u,v,w} O).Faithful where
  map_injective h := by
    apply Action.Hom.ext
    intro V s
    exact congrArg (fun f => f.hom.app (op V) s) h
end BandScalarSheaf

namespace BandScalarSheaf.Action
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{v} X} (L : Action.{u,v,w} O)
    {E : TopCat.Sheaf (Type w) X} (e : E ≅ L.sheaf)
def carrierSectionEquiv (W : Opens X) : E.1.obj (op W) ≃ L.Sections W where
  toFun := e.hom.hom.app (op W)
  invFun := e.inv.hom.app (op W)
  left_inv s := congrArg (fun f : E ⟶ E => f.hom.app (op W) s) e.hom_inv_id
  right_inv s := congrArg (fun f : L.sheaf ⟶ L.sheaf => f.hom.app (op W) s) e.inv_hom_id

/-- Transport scalar operations to an independently specified isomorphic sheaf. -/
def onCarrier : Action.{u,v,w} O where
  sheaf := E
  zero W := (L.carrierSectionEquiv e W).symm (L.zero W)
  smul W a s := (L.carrierSectionEquiv e W).symm (L.smul W a (L.carrierSectionEquiv e W s))
  one_smul W s := by rw [L.one_smul, Equiv.symm_apply_apply]
  mul_smul W a b s := by rw [Equiv.apply_symm_apply, L.mul_smul]
  zero_smul W s := by rw [L.zero_smul]
  smul_zero W a := by rw [Equiv.apply_symm_apply, L.smul_zero]
  restrict_zero {V W} i := by
    change E.1.map i.op (e.inv.hom.app (op W) (L.zero W)) = e.inv.hom.app (op V) (L.zero V)
    rw [← NatTrans.naturality_apply e.inv.hom i.op, L.restrict_zero]
  restrict_smul {V W} i a s := by
    change E.1.map i.op (e.inv.hom.app (op W) (L.smul W a (e.hom.hom.app (op W) s))) =
      e.inv.hom.app (op V) (L.smul V (O.1.map i.op a) (e.hom.hom.app (op V) (E.1.map i.op s)))
    rw [← NatTrans.naturality_apply e.inv.hom i.op, L.restrict_smul, NatTrans.naturality_apply e.hom.hom i.op]
end BandScalarSheaf.Action
namespace BandScalarSheaf.Action
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{v} X} (L : Action.{u,v,w} O)
    {E : TopCat.Sheaf (Type w) X} (e : E ≅ L.sheaf)
def onCarrierIso : L.onCarrier e ≅ L where
  hom := {
    hom := e.hom.hom
    map_zero W := (L.carrierSectionEquiv e W).apply_symm_apply _
    map_smul W a s := (L.carrierSectionEquiv e W).apply_symm_apply _ }
  inv := {
    hom := e.inv.hom
    map_zero W := rfl
    map_smul W a s := by
      change (L.carrierSectionEquiv e W).symm (L.smul W a s) =
        (L.carrierSectionEquiv e W).symm (L.smul W a
          (L.carrierSectionEquiv e W ((L.carrierSectionEquiv e W).symm s)))
      rw [Equiv.apply_symm_apply] }
  hom_inv_id := by
    apply Hom.ext
    intro W s
    exact (L.carrierSectionEquiv e W).symm_apply_apply s
  inv_hom_id := by
    apply Hom.ext
    intro W s
    exact (L.carrierSectionEquiv e W).apply_symm_apply s
end BandScalarSheaf.Action


namespace BandScalarSheaf.Action
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
theorem sections_subsingleton_of_isEmpty [IsEmpty X] (L : Action.{u,u,u} O) (U : Opens X) :
    Subsingleton (L.Sections U) := by
  refine ⟨fun s t => L.sheaf.eq_of_locally_eq' (fun _ : Empty => ⊥) U
    (fun _ => homOfLE bot_le) (by intro x; exact isEmptyElim x) s t ?_⟩
  intro i
  exact isEmptyElim i
end BandScalarSheaf.Action
