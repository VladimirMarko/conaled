import Mathlib.CategoryTheory.HomCongr
import Applications.Geometry.BandLine
import SquareKit.SheafOpenCoverDescent
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Native descent of scalar-action sheaves and lines

The carrier sheaf glues sections. Pointedness and scalar equivariance of the
recovered map follow from local equality, without invertibility assumptions.
Compatible native scalar actions construct global objects; local regularity
constructs intrinsic lines. Restriction and descent give all-map equivalences.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TopologicalSpace Opposite
universe u v w

namespace BandScalarSheaf
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{v} X}
variable (L M : Action.{u,v,w} O)

/-- A scalar-linear natural map on every subopen of U. -/
structure LocalHom (U : Opens X) where
  app (V : Opens X) (h : V ≤ U) : L.Sections V → M.Sections V
  naturality {V W : Opens X} (i : V ≤ W) (h : W ≤ U) (x) :
    app V (i.trans h) (L.restrict i x) = M.restrict i (app W h x)
  map_zero (V) (h : V ≤ U) : app V h (L.zero V) = M.zero V
  map_smul (V) (h : V ≤ U) (a) (x) :
    app V h (L.smul V a x) = M.smul V a (app V h x)

variable {L M}

def Action.Hom.local (f : L ⟶ M) (U : Opens X) : LocalHom L M U where
  app V _ := f.hom.app (op V)
  naturality i _ := f.naturality i
  map_zero V _ := f.map_zero V
  map_smul V _ := f.map_smul V

namespace LocalHom
variable {L M : Action.{u,v,max u w} O}

@[ext] theorem ext {V : Opens X} {f g : LocalHom L M V}
    (h : ∀ W hW x, f.app W hW x = g.app W hW x) : f = g := by
  have hh : f.app = g.app := by funext W hW x; exact h W hW x
  cases f
  cases g
  cases hh
  rfl
variable {ι : Type u} {U : ι → Opens X}

/-- A componentwise bijective local linear map has a derived linear inverse. -/
def inverse {V : Opens X} (f : LocalHom L M V)
    (hf : ∀ W hW, Function.Bijective (f.app W hW)) : LocalHom M L V where
  app W hW := (Equiv.ofBijective (f.app W hW) (hf W hW)).symm
  naturality {W T} h hT s := by
    apply (hf W (h.trans hT)).injective
    rw [Equiv.ofBijective_apply_symm_apply (f.app W (h.trans hT)), f.naturality h hT,
      Equiv.ofBijective_apply_symm_apply (f.app T hT)]
  map_zero W hW := by
    apply (hf W hW).injective
    rw [Equiv.ofBijective_apply_symm_apply (f.app W hW), f.map_zero]
  map_smul W hW a s := by
    apply (hf W hW).injective
    rw [Equiv.ofBijective_apply_symm_apply (f.app W hW), f.map_smul,
      Equiv.ofBijective_apply_symm_apply (f.app W hW)]

@[simp] theorem inverse_app {V : Opens X} (f : LocalHom L M V)
    (hf : ∀ W hW, Function.Bijective (f.app W hW)) (W : Opens X) (hW : W ≤ V) (s) :
    (f.inverse hf).app W hW (f.app W hW s) = s :=
  Equiv.ofBijective_symm_apply_apply _ _ s

@[simp] theorem app_inverse {V : Opens X} (f : LocalHom L M V)
    (hf : ∀ W hW, Function.Bijective (f.app W hW)) (W : Opens X) (hW : W ≤ V) (s) :
    f.app W hW ((f.inverse hf).app W hW s) = s :=
  Equiv.ofBijective_apply_symm_apply _ _ s

variable (f : ∀ i, LocalHom L M (U i))

/-- Compatibility is equality of all local maps on intersections. -/
def Compatible : Prop := ∀ i j (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j) x,
  (f i).app V hi x = (f j).app V hj x

variable (hc : Compatible f) (cover : ∀ x : X, ∃ i, x ∈ U i)

include cover in
private theorem cover_inter (W : Opens X) : W ≤ ⨆ i, W ⊓ U i := by
  intro x hx
  obtain ⟨i, hi⟩ := cover x
  exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩

private def values (W : Opens X) (s : L.Sections W) (i : ι) : M.Sections (W ⊓ U i) :=
  (f i).app (W ⊓ U i) inf_le_right (L.restrict inf_le_left s)

include hc in
private theorem values_compatible (W : Opens X) (s : L.Sections W) :
    TopCat.Presheaf.IsCompatible M.sheaf.1 (fun i => W ⊓ U i) (values f W s) := by
  intro i j
  change M.restrict inf_le_left (values f W s i) = M.restrict inf_le_right (values f W s j)
  rw [values, values, ← (f i).naturality inf_le_left inf_le_right,
    ← (f j).naturality inf_le_right inf_le_right, Action.restrict_restrict,
    Action.restrict_restrict]
  exact hc i j _ _ _ _

include hc cover in
private theorem exists_value (W : Opens X) (s : L.Sections W) :
    ∃! t : M.Sections W, ∀ i, M.restrict (show W ⊓ U i ≤ W from inf_le_left) t =
      values f W s i := by
  simpa only [Action.restrict] using M.sheaf.existsUnique_gluing' (fun i => W ⊓ U i) W
    (fun _ => homOfLE inf_le_left) (cover_inter cover W) (values f W s)
    (values_compatible f hc W s)

def glueValue (W : Opens X) (s : L.Sections W) : M.Sections W :=
  (exists_value f hc cover W s).choose

theorem restrict_glueValue (W : Opens X) (s : L.Sections W) (i : ι) :
    M.restrict (show W ⊓ U i ≤ W from inf_le_left) (glueValue f hc cover W s) =
      (f i).app _ inf_le_right (L.restrict inf_le_left s) :=
  (exists_value f hc cover W s).choose_spec.1 i

theorem glueValue_restrict {V W : Opens X} (h : V ≤ W) (s : L.Sections W) :
    glueValue f hc cover V (L.restrict h s) = M.restrict h (glueValue f hc cover W s) := by
  symm
  apply (exists_value f hc cover V (L.restrict h s)).choose_spec.2
  intro i
  let k : V ⊓ U i ≤ W ⊓ U i := inf_le_inf h le_rfl
  calc
    _ = M.restrict k (M.restrict inf_le_left (glueValue f hc cover W s)) := by
      rw [Action.restrict_restrict, Action.restrict_restrict]
    _ = M.restrict k ((f i).app _ inf_le_right (L.restrict inf_le_left s)) := by
      rw [restrict_glueValue]
    _ = _ := by
      rw [← (f i).naturality k inf_le_right, Action.restrict_restrict]
      change (f i).app _ _ _ = (f i).app _ _ (L.restrict inf_le_left (L.restrict h s))
      rw [Action.restrict_restrict]

/-- Glue every compatible family of scalar-linear maps. -/
def glue : L ⟶ M where
  hom := {
    app W := TypeCat.ofHom (glueValue f hc cover W.unop)
    naturality V W i := by
      ext s
      exact glueValue_restrict f hc cover i.unop.le s }
  map_zero W := by
    apply M.sheaf.eq_of_locally_eq' (fun i => W ⊓ U i) W
      (fun _ => homOfLE inf_le_left) (cover_inter cover W)
    intro i
    change M.restrict inf_le_left (glueValue f hc cover W (L.zero W)) =
      M.restrict inf_le_left (M.zero W)
    rw [restrict_glueValue]
    change (f i).app _ _ (L.sheaf.1.map _ (L.zero W)) = M.sheaf.1.map _ (M.zero W)
    rw [L.restrict_zero, M.restrict_zero, (f i).map_zero]
  map_smul W a s := by
    apply M.sheaf.eq_of_locally_eq' (fun i => W ⊓ U i) W
      (fun _ => homOfLE inf_le_left) (cover_inter cover W)
    intro i
    change M.restrict inf_le_left (glueValue f hc cover W (L.smul W a s)) =
      M.restrict inf_le_left (M.smul W a (glueValue f hc cover W s))
    rw [restrict_glueValue]
    change (f i).app _ _ (L.sheaf.1.map _ (L.smul W a s)) =
      M.sheaf.1.map _ (M.smul W a (glueValue f hc cover W s))
    rw [L.restrict_smul, M.restrict_smul, (f i).map_smul]
    congr 1
    exact (restrict_glueValue f hc cover W s i).symm

theorem glue_unique (g : L ⟶ M)
    (hg : ∀ W (s : L.Sections W) i,
      M.restrict (show W ⊓ U i ≤ W from inf_le_left) (g.hom.app (op W) s) =
        (f i).app _ inf_le_right (L.restrict inf_le_left s)) :
    g = glue f hc cover := by
  apply Action.Hom.ext
  intro W s
  exact (exists_value f hc cover W s).choose_spec.2 (g.hom.app (op W) s) (hg W s)

theorem glue_local (i : ι) (W : Opens X) (h : W ≤ U i) (s : L.Sections W) :
    (glue f hc cover).hom.app (op W) s = (f i).app W h s := by
  have hh := restrict_glueValue f hc cover W s i
  have hh' := congrArg (M.restrict (le_inf le_rfl h)) hh
  rw [Action.restrict_restrict, Action.restrict_refl,
    ← (f i).naturality (le_inf le_rfl h) inf_le_right,
    Action.restrict_restrict, Action.restrict_refl] at hh'
  exact hh'

theorem recover (g : L ⟶ M) :
    glue (fun i => g.local (U i)) (fun _ _ _ _ _ _ => rfl) cover = g := by
  symm
  apply glue_unique
  intro W s i
  exact (g.naturality inf_le_left s).symm

/-- The full set of linear maps is recovered from compatible local maps.
No map is required to carry frames to frames. -/
def homEquiv : (L ⟶ M) ≃ {f : ∀ i, LocalHom L M (U i) // Compatible f} where
  toFun g := ⟨fun i => g.local (U i), fun _ _ _ _ _ _ => rfl⟩
  invFun f := glue f.val f.property cover
  left_inv g := recover cover g
  right_inv f := by
    apply Subtype.ext
    funext i
    apply ext
    intro W hW x
    exact glue_local f.val f.property cover i W hW x

variable {f hc}

private def inverseFamily (g : L ⟶ M)
    (hg : ∀ i W (_h : W ≤ U i), Function.Bijective (g.hom.app (op W))) (i : ι) :
    LocalHom M L (U i) := (g.local (U i)).inverse (hg i)

private theorem inverseFamily_compatible (g : L ⟶ M)
    (hg : ∀ i W (_h : W ≤ U i), Function.Bijective (g.hom.app (op W))) :
    Compatible (inverseFamily g hg) := by
  intro i j W hi hj s
  apply (hg i W hi).injective
  exact (LocalHom.app_inverse (g.local (U i)) (hg i) W hi s).trans
    (LocalHom.app_inverse (g.local (U j)) (hg j) W hj s).symm

/-- Being an isomorphism can be checked on every subopen of a covering
family. The inverse is glued from the uniquely determined local inverses. -/
def isoOfLocallyBijective (g : L ⟶ M)
    (hg : ∀ i W (_h : W ≤ U i), Function.Bijective (g.hom.app (op W)))
    (cover : ∀ x : X, ∃ i, x ∈ U i) : L ≅ M where
  hom := g
  inv := glue (inverseFamily g hg) (inverseFamily_compatible g hg) cover
  hom_inv_id := by
    apply Action.Hom.ext
    intro W s
    apply L.sheaf.eq_of_locally_eq' (fun i => W ⊓ U i) W
      (fun _ => homOfLE inf_le_left) (cover_inter cover W)
    intro i
    change L.restrict inf_le_left (glueValue (inverseFamily g hg) (inverseFamily_compatible g hg) cover W (g.hom.app (op W) s)) = _
    rw [restrict_glueValue, ← g.naturality]
    exact LocalHom.inverse_app (g.local (U i)) (hg i) (W ⊓ U i) inf_le_right _
  inv_hom_id := by
    apply Action.Hom.ext
    intro W s
    apply M.sheaf.eq_of_locally_eq' (fun i => W ⊓ U i) W
      (fun _ => homOfLE inf_le_left) (cover_inter cover W)
    intro i
    change M.restrict inf_le_left (g.hom.app (op W) (glueValue (inverseFamily g hg) (inverseFamily_compatible g hg) cover W s)) = _
    rw [← g.naturality, restrict_glueValue]
    exact LocalHom.app_inverse (g.local (U i)) (hg i) (W ⊓ U i) inf_le_right _

end LocalHom
end BandScalarSheaf

namespace BandLine
open BandScalarSheaf
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X)

/-- Unit transition data on all common subopens. The frame convention is
`e_j = transition i j • e_i`, hence coordinates obey `c_i = transition i j * c_j`. -/
structure Cocycle {ι : Type u} (U : ι → Opens X) where
  transition (i j : ι) (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j) :
    (O.1.obj (op V))ˣ
  transition_restrict (i j) {V W : Opens X} (h : V ≤ W) (hi : W ≤ U i) (hj : W ≤ U j) :
    Units.map (O.1.map (homOfLE h).op).toMonoidWithZeroHom.toMonoidHom
      (transition i j W hi hj) = transition i j V (h.trans hi) (h.trans hj)
  identity (i) (V) (h : V ≤ U i) : transition i i V h h = 1
  cocycle (i j k) (V) (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k) :
    transition i j V hi hj * transition j k V hj hk = transition i k V hi hk

namespace Cocycle
variable {O} {ι : Type u} {U : ι → Opens X} (d : Cocycle O U)

abbrev Scalar (V : Opens X) := O.1.obj (op V)

def res {V W : Opens X} (h : V ≤ W) : Scalar (O := O) W →*₀ Scalar (O := O) V :=
  (O.1.map (homOfLE h).op).toMonoidWithZeroHom

@[simp] theorem res_refl (V : Opens X) (a : Scalar (O := O) V) : res le_rfl a = a := by
  change O.1.map (𝟙 (op V)) a = a
  rw [O.1.map_id]
  rfl

theorem res_res {V W T : Opens X} (h : V ≤ W) (k : W ≤ T) (a : Scalar (O := O) T) :
    res h (res k a) = res (h.trans k) a :=
  (congrArg (fun f => f a) (O.1.map_comp (homOfLE k).op (homOfLE h).op)).symm

theorem res_transition (i j) {V W : Opens X} (h : V ≤ W)
    (hi : W ≤ U i) (hj : W ≤ U j) :
    res h (d.transition i j W hi hj : Scalar (O := O) W) =
      (d.transition i j V (h.trans hi) (h.trans hj) : Scalar (O := O) V) :=
  congrArg Units.val (d.transition_restrict i j h hi hj)

/-- Coefficients of a section, with every overlap equation retained. -/
def Carrier (W : Opens X) :=
  {s : ∀ i, Scalar (O := O) (W ⊓ U i) //
    ∀ i j (V : Opens X) (hW : V ≤ W) (hi : V ≤ U i) (hj : V ≤ U j),
      res (le_inf hW hi) (s i) =
        (d.transition i j V hi hj : Scalar (O := O) V) * res (le_inf hW hj) (s j)}

def restrict {V W : Opens X} (h : V ≤ W) (s : d.Carrier W) : d.Carrier V :=
  ⟨fun i => res (inf_le_inf h le_rfl) (s.val i), by
    intro i j T hT hi hj
    rw [res_res, res_res]
    exact s.property i j T (hT.trans h) hi hj⟩

@[ext] theorem carrier_ext {W : Opens X} {s t : d.Carrier W}
    (h : ∀ i, s.val i = t.val i) : s = t := Subtype.ext (funext h)

@[simp] theorem restrict_refl {V : Opens X} (s : d.Carrier V) : d.restrict le_rfl s = s := by
  apply carrier_ext
  intro i
  exact res_refl _ _

theorem restrict_restrict {V W T : Opens X} (h : V ≤ W) (k : W ≤ T)
    (s : d.Carrier T) : d.restrict h (d.restrict k s) = d.restrict (h.trans k) s := by
  apply carrier_ext
  intro i
  exact res_res _ _ _

def presheaf : TopCat.Presheaf (Type u) X where
  obj W := d.Carrier W.unop
  map i := TypeCat.ofHom (d.restrict i.unop.le)
  map_id _W := ConcreteCategory.hom_ext _ _ fun s => d.restrict_refl s
  map_comp i j := ConcreteCategory.hom_ext _ _ fun s =>
    (d.restrict_restrict j.unop.le i.unop.le s).symm

section Gluing
variable {κ : Type u} (W : κ → Opens X) (s : ∀ a, d.Carrier (W a))
variable (hs : TopCat.Presheaf.IsCompatible d.presheaf W s)

include hs in
private theorem coefficient_compatible (i : ι) :
    TopCat.Presheaf.IsCompatible (regular O).sheaf.1 (fun a => W a ⊓ U i)
      (fun a => (s a).val i) := by
  intro a b
  have hh := congrArg (fun z : d.Carrier (W a ⊓ W b) => z.val i) (hs a b)
  let T := (W a ⊓ U i) ⊓ (W b ⊓ U i)
  let k : T ≤ (W a ⊓ W b) ⊓ U i :=
    le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)
  have hh' := congrArg (res k) hh
  change res k (res _ _) = res k (res _ _) at hh'
  change res inf_le_left ((s a).val i) = res inf_le_right ((s b).val i)
  simpa only [res_res] using hh'

private theorem coefficient_cover (i : ι) :
    (⨆ a, W a) ⊓ U i ≤ ⨆ a, W a ⊓ U i := by
  rintro x ⟨hx, hi⟩
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
  exact Opens.mem_iSup.mpr ⟨a, ha, hi⟩

include hs in
private theorem exists_coefficient (i : ι) :
    ∃! c : Scalar (O := O) ((⨆ a, W a) ⊓ U i),
      ∀ a, res (inf_le_inf (le_iSup W a) le_rfl) c = (s a).val i := by
  have hh := (regular O).sheaf.existsUnique_gluing' (fun a => W a ⊓ U i) ((⨆ a, W a) ⊓ U i)
      (fun a => homOfLE (inf_le_inf (le_iSup W a) le_rfl))
      (coefficient_cover W i) (fun a => (s a).val i) (coefficient_compatible d W s hs i)
  change ∃! c : Scalar (O := O) ((⨆ a, W a) ⊓ U i),
    ∀ a, res (inf_le_inf (le_iSup W a) le_rfl) c = (s a).val i at hh
  exact hh

private def gluedCoefficient (i : ι) : Scalar (O := O) ((⨆ a, W a) ⊓ U i) :=
  (exists_coefficient d W s hs i).choose

private theorem res_gluedCoefficient (i : ι) (a : κ) (T : Opens X)
    (hW : T ≤ W a) (hi : T ≤ U i) :
    res (le_inf (hW.trans (le_iSup W a)) hi) (gluedCoefficient d W s hs i) =
      res (le_inf hW hi) ((s a).val i) := by
  have hh := (exists_coefficient d W s hs i).choose_spec.1 a
  have hh' := congrArg (res (le_inf hW hi)) hh
  simpa only [res_res, gluedCoefficient] using hh'

private def gluedSection : d.Carrier (⨆ a, W a) :=
  ⟨gluedCoefficient d W s hs, by
    intro i j V hV hi hj
    apply (regular O).sheaf.eq_of_locally_eq' (fun a => V ⊓ W a) V
      (fun _ => homOfLE inf_le_left) (by
        intro x hx
        obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (hV hx)
        exact Opens.mem_iSup.mpr ⟨a, hx, ha⟩)
    intro a
    change res inf_le_left (res (le_inf hV hi) _) =
      res inf_le_left ((d.transition i j V hi hj : Scalar (O := O) V) * res (le_inf hV hj) _)
    rw [res_res, map_mul, res_res, d.res_transition]
    rw [res_gluedCoefficient d W s hs i a (V ⊓ W a) inf_le_right (inf_le_left.trans hi),
      res_gluedCoefficient d W s hs j a (V ⊓ W a) inf_le_right (inf_le_left.trans hj)]
    exact (s a).property i j _ inf_le_right (inf_le_left.trans hi) (inf_le_left.trans hj)⟩

private theorem gluedSection_restrict (a : κ) :
    d.restrict (le_iSup W a) (gluedSection d W s hs) = s a := by
  apply carrier_ext
  intro i
  exact (exists_coefficient d W s hs i).choose_spec.1 a

private theorem gluedSection_unique (t : d.Carrier (⨆ a, W a))
    (ht : ∀ a, d.restrict (le_iSup W a) t = s a) : t = gluedSection d W s hs := by
  apply carrier_ext
  intro i
  apply (exists_coefficient d W s hs i).choose_spec.2
  intro a
  exact congrArg (fun z : d.Carrier (W a) => z.val i) (ht a)

end Gluing

/-- Compatible local coefficient families form a sheaf; its gluing is derived
from the scalar sheaf rather than supplied as a certificate in the cocycle. -/
theorem isSheaf : d.presheaf.IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mpr
  intro κ W s hs
  exact ⟨gluedSection d W s hs, gluedSection_restrict d W s hs,
    gluedSection_unique d W s hs⟩

def sheaf : TopCat.Sheaf (Type u) X := ⟨d.presheaf, d.isSheaf⟩

def zero (W : Opens X) : d.Carrier W :=
  ⟨fun _ => 0, by intros; simp only [map_zero, mul_zero]⟩

def smul (W : Opens X) (a : Scalar (O := O) W) (s : d.Carrier W) : d.Carrier W :=
  ⟨fun i => res inf_le_left a * s.val i, by
    intro i j V hV hi hj
    simp only [map_mul, res_res]
    rw [s.property i j V hV hi hj]
    ac_rfl⟩

/-- The scalar action descends to compatible sections. -/
def action : Action O where
  sheaf := d.sheaf
  zero := d.zero
  smul := d.smul
  one_smul W s := by
    apply carrier_ext
    intro i
    change res inf_le_left 1 * s.val i = s.val i
    rw [map_one, one_mul]
  mul_smul W a b s := by
    apply carrier_ext
    intro i
    change res inf_le_left (a * b) * s.val i =
      res inf_le_left a * (res inf_le_left b * s.val i)
    rw [map_mul, mul_assoc]
  zero_smul W s := by
    apply carrier_ext
    intro i
    change res inf_le_left 0 * s.val i = 0
    rw [map_zero, zero_mul]
  smul_zero W a := by
    apply carrier_ext
    intro i
    exact mul_zero _
  restrict_zero i := by
    apply carrier_ext
    intro j
    exact map_zero _
  restrict_smul i a s := by
    apply carrier_ext
    intro j
    change res _ (res _ a * s.val j) = res _ (res _ a) * res _ (s.val j)
    rw [map_mul, res_res, res_res]

/-- A coefficient in frame i determines all other coefficients by the actual
transition units. -/
def inFrame (i : ι) (V : Opens X) (h : V ≤ U i) (a : Scalar (O := O) V) : d.Carrier V :=
  ⟨fun j => (d.transition j i (V ⊓ U j) inf_le_right (inf_le_left.trans h) :
      Scalar (O := O) (V ⊓ U j)) * res inf_le_left a, by
    intro j k T hT hj hk
    simp only [map_mul, d.res_transition, res_res]
    rw [← mul_assoc, ← Units.val_mul, d.cocycle]⟩

def coordinate (i : ι) (V : Opens X) (h : V ≤ U i) (s : d.Carrier V) : Scalar (O := O) V :=
  res (le_inf le_rfl h) (s.val i)

theorem coordinate_inFrame (i : ι) (V : Opens X) (h : V ≤ U i) (a : Scalar (O := O) V) :
    d.coordinate i V h (d.inFrame i V h a) = a := by
  change res _ (_ * res _ a) = a
  rw [map_mul, d.res_transition, d.identity, Units.val_one, one_mul, res_res, res_refl]

theorem inFrame_coordinate (i : ι) (V : Opens X) (h : V ≤ U i) (s : d.Carrier V) :
    d.inFrame i V h (d.coordinate i V h s) = s := by
  apply carrier_ext
  intro j
  change (d.transition j i (V ⊓ U j) _ _ : Scalar (O := O) (V ⊓ U j)) * res _ (res _ _) = _
  rw [res_res]
  have hh := s.property j i (V ⊓ U j) inf_le_left inf_le_right (inf_le_left.trans h)
  rw [res_refl] at hh
  exact hh.symm

/-- Every chart carries a full natural frame of the descended action. -/
def frame (i : ι) : Frame d.action (U i) where
  equiv V h := {
    toFun := d.inFrame i V h
    invFun := d.coordinate i V h
    left_inv := d.coordinate_inFrame i V h
    right_inv := d.inFrame_coordinate i V h }
  map_smul V h a b := by
    apply carrier_ext
    intro j
    change _ * res _ (a * b) = res _ a * (_ * res _ b)
    rw [map_mul]
    ac_rfl
  naturality k h a := by
    apply carrier_ext
    intro j
    change res _ (_ * res _ a) = _ * res _ (res _ a)
    rw [map_mul, d.res_transition, res_res, res_res]

/-- A covering unit cocycle constructs an intrinsic line, with its sheaf and
local regularity derived from the transition data. -/
def line (cover : ∀ x : X, ∃ i, x ∈ U i) : Line O where
  action := d.action
  locally_free x := by
    obtain ⟨i, hi⟩ := cover x
    exact ⟨U i, hi, ⟨d.frame i⟩⟩

/-- The reconstructed chart frames recover the original transition unit,
including repeated indices. -/
theorem frame_transition (i j : ι) (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j) :
    Frame.transitionUnit ((d.frame i).restrict hi) ((d.frame j).restrict hj) V le_rfl =
      d.transition i j V hi hj := by
  apply Units.ext
  rw [Frame.transitionUnit_val]
  change res (le_inf le_rfl hi)
    ((d.transition i j (V ⊓ U i) inf_le_right (inf_le_left.trans hj) : Scalar (O := O) _) *
      res inf_le_left (1 : Scalar (O := O) V)) = _
  rw [map_mul, d.res_transition, map_one, map_one, mul_one]

/-- A global change of chart frames gives a coboundary cocycle, useful for
checking transition orientation without claiming the resulting line nontrivial. -/
def ofGlobalUnits (g : ι → (O.1.obj (op ⊤))ˣ) : Cocycle O U where
  transition i j V _ _ := Units.map (res (O := O) (show V ≤ ⊤ from le_top)).toMonoidHom
    ((g i)⁻¹ * g j)
  transition_restrict i j {V W} h hi hj := by
    apply Units.ext
    change res h (res (show W ≤ ⊤ from le_top) _) = res (show V ≤ ⊤ from le_top) _
    exact res_res _ _ _
  identity i V h := by simp
  cocycle i j k V hi hj hk := by
    rw [← map_mul]
    congr 1
    simp [mul_assoc]

theorem inFrame_null_iff (cover : ∀ x : X, ∃ i, x ∈ U i)
    (i : ι) (V : Opens X) (h : V ≤ U i) (s : Multiset (Scalar (O := O) V)) :
    (d.line cover).Null (s.map (d.inFrame i V h)) ↔
      Applications.Matroid.Coefficients.IsNull s := by
  have hn := (d.line cover).null_iff_frame ((d.frame i).restrict h)
    (s.map (d.inFrame i V h))
  change (d.line cover).Null (s.map (d.inFrame i V h)) ↔
    Applications.Matroid.Coefficients.IsNull
      ((s.map (d.inFrame i V h)).map (d.coordinate i V h)) at hn
  simpa only [Multiset.map_map, Function.comp_def, d.coordinate_inFrame, Multiset.map_id'] using hn

end Cocycle

namespace Line
variable {O} (L : Line O) {ι : Type u} (U : ι → Opens X)
variable (e : ∀ i, Frame L.action (U i))

private theorem res_coordinate {T : Opens X} (f : Frame L.action T)
    {V W : Opens X} (k : V ≤ W) (h : W ≤ T) (x : L.Sections W) :
    Cocycle.res k ((f.equiv W h).symm x) =
      (f.equiv V (k.trans h)).symm (L.action.restrict k x) :=
  (f.symm_naturality k h x).symm

/-- The unit transitions are recovered from the supplied natural local frames. -/
def frameCocycle : Cocycle O U where
  transition i j V hi hj :=
    Frame.transitionUnit ((e i).restrict hi) ((e j).restrict hj) V le_rfl
  transition_restrict i j {V W} k hi hj := by
    apply Units.ext
    change Cocycle.res k
      (Frame.transitionUnit ((e i).restrict hi) ((e j).restrict hj) W le_rfl : O.1.obj (op W)) =
      (Frame.transitionUnit ((e i).restrict (k.trans hi)) ((e j).restrict (k.trans hj))
        V le_rfl : O.1.obj (op V))
    rw [Frame.transitionUnit_val, Frame.transitionUnit_val]
    change Cocycle.res k ((e i).equiv _ hi |>.symm <| (e j).equiv _ hj 1) =
      ((e i).equiv _ (k.trans hi)).symm ((e j).equiv _ (k.trans hj) 1)
    rw [res_coordinate L (e i) k hi, (e j).naturality k hj]
    congr 2
    exact (O.1.map (homOfLE k).op).map_one
  identity i V hi := by
    apply Units.ext
    rw [Frame.transitionUnit_val]
    exact Equiv.symm_apply_apply _ _
  cocycle i j k V hi hj hk := by
    apply Units.ext
    change (Frame.transitionUnit ((e i).restrict hi) ((e j).restrict hj) V le_rfl : O.1.obj (op V)) *
      (Frame.transitionUnit ((e j).restrict hj) ((e k).restrict hk) V le_rfl : O.1.obj (op V)) =
        (Frame.transitionUnit ((e i).restrict hi) ((e k).restrict hk) V le_rfl : O.1.obj (op V))
    rw [Frame.transitionUnit_val, Frame.transitionUnit_val, Frame.transitionUnit_val]
    have hh := Frame.coefficient_change ((e i).restrict hi) ((e j).restrict hj) V le_rfl
      ((e k).equiv V hk 1)
    rw [Frame.transitionUnit_val] at hh
    exact hh.symm

/-- Send a section to all its coefficients in the local frames. -/
def frameCoordinates (W : Opens X) (s : L.Sections W) :
    (L.frameCocycle U e).Carrier W :=
  ⟨fun i => ((e i).equiv (W ⊓ U i) inf_le_right).symm (L.action.restrict inf_le_left s), by
    intro i j V hW hi hj
    change Cocycle.res _ ((e i).equiv _ _ |>.symm <| _) =
      (Frame.transitionUnit ((e i).restrict hi) ((e j).restrict hj) V le_rfl : O.1.obj (op V)) *
        Cocycle.res _ ((e j).equiv _ _ |>.symm <| _)
    rw [res_coordinate L (e i) (le_inf hW hi) inf_le_right,
      res_coordinate L (e j) (le_inf hW hj) inf_le_right,
      Action.restrict_restrict, Action.restrict_restrict]
    exact Frame.coefficient_change ((e i).restrict hi) ((e j).restrict hj) V le_rfl _⟩

def frameCoordinatesHom : L.action ⟶ (L.frameCocycle U e).action where
  hom := {
    app W := TypeCat.ofHom (L.frameCoordinates U e W.unop)
    naturality V W k := by
      apply ConcreteCategory.hom_ext
      intro s
      apply Cocycle.carrier_ext
      intro i
      change ((e i).equiv (W.unop ⊓ U i) _).symm
        (L.action.restrict inf_le_left (L.action.restrict k.unop.le s)) =
        Cocycle.res (inf_le_inf k.unop.le le_rfl)
          (((e i).equiv (V.unop ⊓ U i) _).symm (L.action.restrict inf_le_left s))
      rw [res_coordinate L (e i) (inf_le_inf k.unop.le le_rfl) inf_le_right,
        Action.restrict_restrict, Action.restrict_restrict] }
  map_zero W := by
    apply Cocycle.carrier_ext
    intro i
    change ((e i).equiv _ _).symm (L.action.sheaf.1.map _ (L.action.zero W)) = 0
    rw [L.action.restrict_zero]
    exact ((e i).equiv _ _).symm_apply_eq.mpr ((e i).map_zero _ _).symm
  map_smul W a s := by
    apply Cocycle.carrier_ext
    intro i
    change ((e i).equiv _ _).symm (L.action.sheaf.1.map _ (L.action.smul W a s)) = _
    rw [L.action.restrict_smul, (e i).symm_smul]
    rfl

theorem frameCoordinates_coordinate (i : ι) (W : Opens X) (hi : W ≤ U i) (s : L.Sections W) :
    (L.frameCocycle U e).coordinate i W hi (L.frameCoordinates U e W s) =
      ((e i).equiv W hi).symm s := by
  change Cocycle.res (le_inf le_rfl hi)
    (((e i).equiv (W ⊓ U i) inf_le_right).symm (L.action.restrict inf_le_left s)) = _
  rw [res_coordinate L (e i) (le_inf le_rfl hi) inf_le_right,
    Action.restrict_restrict, Action.restrict_refl]

variable (cover : ∀ x : X, ∃ i, x ∈ U i)

include cover in
private theorem frame_cover (W : Opens X) : W ≤ ⨆ i, W ⊓ U i := by
  intro x hx
  obtain ⟨i, hi⟩ := cover x
  exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩

private theorem frameValues_compatible (W : Opens X) (s : (L.frameCocycle U e).Carrier W) :
    TopCat.Presheaf.IsCompatible L.action.sheaf.1 (fun i => W ⊓ U i)
      (fun i => (e i).equiv (W ⊓ U i) inf_le_right (s.val i)) := by
  intro i j
  let V := (W ⊓ U i) ⊓ (W ⊓ U j)
  let hi : V ≤ U i := inf_le_left.trans inf_le_right
  let hj : V ≤ U j := inf_le_right.trans inf_le_right
  change L.action.restrict inf_le_left ((e i).equiv _ _ _) =
    L.action.restrict inf_le_right ((e j).equiv _ _ _)
  rw [(e i).naturality, (e j).naturality]
  apply ((e i).equiv V hi).symm.injective
  rw [Equiv.symm_apply_apply]
  have hh := s.property i j V (inf_le_left.trans inf_le_left) hi hj
  have hc := Frame.coefficient_change ((e i).restrict hi) ((e j).restrict hj) V le_rfl
    ((e j).equiv V hj (Cocycle.res inf_le_right (s.val j)))
  change ((e i).equiv V hi).symm ((e j).equiv V hj _) =
    _ * ((e j).equiv V hj).symm ((e j).equiv V hj _) at hc
  rw [Equiv.symm_apply_apply] at hc
  exact hh.trans hc.symm

include cover in
theorem frameCoordinates_bijective (W : Opens X) :
    Function.Bijective (L.frameCoordinates U e W) := by
  constructor
  · intro s t h
    apply L.action.sheaf.eq_of_locally_eq' (fun i => W ⊓ U i) W
      (fun _ => homOfLE inf_le_left) (frame_cover U cover W)
    intro i
    have hh := congrArg (fun z : (L.frameCocycle U e).Carrier W => z.val i) h
    exact ((e i).equiv _ _).symm.injective hh
  · intro s
    obtain ⟨t, ht, _⟩ := L.action.sheaf.existsUnique_gluing' (fun i => W ⊓ U i) W
      (fun _ => homOfLE inf_le_left) (frame_cover U cover W)
      (fun i => (e i).equiv _ inf_le_right (s.val i)) (frameValues_compatible L U e W s)
    refine ⟨t, ?_⟩
    apply Cocycle.carrier_ext
    intro i
    change ((e i).equiv _ _).symm (L.action.sheaf.1.map _ t) = s.val i
    rw [ht i, Equiv.symm_apply_apply]

/-- Recovery is a derived isomorphism of scalar lines, not a field of a line
or its atlas. It recovers the original section sheaf and all linear maps. -/
def frameRecovery : L ≅ (L.frameCocycle U e).line cover := by
  let a := Action.isoOfBijective (L.frameCoordinatesHom U e)
    (L.frameCoordinates_bijective U e cover)
  exact {
    hom := a.hom
    inv := a.inv
    hom_inv_id := a.hom_inv_id
    inv_hom_id := a.inv_hom_id }

/-- A chosen atlas is only a construction tool; it is obtained from intrinsic
local regularity and does not change the public definition of a line. -/
def atlasOpen (x : X) : Opens X := (L.locally_free x).choose

theorem mem_atlasOpen (x : X) : x ∈ L.atlasOpen x := (L.locally_free x).choose_spec.1

def atlasFrame (x : X) : Frame L.action (L.atlasOpen x) :=
  (L.locally_free x).choose_spec.2.some

theorem atlas_cover (x : X) : ∃ y, x ∈ L.atlasOpen y := ⟨x, L.mem_atlasOpen x⟩

end Line
end BandLine

namespace BandScalarSheaf
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) {ι : Type u} (U : ι → Opens X)

/-- A natural linear map on all ambient subopens of an open gives a map on
the actual native open site. -/
def LocalHom.onOpen {L M : Action.{u,u,u} O} {V : Opens X} (a : LocalHom L M V)
    {Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    (hV : hj.functor.obj ⊤ ≤ V) : L.onOpen hj ⟶ M.onOpen hj where
  hom := {
    app W := TypeCat.ofHom (a.app (hj.functor.obj W.unop)
      ((hj.functor.map (homOfLE le_top)).le.trans hV))
    naturality W T h := by
      apply ConcreteCategory.hom_ext
      intro s
      exact a.naturality (hj.functor.map h.unop).le _ s }
  map_zero W := a.map_zero _ _
  map_smul W b s := a.map_smul _ _ b s

theorem LocalHom.onOpen_injective {L M : Action.{u,u,u} O} {V : Opens X}
    {Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    (hV : hj.functor.obj ⊤ ≤ V) (hV' : V ≤ hj.functor.obj ⊤) :
    Function.Injective (fun a : LocalHom L M V => a.onOpen O hj hV) := by
  intro a b hab
  apply LocalHom.ext
  intro W h s
  apply (M.openRestrictionEquiv hj W (h.trans hV')).injective
  change M.restrict (hj.isOpenMap.adjunction.counit.app W).le (a.app W h s) =
    M.restrict (hj.isOpenMap.adjunction.counit.app W).le (b.app W h s)
  refine (a.naturality (hj.isOpenMap.adjunction.counit.app W).le h s).symm.trans ?_
  refine Eq.trans ?_ (b.naturality (hj.isOpenMap.adjunction.counit.app W).le h s)
  exact congrArg (fun q : L.onOpen hj ⟶ M.onOpen hj =>
    q.hom.app (op ((Opens.map j).obj W))
      (L.restrict (hj.isOpenMap.adjunction.counit.app W).le s)) hab

/-- Native linear maps extend uniquely to the ambient subopen presentation
on the image of an open embedding. -/
def LocalHom.ofOnOpen {L M : Action.{u,u,u} O}
    {Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    (f : L.onOpen hj ⟶ M.onOpen hj) : LocalHom L M (hj.functor.obj ⊤) where
  app W h s := (M.openRestrictionEquiv hj W h).symm
    (f.hom.app (op ((Opens.map j).obj W)) (L.openRestrictionEquiv hj W h s))
  naturality {V W} h hW s := by
    apply (M.openRestrictionEquiv hj V (h.trans hW)).injective
    change M.openRestrictionEquiv hj V (h.trans hW)
      ((M.openRestrictionEquiv hj V (h.trans hW)).symm (f.hom.app _
        (L.openRestrictionEquiv hj V (h.trans hW) (L.restrict h s)))) =
      M.openRestrictionEquiv hj V (h.trans hW)
        (M.restrict h ((M.openRestrictionEquiv hj W hW).symm
          (f.hom.app _ (L.openRestrictionEquiv hj W hW s))))
    rw [Equiv.apply_symm_apply, M.openRestrictionEquiv_naturality hj h hW,
      Equiv.apply_symm_apply, L.openRestrictionEquiv_naturality hj h hW]
    exact f.naturality ((Opens.map j).map (homOfLE h)).le _
  map_zero W h := by
    apply (M.openRestrictionEquiv hj W h).injective
    change M.openRestrictionEquiv hj W h ((M.openRestrictionEquiv hj W h).symm
      (f.hom.app _ (L.openRestrictionEquiv hj W h (L.zero W)))) = _
    rw [Equiv.apply_symm_apply]
    exact (congrArg (f.hom.app _) (L.restrict_zero (hj.isOpenMap.adjunction.counit.app W))).trans
      ((f.map_zero _).trans (M.restrict_zero (hj.isOpenMap.adjunction.counit.app W)).symm)
  map_smul W h a s := by
    apply (M.openRestrictionEquiv hj W h).injective
    change M.openRestrictionEquiv hj W h ((M.openRestrictionEquiv hj W h).symm
      (f.hom.app _ (L.openRestrictionEquiv hj W h (L.smul W a s)))) = _
    rw [Equiv.apply_symm_apply]
    refine (congrArg (f.hom.app _)
      (L.restrict_smul (hj.isOpenMap.adjunction.counit.app W) a s)).trans ?_
    refine (f.map_smul _ _ _).trans ?_
    refine Eq.trans ?_ (M.restrict_smul (hj.isOpenMap.adjunction.counit.app W) a
      ((M.openRestrictionEquiv hj W h).symm
        (f.hom.app _ (L.openRestrictionEquiv hj W h s)))).symm
    exact congrArg (M.smul _ _) ((M.openRestrictionEquiv hj W h).apply_symm_apply _).symm

theorem LocalHom.onOpen_ofOnOpen {L M : Action.{u,u,u} O}
    {Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    (f : L.onOpen hj ⟶ M.onOpen hj) : (LocalHom.ofOnOpen O hj f).onOpen O hj le_rfl = f := by
  apply Action.Hom.ext
  intro V s
  let hV := (hj.functor.map (homOfLE (show V ≤ ⊤ from le_top))).le
  apply (M.openRestrictionEquiv hj (hj.functor.obj V) hV).injective
  change M.openRestrictionEquiv hj (hj.functor.obj V) hV
    ((M.openRestrictionEquiv hj (hj.functor.obj V) hV).symm (f.hom.app _
      (L.openRestrictionEquiv hj (hj.functor.obj V) hV s))) = _
  rw [Equiv.apply_symm_apply]
  exact f.naturality (Opens.map_functor_eq' j hj V).le s

def LocalHom.openEquiv {L M : Action.{u,u,u} O}
    {Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j) :
    LocalHom L M (hj.functor.obj ⊤) ≃ (L.onOpen hj ⟶ M.onOpen hj) where
  toFun a := a.onOpen O hj le_rfl
  invFun := LocalHom.ofOnOpen O hj
  left_inv a := (LocalHom.onOpen_injective O hj le_rfl le_rfl)
    (LocalHom.onOpen_ofOnOpen O hj (a.onOpen O hj le_rfl))
  right_inv := LocalHom.onOpen_ofOnOpen O hj

def LocalHom.nativeEquiv {L M : Action.{u,u,u} O} (V : Opens X) :
    LocalHom L M V ≃ (L.onOpen V.isOpenEmbedding ⟶ M.onOpen V.isOpenEmbedding) where
  toFun a := a.onOpen O V.isOpenEmbedding (by simp)
  invFun f := {
    app W h := (LocalHom.ofOnOpen O V.isOpenEmbedding f).app W (by simpa using h)
    naturality h hW s := (LocalHom.ofOnOpen O V.isOpenEmbedding f).naturality h (by simpa using hW) s
    map_zero W h := (LocalHom.ofOnOpen O V.isOpenEmbedding f).map_zero W (by simpa using h)
    map_smul W h a s := (LocalHom.ofOnOpen O V.isOpenEmbedding f).map_smul W (by simpa using h) a s }
  left_inv a := by
    apply LocalHom.onOpen_injective O V.isOpenEmbedding (by simp) (by simp)
    exact LocalHom.onOpen_ofOnOpen O V.isOpenEmbedding _
  right_inv f := LocalHom.onOpen_ofOnOpen O V.isOpenEmbedding f

def Action.openUnitLocal (A : Action.{u,u,u} O) (V : Opens X) :
    LocalHom A ((A.onOpen V.isOpenEmbedding).openDirectImage V.isOpenEmbedding O) V :=
  (A.openUnit V.isOpenEmbedding).local V

theorem Action.openUnitLocal_bijective (A : Action.{u,u,u} O) (V W : Opens X) (h : W ≤ V) :
    Function.Bijective ((A.openUnitLocal O V).app W h) := by
  apply A.openUnit_bijective V.isOpenEmbedding
  simpa only [Opens.isOpenEmbedding_obj_top] using h

def Action.openUnitLocalInverse (A : Action.{u,u,u} O) (V : Opens X) :
    LocalHom ((A.onOpen V.isOpenEmbedding).openDirectImage V.isOpenEmbedding O) A V :=
  (A.openUnitLocal O V).inverse (A.openUnitLocal_bijective O V)

@[simp] theorem Action.openUnitLocal_inverse (A : Action.{u,u,u} O)
    (V W : Opens X) (h : W ≤ V) (s) :
    (A.openUnitLocal O V).app W h ((A.openUnitLocalInverse O V).app W h s) = s :=
  LocalHom.app_inverse _ _ W h s

@[simp] theorem Action.openUnitLocalInverse_unit (A : Action.{u,u,u} O)
    (V W : Opens X) (h : W ≤ V) (s) :
    (A.openUnitLocalInverse O V).app W h ((A.openUnitLocal O V).app W h s) = s :=
  LocalHom.inverse_app _ _ W h s

/-- Local scalar actions in ambient direct-image presentation. Transition maps
are specified on actual common subopens, and their inverse laws follow from
the identity and cocycle equations. Native open actions supply this presentation
through `Action.openDirectImage`. -/
structure OpenActionData where
  localAction : ι → Action.{u,u,u} O
  transition (i j : ι) : LocalHom (localAction j) (localAction i) (U i ⊓ U j)
  identity (i : ι) (V : Opens X) (h : V ≤ U i) (s) :
    (transition i i).app V (le_inf h h) s = s
  cocycle (i j k : ι) (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k) (s) :
    (transition i j).app V (le_inf hi hj) ((transition j k).app V (le_inf hj hk) s) =
      (transition i k).app V (le_inf hi hk) s

namespace OpenActionData
variable {O U} (d : OpenActionData O U)

/-- Local sections retain the transition equations on every overlap. -/
def Carrier (W : Opens X) :=
  {s : ∀ i, (d.localAction i).Sections (W ⊓ U i) //
    ∀ i j (V : Opens X) (hW : V ≤ W) (hi : V ≤ U i) (hj : V ≤ U j),
      (d.localAction i).restrict (le_inf hW hi) (s i) =
        (d.transition i j).app V (le_inf hi hj)
          ((d.localAction j).restrict (le_inf hW hj) (s j))}

@[ext] theorem carrier_ext {W : Opens X} {s t : d.Carrier W}
    (h : ∀ i, s.val i = t.val i) : s = t := Subtype.ext (funext h)

def restrict {V W : Opens X} (h : V ≤ W) (s : d.Carrier W) : d.Carrier V :=
  ⟨fun i => (d.localAction i).restrict (inf_le_inf h le_rfl) (s.val i), by
    intro i j T hT hi hj
    rw [Action.restrict_restrict, Action.restrict_restrict]
    exact s.property i j T (hT.trans h) hi hj⟩

@[simp] theorem restrict_refl {V : Opens X} (s : d.Carrier V) : d.restrict le_rfl s = s := by
  apply carrier_ext
  intro i
  exact (d.localAction i).restrict_refl _ _

theorem restrict_restrict {V W T : Opens X} (h : V ≤ W) (k : W ≤ T)
    (s : d.Carrier T) : d.restrict h (d.restrict k s) = d.restrict (h.trans k) s := by
  apply carrier_ext
  intro i
  exact (d.localAction i).restrict_restrict _ _ _

def presheaf : TopCat.Presheaf (Type u) X where
  obj W := d.Carrier W.unop
  map i := TypeCat.ofHom (d.restrict i.unop.le)
  map_id _ := ConcreteCategory.hom_ext _ _ fun s => d.restrict_refl s
  map_comp i j := ConcreteCategory.hom_ext _ _ fun s =>
    (d.restrict_restrict j.unop.le i.unop.le s).symm

section Gluing
variable {κ : Type u} (W : κ → Opens X) (s : ∀ a, d.Carrier (W a))
    (hs : TopCat.Presheaf.IsCompatible d.presheaf W s)

include hs in
private theorem component_compatible (i : ι) :
    TopCat.Presheaf.IsCompatible (d.localAction i).sheaf.1 (fun a => W a ⊓ U i)
      (fun a => (s a).val i) := by
  intro a b
  have hh := congrArg (fun z : d.Carrier (W a ⊓ W b) => z.val i) (hs a b)
  let T := (W a ⊓ U i) ⊓ (W b ⊓ U i)
  let k : T ≤ (W a ⊓ W b) ⊓ U i :=
    le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)
  have hh' := congrArg ((d.localAction i).restrict k) hh
  change (d.localAction i).restrict k ((d.localAction i).restrict _ _) =
    (d.localAction i).restrict k ((d.localAction i).restrict _ _) at hh'
  change (d.localAction i).restrict inf_le_left ((s a).val i) =
    (d.localAction i).restrict inf_le_right ((s b).val i)
  simpa only [Action.restrict_restrict] using hh'

private theorem component_cover (i : ι) :
    (⨆ a, W a) ⊓ U i ≤ ⨆ a, W a ⊓ U i := by
  rintro x ⟨hx, hi⟩
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
  exact Opens.mem_iSup.mpr ⟨a, ha, hi⟩

include hs in
private theorem exists_component (i : ι) :
    ∃! c : (d.localAction i).Sections ((⨆ a, W a) ⊓ U i),
      ∀ a, (d.localAction i).restrict (inf_le_inf (le_iSup W a) le_rfl) c = (s a).val i := by
  exact (d.localAction i).sheaf.existsUnique_gluing' (fun a => W a ⊓ U i) ((⨆ a, W a) ⊓ U i)
    (fun a => homOfLE (inf_le_inf (le_iSup W a) le_rfl))
    (component_cover W i) (fun a => (s a).val i) (component_compatible d W s hs i)

private def gluedComponent (i : ι) : (d.localAction i).Sections ((⨆ a, W a) ⊓ U i) :=
  (exists_component d W s hs i).choose

private theorem restrict_gluedComponent (i : ι) (a : κ) (T : Opens X)
    (hW : T ≤ W a) (hi : T ≤ U i) :
    (d.localAction i).restrict (le_inf (hW.trans (le_iSup W a)) hi) (gluedComponent d W s hs i) =
      (d.localAction i).restrict (le_inf hW hi) ((s a).val i) := by
  have hh := (exists_component d W s hs i).choose_spec.1 a
  have hh' := congrArg ((d.localAction i).restrict (le_inf hW hi)) hh
  simpa only [Action.restrict_restrict, gluedComponent] using hh'

private def gluedSection : d.Carrier (⨆ a, W a) :=
  ⟨gluedComponent d W s hs, by
    intro i j V hV hi hj
    apply (d.localAction i).sheaf.eq_of_locally_eq' (fun a => V ⊓ W a) V
      (fun _ => homOfLE inf_le_left) (by
        intro x hx
        obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (hV hx)
        exact Opens.mem_iSup.mpr ⟨a, hx, ha⟩)
    intro a
    change (d.localAction i).restrict inf_le_left ((d.localAction i).restrict _ _) =
      (d.localAction i).restrict inf_le_left ((d.transition i j).app V (le_inf hi hj)
        ((d.localAction j).restrict _ _))
    rw [Action.restrict_restrict, ← (d.transition i j).naturality, Action.restrict_restrict]
    rw [restrict_gluedComponent d W s hs i a (V ⊓ W a) inf_le_right (inf_le_left.trans hi),
      restrict_gluedComponent d W s hs j a (V ⊓ W a) inf_le_right (inf_le_left.trans hj)]
    exact (s a).property i j _ inf_le_right (inf_le_left.trans hi) (inf_le_left.trans hj)⟩

private theorem gluedSection_restrict (a : κ) :
    d.restrict (le_iSup W a) (gluedSection d W s hs) = s a := by
  apply carrier_ext
  intro i
  exact (exists_component d W s hs i).choose_spec.1 a

private theorem gluedSection_unique (t : d.Carrier (⨆ a, W a))
    (ht : ∀ a, d.restrict (le_iSup W a) t = s a) : t = gluedSection d W s hs := by
  apply carrier_ext
  intro i
  apply (exists_component d W s hs i).choose_spec.2
  intro a
  exact congrArg (fun z : d.Carrier (W a) => z.val i) (ht a)

end Gluing

/-- Effectivity of the compatible-section carrier is derived from the local
carrier sheaves, before scalar operations or local freeness are imposed. -/
theorem isSheaf : d.presheaf.IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mpr
  intro κ W s hs
  exact ⟨gluedSection d W s hs, gluedSection_restrict d W s hs,
    gluedSection_unique d W s hs⟩

def sheaf : TopCat.Sheaf (Type u) X := ⟨d.presheaf, d.isSheaf⟩

def zero (W : Opens X) : d.Carrier W :=
  ⟨fun i => (d.localAction i).zero (W ⊓ U i), by
    intro i j V hV hi hj
    rw [Action.restrict, Action.restrict, Action.restrict_zero, Action.restrict_zero,
      (d.transition i j).map_zero]⟩

def smul (W : Opens X) (a : O.1.obj (op W)) (s : d.Carrier W) : d.Carrier W :=
  ⟨fun i => (d.localAction i).smul (W ⊓ U i) (BandLine.Cocycle.res inf_le_left a) (s.val i), by
    intro i j V hV hi hj
    simp only [Action.restrict, Action.restrict_smul]
    change (d.localAction i).smul V
      (BandLine.Cocycle.res (le_inf hV hi) (BandLine.Cocycle.res inf_le_left a))
      ((d.localAction i).restrict (le_inf hV hi) (s.val i)) =
      (d.transition i j).app V (le_inf hi hj) ((d.localAction j).smul V
        (BandLine.Cocycle.res (le_inf hV hj) (BandLine.Cocycle.res inf_le_left a))
        ((d.localAction j).restrict (le_inf hV hj) (s.val j)))
    rw [BandLine.Cocycle.res_res, BandLine.Cocycle.res_res, (d.transition i j).map_smul,
      s.property i j V hV hi hj]⟩

/-- Pointed scalar operations descend componentwise; transition linearity
proves compatibility, and every action law follows from the local laws. -/
def action : Action.{u,u,u} O where
  sheaf := d.sheaf
  zero := d.zero
  smul := d.smul
  one_smul W s := by
    apply carrier_ext
    intro i
    change (d.localAction i).smul _ (BandLine.Cocycle.res inf_le_left 1) (s.val i) = s.val i
    rw [map_one, Action.one_smul]
  mul_smul W a b s := by
    apply carrier_ext
    intro i
    change (d.localAction i).smul _ (BandLine.Cocycle.res inf_le_left (a * b)) (s.val i) =
      (d.localAction i).smul _ (BandLine.Cocycle.res inf_le_left a)
        ((d.localAction i).smul _ (BandLine.Cocycle.res inf_le_left b) (s.val i))
    rw [map_mul, Action.mul_smul]
  zero_smul W s := by
    apply carrier_ext
    intro i
    change (d.localAction i).smul _ (BandLine.Cocycle.res inf_le_left 0) (s.val i) = _
    rw [map_zero]
    exact (d.localAction i).zero_smul _ _
  smul_zero W a := by apply carrier_ext; intro i; exact (d.localAction i).smul_zero _ _
  restrict_zero h := by apply carrier_ext; intro i; exact (d.localAction i).restrict_zero _
  restrict_smul h a s := by
    apply carrier_ext
    intro i
    change (d.localAction i).restrict (inf_le_inf h.le le_rfl)
      ((d.localAction i).smul _ (BandLine.Cocycle.res inf_le_left a) (s.val i)) = _
    rw [Action.restrict, Action.restrict_smul]
    change (d.localAction i).smul _
      (BandLine.Cocycle.res (inf_le_inf h.le le_rfl) (BandLine.Cocycle.res inf_le_left a)) _ =
      (d.localAction i).smul _ (BandLine.Cocycle.res inf_le_left (BandLine.Cocycle.res h.le a)) _
    rw [BandLine.Cocycle.res_res, BandLine.Cocycle.res_res]
    rfl

def projection (i : ι) : LocalHom d.action (d.localAction i) (U i) where
  app W hi s := (d.localAction i).restrict (le_inf le_rfl hi) (s.val i)
  naturality h hi s := by
    change (d.localAction i).restrict _ ((d.localAction i).restrict _ (s.val i)) =
      (d.localAction i).restrict _ ((d.localAction i).restrict _ (s.val i))
    rw [Action.restrict_restrict, Action.restrict_restrict]
  map_zero W hi := (d.localAction i).restrict_zero _
  map_smul W hi a s := by
    change (d.localAction i).restrict (le_inf le_rfl hi)
      ((d.localAction i).smul _ (BandLine.Cocycle.res inf_le_left a) (s.val i)) = _
    rw [Action.restrict, Action.restrict_smul]
    change (d.localAction i).smul W
      (BandLine.Cocycle.res (le_inf le_rfl hi) (BandLine.Cocycle.res inf_le_left a)) _ = _
    rw [BandLine.Cocycle.res_res, BandLine.Cocycle.res_refl]

/-- A section on one chart determines its compatible tuple on every other
chart by the given transition maps. -/
def fromLocal (i : ι) (W : Opens X) (hi : W ≤ U i) (s : (d.localAction i).Sections W) : d.Carrier W :=
  ⟨fun j => (d.transition j i).app (W ⊓ U j) (le_inf inf_le_right (inf_le_left.trans hi))
    ((d.localAction i).restrict inf_le_left s), by
    intro j k V hV hj hk
    rw [← (d.transition j i).naturality, ← (d.transition k i).naturality,
      Action.restrict_restrict, Action.restrict_restrict,
      d.cocycle j k i V hj hk (hV.trans hi)]⟩

def inclusion (i : ι) : LocalHom (d.localAction i) d.action (U i) where
  app := d.fromLocal i
  naturality h hi s := by
    apply carrier_ext
    intro j
    change (d.transition j i).app _ _ ((d.localAction i).restrict inf_le_left
      ((d.localAction i).restrict h s)) =
      (d.localAction j).restrict _ ((d.transition j i).app _ _
        ((d.localAction i).restrict inf_le_left s))
    rw [← (d.transition j i).naturality, Action.restrict_restrict, Action.restrict_restrict]
  map_zero W hi := by
    apply carrier_ext
    intro j
    change (d.transition j i).app _ _ ((d.localAction i).restrict inf_le_left ((d.localAction i).zero W)) = _
    rw [Action.restrict, Action.restrict_zero]
    exact (d.transition j i).map_zero _ _
  map_smul W hi a s := by
    apply carrier_ext
    intro j
    change (d.transition j i).app _ _ ((d.localAction i).restrict inf_le_left
      ((d.localAction i).smul W a s)) = _
    rw [Action.restrict, Action.restrict_smul, (d.transition j i).map_smul]
    rfl

theorem projection_inclusion (i : ι) (W : Opens X) (hi : W ≤ U i)
    (s : (d.localAction i).Sections W) :
    (d.projection i).app W hi ((d.inclusion i).app W hi s) = s := by
  change (d.localAction i).restrict (le_inf le_rfl hi)
    ((d.transition i i).app (W ⊓ U i) _ ((d.localAction i).restrict inf_le_left s)) = s
  rw [d.identity i (W ⊓ U i) inf_le_right, Action.restrict_restrict, Action.restrict_refl]

theorem inclusion_projection (i : ι) (W : Opens X) (hi : W ≤ U i) (s : d.Carrier W) :
    (d.inclusion i).app W hi ((d.projection i).app W hi s) = s := by
  apply carrier_ext
  intro j
  change (d.transition j i).app (W ⊓ U j) _
    ((d.localAction i).restrict inf_le_left ((d.localAction i).restrict (le_inf le_rfl hi) (s.val i))) = _
  rw [Action.restrict_restrict]
  have h := s.property j i (W ⊓ U j) inf_le_left inf_le_right (inf_le_left.trans hi)
  simpa only [Action.restrict_refl] using h.symm

/-- The compatible-section construction recovers each local action on the
native topology of its cover open, with both inverse maps retained. -/
def nativeRecovery (i : ι) :
    d.action.onOpen (U i).isOpenEmbedding ≅ (d.localAction i).onOpen (U i).isOpenEmbedding where
  hom := (d.projection i).onOpen O (U i).isOpenEmbedding (by simp)
  inv := (d.inclusion i).onOpen O (U i).isOpenEmbedding (by simp)
  hom_inv_id := by
    apply Action.Hom.ext
    intro V s
    exact d.inclusion_projection i ((U i).isOpenEmbedding.functor.obj V)
      (by rintro _ ⟨y, hy, rfl⟩; exact y.property) s
  inv_hom_id := by
    apply Action.Hom.ext
    intro V s
    exact d.projection_inclusion i ((U i).isOpenEmbedding.functor.obj V)
      (by rintro _ ⟨y, hy, rfl⟩; exact y.property) s

/-- All compatible local linear maps, without an invertibility assumption. -/
structure Hom (e : OpenActionData O U) where
  localMap (i : ι) : LocalHom (d.localAction i) (e.localAction i) (U i)
  compatible (i j : ι) (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j) (s) :
    (localMap i).app V hi ((d.transition i j).app V (le_inf hi hj) s) =
      (e.transition i j).app V (le_inf hi hj) ((localMap j).app V hj s)

variable {d} {e : OpenActionData O U}

def Hom.map (a : Hom d e) : d.action ⟶ e.action where
  hom := {
    app W := TypeCat.ofHom fun s => ⟨fun i => (a.localMap i).app (W.unop ⊓ U i) inf_le_right (s.val i), by
      intro i j V hV hi hj
      rw [← (a.localMap i).naturality, ← (a.localMap j).naturality,
        s.property i j V hV hi hj, a.compatible i j V hi hj]⟩
    naturality W V h := by
      apply ConcreteCategory.hom_ext
      intro s
      apply carrier_ext
      intro i
      exact (a.localMap i).naturality (inf_le_inf h.unop.le le_rfl) inf_le_right (s.val i) }
  map_zero W := by apply carrier_ext; intro i; exact (a.localMap i).map_zero _ _
  map_smul W b s := by apply carrier_ext; intro i; exact (a.localMap i).map_smul _ _ _ _

variable (d)

theorem projection_transition (i j : ι) (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j)
    (s : d.Carrier W) :
    (d.projection i).app W hi s = (d.transition i j).app W (le_inf hi hj) ((d.projection j).app W hj s) :=
  s.property i j W le_rfl hi hj

theorem inclusion_transition (i j : ι) (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j)
    (s : (d.localAction j).Sections W) :
    (d.inclusion i).app W hi ((d.transition i j).app W (le_inf hi hj) s) =
      (d.inclusion j).app W hj s := by
  apply carrier_ext
  intro k
  change (d.transition k i).app (W ⊓ U k) _
    ((d.localAction i).restrict inf_le_left ((d.transition i j).app W (le_inf hi hj) s)) = _
  rw [← (d.transition i j).naturality]
  exact d.cocycle k i j (W ⊓ U k) inf_le_right (inf_le_left.trans hi) (inf_le_left.trans hj) _

def recoverHom (g : d.action ⟶ e.action) : Hom d e where
  localMap i := {
    app W hi s := (e.projection i).app W hi (g.hom.app (op W) ((d.inclusion i).app W hi s))
    naturality h hi s := by
      rw [(d.inclusion i).naturality, g.naturality, (e.projection i).naturality]
    map_zero W hi := by rw [(d.inclusion i).map_zero, g.map_zero, (e.projection i).map_zero]
    map_smul W hi a s := by rw [(d.inclusion i).map_smul, g.map_smul, (e.projection i).map_smul] }
  compatible i j W hi hj s := by
    dsimp only
    rw [d.inclusion_transition i j W hi hj]
    exact e.projection_transition i j W hi hj _

@[ext] theorem Hom.ext {a b : Hom d e}
    (h : ∀ i W hi s, (a.localMap i).app W hi s = (b.localMap i).app W hi s) : a = b := by
  have he : a.localMap = b.localMap := by
    funext i
    exact LocalHom.ext (h i)
  cases a
  cases b
  cases he
  rfl

theorem recoverHom_map (a : Hom d e) : d.recoverHom a.map = a := by
  apply Hom.ext
  intro i W hi s
  change (e.localAction i).restrict (le_inf le_rfl hi)
    ((a.localMap i).app (W ⊓ U i) inf_le_right (((d.inclusion i).app W hi s).val i)) = _
  rw [← (a.localMap i).naturality]
  exact congrArg ((a.localMap i).app W hi) (d.projection_inclusion i W hi s)

theorem projection_component (i : ι) (W : Opens X) (s : d.Carrier W) :
    (d.projection i).app (W ⊓ U i) inf_le_right (d.restrict inf_le_left s) = s.val i := by
  change (d.localAction i).restrict (le_inf le_rfl inf_le_right)
    ((d.localAction i).restrict (inf_le_inf inf_le_left le_rfl) (s.val i)) = _
  rw [Action.restrict_restrict, Action.restrict_refl]

theorem map_recoverHom (g : d.action ⟶ e.action) : (d.recoverHom g).map = g := by
  apply Action.Hom.ext
  intro W s
  apply carrier_ext
  intro i
  change (e.projection i).app (W ⊓ U i) inf_le_right
    (g.hom.app (op (W ⊓ U i)) ((d.inclusion i).app (W ⊓ U i) inf_le_right (s.val i))) = _
  rw [← d.projection_component i W s, d.inclusion_projection i (W ⊓ U i) inf_le_right]
  have hn := g.naturality (show W ⊓ U i ≤ W from inf_le_left) s
  change g.hom.app _ (d.restrict inf_le_left s) = e.restrict inf_le_left (g.hom.app _ s) at hn
  rw [hn]
  exact e.projection_component i W (g.hom.app (op W) s)

/-- Every global linear map is uniquely recovered from its compatible local
maps, retaining noninvertible maps and every local section. -/
def homEquiv : (d.action ⟶ e.action) ≃ Hom d e where
  toFun := d.recoverHom
  invFun := Hom.map
  left_inv := d.map_recoverHom
  right_inv := d.recoverHom_map

theorem Hom.projection_map (a : Hom d e) (i : ι) (W : Opens X) (h : W ≤ U i) (s : d.Carrier W) :
    (e.projection i).app W h (a.map.hom.app (op W) s) =
      (a.localMap i).app W h ((d.projection i).app W h s) :=
  ((a.localMap i).naturality (le_inf le_rfl h) inf_le_right (s.val i)).symm

/-- Projection to every chart detects maps into a descended action. -/
theorem hom_ext {A : Action.{u,u,u} O} (g h : A ⟶ d.action)
    (he : ∀ i W hi s, (d.projection i).app W hi (g.hom.app (op W) s) =
      (d.projection i).app W hi (h.hom.app (op W) s)) : g = h := by
  apply Action.Hom.ext
  intro W s
  apply carrier_ext
  intro i
  rw [← d.projection_component i W (g.hom.app (op W) s),
    ← d.projection_component i W (h.hom.app (op W) s)]
  change (d.projection i).app _ inf_le_right (d.action.restrict inf_le_left (g.hom.app (op W) s)) =
    (d.projection i).app _ inf_le_right (d.action.restrict inf_le_left (h.hom.app (op W) s))
  rw [← g.naturality, ← h.naturality]
  exact he i _ inf_le_right _

/-- A local frame transports through the proved local recovery maps. -/
def frame (i : ι) (W : Opens X) (hi : W ≤ U i) (e : Frame (d.localAction i) W) :
    Frame d.action W where
  equiv V h := {
    toFun a := (d.inclusion i).app V (h.trans hi) (e.equiv V h a)
    invFun s := (e.equiv V h).symm ((d.projection i).app V (h.trans hi) s)
    left_inv a := by
      dsimp only
      rw [d.projection_inclusion, Equiv.symm_apply_apply]
    right_inv s := by
      dsimp only
      rw [Equiv.apply_symm_apply, d.inclusion_projection] }
  map_smul V h a b := by
    change (d.inclusion i).app V (h.trans hi) (e.equiv V h (a * b)) = _
    rw [e.map_smul, (d.inclusion i).map_smul]
    rfl
  naturality h hW a := by
    change d.action.restrict h ((d.inclusion i).app _ (hW.trans hi) (e.equiv _ hW a)) = _
    rw [← (d.inclusion i).naturality h (hW.trans hi), e.naturality h hW]
    rfl

/-- The glued action is an intrinsic line when the cover's local actions
are locally regular on their own opens. No global recovered line is assumed. -/
def line (cover : ∀ x : X, ∃ i, x ∈ U i)
    (regular : ∀ i (x : X), x ∈ U i → ∃ (V : Opens X) (_h : V ≤ U i),
      x ∈ V ∧ Nonempty (Frame (d.localAction i) V)) : BandLine.Line O where
  action := d.action
  locally_free x := by
    obtain ⟨i, hi⟩ := cover x
    obtain ⟨V, hV, hx, ⟨e⟩⟩ := regular i x hi
    exact ⟨V, hx, ⟨d.frame i V hV e⟩⟩

/-- Restrict one global action to a cover, with identity overlap maps. -/
def ofGlobal (A : Action.{u,u,u} O) : OpenActionData O U where
  localAction _ := A
  transition _ _ := Action.Hom.local (𝟙 A) _
  identity _ _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ _ := rfl

/-- The comparison sends a global section to its actual restrictions. -/
def globalToDescent (A : Action.{u,u,u} O) : A ⟶ (ofGlobal (U := U) A).action where
  hom := {
    app W := TypeCat.ofHom fun s => ⟨fun _ => A.restrict inf_le_left s, by
      intro i j V hW hi hj
      change A.restrict _ (A.restrict _ s) = A.restrict _ (A.restrict _ s)
      rw [Action.restrict_restrict, Action.restrict_restrict]⟩
    naturality V W h := by
      apply ConcreteCategory.hom_ext
      intro s
      apply carrier_ext
      intro i
      change A.restrict _ (A.restrict _ s) = A.restrict _ (A.restrict _ s)
      rw [Action.restrict_restrict, Action.restrict_restrict] }
  map_zero W := by apply carrier_ext; intro i; exact A.restrict_zero _
  map_smul W a s := by apply carrier_ext; intro i; exact A.restrict_smul _ _ _

/-- Restriction of any linear map, including zero and nonunit multipliers. -/
def globalMap {A B : Action.{u,u,u} O} (f : A ⟶ B) :
    Hom (ofGlobal (U := U) A) (ofGlobal (U := U) B) where
  localMap i := f.local (U i)
  compatible _ _ _ _ _ _ := rfl

theorem globalToDescent_naturality {A B : Action.{u,u,u} O} (f : A ⟶ B) :
    f ≫ globalToDescent (U := U) B = globalToDescent A ≫ (globalMap f).map := by
  apply Action.Hom.ext
  intro W s
  apply carrier_ext
  intro i
  exact (f.naturality inf_le_left s).symm

def descentToGlobal (A : Action.{u,u,u} O) (cover : ∀ x : X, ∃ i, x ∈ U i) :
    (ofGlobal (U := U) A).action ⟶ A :=
  LocalHom.glue (fun i => (ofGlobal (U := U) A).projection i)
    (fun i j W hi hj s => (ofGlobal (U := U) A).projection_transition i j W hi hj s) cover

/-- Recovery of the original global action, not just its local charts. -/
def globalRecovery (A : Action.{u,u,u} O) (cover : ∀ x : X, ∃ i, x ∈ U i) :
    A ≅ (ofGlobal (U := U) A).action where
  hom := globalToDescent A
  inv := descentToGlobal A cover
  hom_inv_id := by
    apply Action.Hom.ext
    intro W s
    apply A.sheaf.eq_of_locally_eq' (fun i => W ⊓ U i) W
      (fun _ => homOfLE inf_le_left) (by
        intro x hx
        obtain ⟨i, hi⟩ := cover x
        exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩)
    intro i
    change A.restrict inf_le_left
      ((descentToGlobal A cover).hom.app (op W) ((globalToDescent A).hom.app (op W) s)) = _
    rw [← (descentToGlobal A cover).naturality]
    rw [descentToGlobal, LocalHom.glue_local _ _ _ i _ inf_le_right]
    change A.restrict _ (A.restrict _ (A.restrict _ s)) = A.restrict _ s
    rw [Action.restrict_restrict, Action.restrict_restrict]
  inv_hom_id := by
    apply Action.Hom.ext
    intro W s
    apply carrier_ext
    intro i
    change A.restrict inf_le_left ((descentToGlobal A cover).hom.app (op W) s) = s.val i
    rw [← (descentToGlobal A cover).naturality]
    rw [descentToGlobal, LocalHom.glue_local _ _ _ i _ inf_le_right]
    exact (ofGlobal (U := U) A).projection_component i W s

variable {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))

/-- Restrict a descent presentation along a refinement of its opens. -/
def refine : OpenActionData O V where
  localAction a := d.localAction (r a)
  transition a b := {
    app W h := (d.transition (r a) (r b)).app W
      (le_inf ((h.trans inf_le_left).trans (hV a)) ((h.trans inf_le_right).trans (hV b)))
    naturality h hW s := (d.transition (r a) (r b)).naturality h
      (le_inf ((hW.trans inf_le_left).trans (hV a)) ((hW.trans inf_le_right).trans (hV b))) s
    map_zero W _h := (d.transition (r a) (r b)).map_zero W _
    map_smul W _h c s := (d.transition (r a) (r b)).map_smul W _ c s }
  identity a W h s := d.identity (r a) W (h.trans (hV a)) s
  cocycle a b c W ha hb hc s :=
    d.cocycle (r a) (r b) (r c) W (ha.trans (hV a)) (hb.trans (hV b)) (hc.trans (hV c)) s

def refinementLocalMap : Hom (ofGlobal (U := V) d.action) (d.refine V r hV) where
  localMap a := {
    app W h := (d.projection (r a)).app W (h.trans (hV a))
    naturality h hW s := (d.projection (r a)).naturality h (hW.trans (hV a)) s
    map_zero W h := (d.projection (r a)).map_zero W (h.trans (hV a))
    map_smul W h c s := (d.projection (r a)).map_smul W (h.trans (hV a)) c s }
  compatible a b W ha hb s := d.projection_transition (r a) (r b) W
    (ha.trans (hV a)) (hb.trans (hV b)) s

def refinementMap : d.action ⟶ (d.refine V r hV).action :=
  globalToDescent d.action ≫ (d.refinementLocalMap V r hV).map

def Hom.refine {d : OpenActionData O U} (a : Hom d e) : Hom (d.refine V r hV) (e.refine V r hV) where
  localMap b := {
    app W h := (a.localMap (r b)).app W (h.trans (hV b))
    naturality h hW s := (a.localMap (r b)).naturality h (hW.trans (hV b)) s
    map_zero W h := (a.localMap (r b)).map_zero W (h.trans (hV b))
    map_smul W h c s := (a.localMap (r b)).map_smul W (h.trans (hV b)) c s }
  compatible b c W hb hc s := a.compatible (r b) (r c) W (hb.trans (hV b)) (hc.trans (hV c)) s

theorem refinement_projection (a : κ) (W : Opens X) (h : W ≤ V a) (s : d.Carrier W) :
    ((d.refine V r hV).projection a).app W h ((d.refinementMap V r hV).hom.app (op W) s) =
      (d.projection (r a)).app W (h.trans (hV a)) s := by
  change (d.localAction (r a)).restrict (le_inf le_rfl h)
    ((d.projection (r a)).app (W ⊓ V a) (inf_le_right.trans (hV a))
      (d.action.restrict inf_le_left s)) = _
  rw [← (d.projection (r a)).naturality (le_inf le_rfl h) (inf_le_right.trans (hV a)),
    Action.restrict_restrict, Action.restrict_refl]

theorem projection_bijective (i : ι) (W : Opens X) (h : W ≤ U i) :
    Function.Bijective ((d.projection i).app W h) := by
  constructor
  · intro s t he
    rw [← d.inclusion_projection i W h s, ← d.inclusion_projection i W h t, he]
  · intro s
    exact ⟨(d.inclusion i).app W h s, d.projection_inclusion i W h s⟩

theorem refinementMap_naturality (a : Hom d e) :
    a.map ≫ e.refinementMap V r hV = d.refinementMap V r hV ≫ (a.refine V r hV).map := by
  apply (e.refine V r hV).hom_ext
  intro b W h s
  change ((e.refine V r hV).projection b).app W h
    ((e.refinementMap V r hV).hom.app (op W) (a.map.hom.app (op W) s)) =
      ((e.refine V r hV).projection b).app W h
        ((a.refine V r hV).map.hom.app (op W) ((d.refinementMap V r hV).hom.app (op W) s))
  rw [e.refinement_projection, Hom.projection_map, Hom.projection_map]
  change (a.localMap (r b)).app W (h.trans (hV b)) ((d.projection (r b)).app W (h.trans (hV b)) s) =
    (a.localMap (r b)).app W (h.trans (hV b))
      (((d.refine V r hV).projection b).app W h ((d.refinementMap V r hV).hom.app (op W) s))
  rw [d.refinement_projection]

/-- Refining a covering presentation does not change the recovered action. -/
def refinementIso (cover : ∀ x : X, ∃ a, x ∈ V a) :
    d.action ≅ (d.refine V r hV).action :=
  LocalHom.isoOfLocallyBijective (d.refinementMap V r hV) (by
    intro a W h
    constructor
    · intro s t he
      apply (d.projection_bijective (r a) W (h.trans (hV a))).injective
      rw [← d.refinement_projection V r hV a W h s,
        ← d.refinement_projection V r hV a W h t, he]
    · intro t
      obtain ⟨s, hs⟩ := (d.projection_bijective (r a) W (h.trans (hV a))).surjective
        (((d.refine V r hV).projection a).app W h t)
      refine ⟨s, ?_⟩
      apply ((d.refine V r hV).projection_bijective a W h).injective
      rw [d.refinement_projection V r hV a W h s]
      exact hs) cover

theorem refinementMap_id : d.refinementMap U id (fun _ => le_rfl) = 𝟙 d.action := by
  apply d.hom_ext
  intro i W h s
  exact d.refinement_projection U id (fun _ => le_rfl) i W h s

theorem refinementMap_comp {τ : Type u} (W : τ → Opens X) (q : τ → κ)
    (hW : ∀ a, W a ≤ V (q a)) :
    d.refinementMap V r hV ≫ (d.refine V r hV).refinementMap W q hW =
      d.refinementMap W (r ∘ q) (fun a => (hW a).trans (hV (q a))) := by
  apply (d.refine W (r ∘ q) (fun a => (hW a).trans (hV (q a)))).hom_ext
  intro a T h s
  change (((d.refine V r hV).refine W q hW).projection a).app T h
    (((d.refine V r hV).refinementMap W q hW).hom.app (op T)
      ((d.refinementMap V r hV).hom.app (op T) s)) = _
  rw [(d.refine V r hV).refinement_projection W q hW,
    d.refinement_projection V r hV]
  exact (d.refinement_projection W (r ∘ q) (fun a => (hW a).trans (hV (q a))) a T h s).symm

theorem refine_regular
    (regular : ∀ i (x : X), x ∈ U i → ∃ (W : Opens X) (_h : W ≤ U i),
      x ∈ W ∧ Nonempty (Frame (d.localAction i) W)) :
    ∀ a (x : X), x ∈ V a → ∃ (W : Opens X) (_h : W ≤ V a),
      x ∈ W ∧ Nonempty (Frame ((d.refine V r hV).localAction a) W) := by
  intro a x hx
  obtain ⟨W, hW, hxW, ⟨e⟩⟩ := regular (r a) x (hV a hx)
  exact ⟨W ⊓ V a, inf_le_right, ⟨hxW, hx⟩, ⟨e.restrict inf_le_left⟩⟩

/-- Intrinsic line descent commutes with cover refinement, including exact
finite nullity by the general isomorphism reflection theorem. -/
def refinementLineIso (cover : ∀ x : X, ∃ i, x ∈ U i)
    (coverV : ∀ x : X, ∃ a, x ∈ V a)
    (regular : ∀ i (x : X), x ∈ U i → ∃ (W : Opens X) (_h : W ≤ U i),
      x ∈ W ∧ Nonempty (Frame (d.localAction i) W)) :
    d.line cover regular ≅ (d.refine V r hV).line coverV (d.refine_regular V r hV regular) where
  hom := (d.refinementIso V r hV coverV).hom
  inv := (d.refinementIso V r hV coverV).inv
  hom_inv_id := (d.refinementIso V r hV coverV).hom_inv_id
  inv_hom_id := (d.refinementIso V r hV coverV).inv_hom_id

end OpenActionData
/-- Descent input with genuinely native local carrier/scalar sites. Overlap
maps act on every ambient common subopen through the explicit direct-image
scalar presentation; they do not identify source and target scalars by fiat. -/
structure NativeOpenActionData where
  localAction (i : ι) : Action.{u,u,u} (BandScalarSheaf.onOpen (U i).isOpenEmbedding O)
  transition (i j : ι) : LocalHom
    ((localAction j).openDirectImage (U j).isOpenEmbedding O)
    ((localAction i).openDirectImage (U i).isOpenEmbedding O) (U i ⊓ U j)
  identity (i : ι) (V : Opens X) (h : V ≤ U i) (s) :
    (transition i i).app V (le_inf h h) s = s
  cocycle (i j k : ι) (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k) (s) :
    (transition i j).app V (le_inf hi hj) ((transition j k).app V (le_inf hj hk) s) =
      (transition i k).app V (le_inf hi hk) s

namespace NativeOpenActionData
variable {O U} (d : NativeOpenActionData O U)

/-- Restriction of a global action to actual native cover opens. Overlap
maps transport through the proved local restriction equivalences. -/
def ofGlobal (A : Action.{u,u,u} O) : NativeOpenActionData O U where
  localAction i := A.onOpen (U i).isOpenEmbedding
  transition i j := {
    app W h s := (A.openUnitLocal O (U i)).app W (h.trans inf_le_left)
      ((A.openUnitLocalInverse O (U j)).app W (h.trans inf_le_right) s)
    naturality {V W} h hW s := by
      rw [(A.openUnitLocalInverse O (U j)).naturality h (hW.trans inf_le_right),
        (A.openUnitLocal O (U i)).naturality h (hW.trans inf_le_left)]
    map_zero W h := by
      rw [(A.openUnitLocalInverse O (U j)).map_zero,
        (A.openUnitLocal O (U i)).map_zero]
    map_smul W h a s := by
      rw [(A.openUnitLocalInverse O (U j)).map_smul,
        (A.openUnitLocal O (U i)).map_smul] }
  identity i W h s := A.openUnitLocal_inverse O (U i) W h s
  cocycle i j k W hi hj hk s := by
    dsimp only
    rw [A.openUnitLocalInverse_unit O (U j) W hj]

def toAmbient : OpenActionData O U where
  localAction i := (d.localAction i).openDirectImage (U i).isOpenEmbedding O
  transition := d.transition
  identity := d.identity
  cocycle := d.cocycle

def action : Action.{u,u,u} O := d.toAmbient.action

def globalComparison (A : Action.{u,u,u} O) :
    OpenActionData.Hom (OpenActionData.ofGlobal (U := U) A) (ofGlobal (U := U) A).toAmbient where
  localMap i := A.openUnitLocal O (U i)
  compatible i j W hi hj s := by
    change (A.openUnitLocal O (U i)).app W hi s =
      (A.openUnitLocal O (U i)).app W hi
        ((A.openUnitLocalInverse O (U j)).app W hj ((A.openUnitLocal O (U j)).app W hj s))
    rw [A.openUnitLocalInverse_unit]

def globalComparisonInverse (A : Action.{u,u,u} O) :
    OpenActionData.Hom (ofGlobal (U := U) A).toAmbient (OpenActionData.ofGlobal (U := U) A) where
  localMap i := A.openUnitLocalInverse O (U i)
  compatible i j W hi hj s := by
    change (A.openUnitLocalInverse O (U i)).app W hi
      ((A.openUnitLocal O (U i)).app W hi ((A.openUnitLocalInverse O (U j)).app W hj s)) = _
    rw [A.openUnitLocalInverse_unit]
    rfl

/-- Native restriction and ambient restriction presentations descend to
isomorphic global actions, with both comparisons constructed pointwise. -/
def globalComparisonIso (A : Action.{u,u,u} O) :
    (OpenActionData.ofGlobal (U := U) A).action ≅ (ofGlobal (U := U) A).action where
  hom := (globalComparison A).map
  inv := (globalComparisonInverse A).map
  hom_inv_id := by
    apply Action.Hom.ext
    intro W s
    apply OpenActionData.carrier_ext
    intro i
    exact A.openUnitLocalInverse_unit O (U i) (W ⊓ U i) inf_le_right (s.val i)
  inv_hom_id := by
    apply Action.Hom.ext
    intro W s
    apply OpenActionData.carrier_ext
    intro i
    exact A.openUnitLocal_inverse O (U i) (W ⊓ U i) inf_le_right (s.val i)

/-- Descending the actual native restrictions recovers the original action. -/
def globalRecovery (A : Action.{u,u,u} O) (cover : ∀ x : X, ∃ i, x ∈ U i) :
    A ≅ (ofGlobal (U := U) A).action :=
  OpenActionData.globalRecovery A cover ≪≫ globalComparisonIso A

/-- Native restriction of every global map, expressed on common ambient
subopens via the derived local restriction equivalences. -/
def globalMap {A B : Action.{u,u,u} O} (f : A ⟶ B) :
    OpenActionData.Hom (ofGlobal (U := U) A).toAmbient (ofGlobal (U := U) B).toAmbient where
  localMap i := {
    app W h s := (B.openUnitLocal O (U i)).app W h
      (f.hom.app (op W) ((A.openUnitLocalInverse O (U i)).app W h s))
    naturality h hW s := by
      dsimp only [toAmbient, ofGlobal]
      rw [(A.openUnitLocalInverse O (U i)).naturality h hW, f.naturality,
        (B.openUnitLocal O (U i)).naturality h hW]
    map_zero W h := by
      dsimp only [toAmbient, ofGlobal]
      rw [(A.openUnitLocalInverse O (U i)).map_zero, f.map_zero,
        (B.openUnitLocal O (U i)).map_zero]
    map_smul W h a s := by
      dsimp only [toAmbient, ofGlobal]
      rw [(A.openUnitLocalInverse O (U i)).map_smul, f.map_smul,
        (B.openUnitLocal O (U i)).map_smul] }
  compatible i j W hi hj s := by
    change (B.openUnitLocal O (U i)).app W hi
      (f.hom.app (op W) ((A.openUnitLocalInverse O (U i)).app W hi
        ((A.openUnitLocal O (U i)).app W hi ((A.openUnitLocalInverse O (U j)).app W hj s)))) =
      (B.openUnitLocal O (U i)).app W hi
        ((B.openUnitLocalInverse O (U j)).app W hj
          ((B.openUnitLocal O (U j)).app W hj
            (f.hom.app (op W) ((A.openUnitLocalInverse O (U j)).app W hj s))))
    rw [A.openUnitLocalInverse_unit, B.openUnitLocalInverse_unit]

theorem globalMap_local {A B : Action.{u,u,u} O} (f : A ⟶ B) (i : ι) :
    (globalMap (U := U) f).localMap i =
      (Action.Hom.openDirectImage (U i).isOpenEmbedding O
        (f.onOpen (U i).isOpenEmbedding)).local (U i) := by
  apply LocalHom.ext
  intro W hW s
  change B.restrict ((U i).isOpenEmbedding.isOpenMap.adjunction.counit.app W).le
    (f.hom.app (op W) ((A.openUnitLocalInverse O (U i)).app W hW s)) =
      _
  exact (f.naturality ((U i).isOpenEmbedding.isOpenMap.adjunction.counit.app W).le
    ((A.openUnitLocalInverse O (U i)).app W hW s)).symm.trans
      (congrArg (fun t => f.hom.app _ t) (A.openUnitLocal_inverse O (U i) W hW s))

theorem globalRecovery_naturality {A B : Action.{u,u,u} O} (f : A ⟶ B)
    (cover : ∀ x : X, ∃ i, x ∈ U i) :
    f ≫ (globalRecovery B cover).hom = (globalRecovery A cover).hom ≫ (globalMap f).map := by
  apply Action.Hom.ext
  intro W s
  apply OpenActionData.carrier_ext
  intro i
  change (B.openUnitLocal O (U i)).app (W ⊓ U i) inf_le_right
    (B.restrict inf_le_left (f.hom.app (op W) s)) =
    (B.openUnitLocal O (U i)).app (W ⊓ U i) inf_le_right
      (f.hom.app (op (W ⊓ U i)) ((A.openUnitLocalInverse O (U i)).app _ inf_le_right
        ((A.openUnitLocal O (U i)).app _ inf_le_right (A.restrict inf_le_left s))))
  rw [A.openUnitLocalInverse_unit, f.naturality]

/-- The constructed global action recovers each original native local action,
including its scalar operations and both inverse maps. -/
def recovery (i : ι) : d.action.onOpen (U i).isOpenEmbedding ≅ d.localAction i :=
  d.toAmbient.nativeRecovery i ≪≫ (d.localAction i).openDirectImageRecovery (U i).isOpenEmbedding O

/-- Local regularity is imposed only on the original native local actions. -/
def IsLocallyRegular : Prop := ∀ i (x : (Opens.toTopCat X).obj (U i)),
  ∃ V : Opens ((Opens.toTopCat X).obj (U i)), x ∈ V ∧ Nonempty (Frame (d.localAction i) V)

def localLine (h : d.IsLocallyRegular) (i : ι) :
    BandLine.Line (BandScalarSheaf.onOpen (U i).isOpenEmbedding O) where
  action := d.localAction i
  locally_free := h i

/-- Ambient regularity follows from native frames and the checked
native-open recovery isomorphism; it is not an extra descent hypothesis. -/
theorem ambientRegular (h : d.IsLocallyRegular) (i : ι) (x : X) (hx : x ∈ U i) :
    ∃ (V : Opens X) (_hV : V ≤ U i), x ∈ V ∧ Nonempty (Frame (d.toAmbient.localAction i) V) := by
  let y : (Opens.toTopCat X).obj (U i) := ⟨x, hx⟩
  obtain ⟨V, hy, ⟨e⟩⟩ := h i y
  refine ⟨(U i).isOpenEmbedding.functor.obj V, ?_, ⟨y, hy, rfl⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact z.property
  · exact ⟨(e.mapIso ((d.localAction i).openDirectImageRecovery (U i).isOpenEmbedding O).symm).ofOnOpen
      (U i).isOpenEmbedding⟩

/-- Effective line construction from locally regular actions on actual
native cover opens, with all local transition data retained. -/
def line (cover : ∀ x : X, ∃ i, x ∈ U i) (h : d.IsLocallyRegular) : BandLine.Line O :=
  d.toAmbient.line cover (d.ambientRegular h)

/-- The constructed line recovers each original local line; exact finite
nullity is preserved and reflected by the general line-isomorphism theorem. -/
def lineRecovery (cover : ∀ x : X, ∃ i, x ∈ U i) (h : d.IsLocallyRegular) (i : ι) :
    (d.line cover h).onOpen (U i).isOpenEmbedding ≅ d.localLine h i where
  hom := (d.recovery i).hom
  inv := (d.recovery i).inv
  hom_inv_id := (d.recovery i).hom_inv_id
  inv_hom_id := (d.recovery i).inv_hom_id

theorem ofGlobal_regular (L : BandLine.Line O) : (ofGlobal (U := U) L.action).IsLocallyRegular :=
  fun i => (L.onOpen (U i).isOpenEmbedding).locally_free

/-- The global native descent recovery is an actual line isomorphism, so
finite nullity is recovered by the intrinsic line-isomorphism theorem. -/
def globalLineRecovery (L : BandLine.Line O) (cover : ∀ x : X, ∃ i, x ∈ U i) :
    L ≅ (ofGlobal (U := U) L.action).line cover (ofGlobal_regular L) where
  hom := (globalRecovery L.action cover).hom
  inv := (globalRecovery L.action cover).inv
  hom_inv_id := (globalRecovery L.action cover).hom_inv_id
  inv_hom_id := (globalRecovery L.action cover).inv_hom_id

variable (e : NativeOpenActionData O U)

/-- Native maps on a local chart and maps in its ambient presentation carry
exactly the same information, with both directions derived above. -/
def localMapEquiv (i : ι) :
    LocalHom (d.toAmbient.localAction i) (e.toAmbient.localAction i) (U i) ≃
      (d.localAction i ⟶ e.localAction i) :=
  (LocalHom.nativeEquiv O (U i)).trans
    (Iso.homCongr ((d.localAction i).openDirectImageRecovery (U i).isOpenEmbedding O)
      ((e.localAction i).openDirectImageRecovery (U i).isOpenEmbedding O))

theorem localMapEquiv_openDirectImage (i : ι) (a : d.localAction i ⟶ e.localAction i) :
    d.localMapEquiv e i
      ((Action.Hom.openDirectImage (U i).isOpenEmbedding O a).local (U i)) = a := by
  change ((d.localAction i).openDirectImageRecovery (U i).isOpenEmbedding O).inv ≫
    (Action.Hom.openDirectImage (U i).isOpenEmbedding O a).onOpen (U i).isOpenEmbedding ≫
      ((e.localAction i).openDirectImageRecovery (U i).isOpenEmbedding O).hom = a
  have hn := (openDirectImageRecoveryNatIso (U i).isOpenEmbedding O).hom.naturality a
  change (Action.Hom.openDirectImage (U i).isOpenEmbedding O a).onOpen (U i).isOpenEmbedding ≫
      ((e.localAction i).openDirectImageRecovery (U i).isOpenEmbedding O).hom =
    ((d.localAction i).openDirectImageRecovery (U i).isOpenEmbedding O).hom ≫ a at hn
  rw [hn, Iso.inv_hom_id_assoc]

theorem globalMap_native {A B : Action.{u,u,u} O} (f : A ⟶ B) (i : ι) :
    (ofGlobal (U := U) A).localMapEquiv (ofGlobal B) i ((globalMap f).localMap i) =
      f.onOpen (U i).isOpenEmbedding := by
  rw [globalMap_local]
  exact localMapEquiv_openDirectImage _ _ i _

/-- Compatible maps are actual maps on native local sites. The overlap law
uses their uniquely derived ambient presentations on common subopens. -/
structure Hom where
  localMap (i : ι) : d.localAction i ⟶ e.localAction i
  compatible (i j : ι) (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j) (s) :
    ((d.localMapEquiv e i).symm (localMap i)).app V hi ((d.transition i j).app V (le_inf hi hj) s) =
      (e.transition i j).app V (le_inf hi hj) (((d.localMapEquiv e j).symm (localMap j)).app V hj s)

variable {d e}

@[ext] theorem Hom.ext {a b : Hom d e} (h : ∀ i, a.localMap i = b.localMap i) : a = b := by
  have he : a.localMap = b.localMap := funext h
  cases a
  cases b
  cases he
  rfl

def Hom.toAmbient (a : Hom d e) : OpenActionData.Hom d.toAmbient e.toAmbient where
  localMap i := (d.localMapEquiv e i).symm (a.localMap i)
  compatible := a.compatible

def Hom.ofAmbient (a : OpenActionData.Hom d.toAmbient e.toAmbient) : Hom d e where
  localMap i := d.localMapEquiv e i (a.localMap i)
  compatible i j V hi hj s := by
    simpa only [Equiv.symm_apply_apply, NativeOpenActionData.toAmbient] using a.compatible i j V hi hj s

variable (d e)

/-- Effective recovery of every linear map from native local maps. -/
def homEquiv : (d.action ⟶ e.action) ≃ Hom d e :=
  (d.toAmbient.homEquiv (e := e.toAmbient)).trans {
    toFun := Hom.ofAmbient
    invFun := Hom.toAmbient
    left_inv a := by
      apply OpenActionData.Hom.ext
      intro i V hi s
      exact congrArg (fun q => q.app V hi s) ((d.localMapEquiv e i).symm_apply_apply (a.localMap i))
    right_inv a := Hom.ext fun i => (d.localMapEquiv e i).apply_symm_apply (a.localMap i) }

def lineHomEquiv (cover : ∀ x : X, ∃ i, x ∈ U i) (hd : d.IsLocallyRegular) (he : e.IsLocallyRegular) :
    (d.line cover hd ⟶ e.line cover he) ≃ Hom d e := d.homEquiv e

/-- Every compatible family of actual native restrictions of linear maps
comes from a unique global linear map. -/
def restrictionHomEquiv (A B : Action.{u,u,u} O)
    (cover : ∀ x : X, ∃ i, x ∈ U i) : (A ⟶ B) ≃ Hom (ofGlobal (U := U) A) (ofGlobal B) :=
  (Iso.homCongr (globalRecovery A cover) (globalRecovery B cover)).trans
    ((ofGlobal A).homEquiv (ofGlobal B))

theorem restrictionHomEquiv_apply {A B : Action.{u,u,u} O}
    (cover : ∀ x : X, ∃ i, x ∈ U i) (f : A ⟶ B) :
    restrictionHomEquiv A B cover f = Hom.ofAmbient (globalMap f) := by
  have he : Iso.homCongr (globalRecovery A cover) (globalRecovery B cover) f =
      (globalMap f).map := by
    change (globalRecovery A cover).inv ≫ f ≫ (globalRecovery B cover).hom = _
    rw [globalRecovery_naturality f cover, Iso.inv_hom_id_assoc]
  change Hom.ofAmbient ((ofGlobal A).toAmbient.recoverHom
    (Iso.homCongr (globalRecovery A cover) (globalRecovery B cover) f)) = _
  rw [he, OpenActionData.recoverHom_map]

/-- The equivalence's forward map is native restriction of the given map. -/
theorem restrictionHomEquiv_local {A B : Action.{u,u,u} O}
    (cover : ∀ x : X, ∃ i, x ∈ U i) (f : A ⟶ B) (i : ι) :
    (restrictionHomEquiv A B cover f).localMap i = f.onOpen (U i).isOpenEmbedding := by
  rw [restrictionHomEquiv_apply]
  exact globalMap_native f i

end NativeOpenActionData

namespace OpenActionData
variable {O U} (d : OpenActionData O U)

/-- Present arbitrary ambient open-action data on the native local sites.
The overlap maps retain their original scalar-linear transition. -/
def toNative : NativeOpenActionData O U where
  localAction i := (d.localAction i).onOpen (U i).isOpenEmbedding
  transition i j := {
    app W h s := ((d.localAction i).openUnitLocal O (U i)).app W (h.trans inf_le_left)
      ((d.transition i j).app W h
        (((d.localAction j).openUnitLocalInverse O (U j)).app W (h.trans inf_le_right) s))
    naturality h hW s := by
      rw [((d.localAction j).openUnitLocalInverse O (U j)).naturality h (hW.trans inf_le_right),
        (d.transition i j).naturality h hW,
        ((d.localAction i).openUnitLocal O (U i)).naturality h (hW.trans inf_le_left)]
    map_zero W h := by
      rw [((d.localAction j).openUnitLocalInverse O (U j)).map_zero,
        (d.transition i j).map_zero, ((d.localAction i).openUnitLocal O (U i)).map_zero]
    map_smul W h a s := by
      rw [((d.localAction j).openUnitLocalInverse O (U j)).map_smul,
        (d.transition i j).map_smul, ((d.localAction i).openUnitLocal O (U i)).map_smul] }
  identity i W h s := by
    dsimp only
    rw [d.identity i W h, (d.localAction i).openUnitLocal_inverse]
  cocycle i j k W hi hj hk s := by
    dsimp only
    rw [(d.localAction j).openUnitLocalInverse_unit O (U j) W hj,
      d.cocycle i j k W hi hj hk]

def toNativeComparison : Hom d d.toNative.toAmbient where
  localMap i := (d.localAction i).openUnitLocal O (U i)
  compatible i j W hi hj s := by
    change ((d.localAction i).openUnitLocal O (U i)).app W hi ((d.transition i j).app W (le_inf hi hj) s) =
      ((d.localAction i).openUnitLocal O (U i)).app W hi ((d.transition i j).app W (le_inf hi hj)
        (((d.localAction j).openUnitLocalInverse O (U j)).app W hj
          (((d.localAction j).openUnitLocal O (U j)).app W hj s)))
    rw [(d.localAction j).openUnitLocalInverse_unit]

def toNativeComparisonInverse : Hom d.toNative.toAmbient d where
  localMap i := (d.localAction i).openUnitLocalInverse O (U i)
  compatible i j W hi hj s := by
    change ((d.localAction i).openUnitLocalInverse O (U i)).app W hi
      (((d.localAction i).openUnitLocal O (U i)).app W hi ((d.transition i j).app W (le_inf hi hj)
        (((d.localAction j).openUnitLocalInverse O (U j)).app W hj s))) = _
    rw [(d.localAction i).openUnitLocalInverse_unit]

/-- Changing to the native presentation preserves the constructed action. -/
def toNativeIso : d.action ≅ d.toNative.action where
  hom := d.toNativeComparison.map
  inv := d.toNativeComparisonInverse.map
  hom_inv_id := by
    apply Action.Hom.ext
    intro W s
    apply carrier_ext
    intro i
    exact (d.localAction i).openUnitLocalInverse_unit O (U i) (W ⊓ U i) inf_le_right (s.val i)
  inv_hom_id := by
    apply Action.Hom.ext
    intro W s
    apply carrier_ext
    intro i
    exact (d.localAction i).openUnitLocal_inverse O (U i) (W ⊓ U i) inf_le_right (s.val i)

theorem toNative_regular
    (regular : ∀ i (x : X), x ∈ U i → ∃ (W : Opens X) (_h : W ≤ U i),
      x ∈ W ∧ Nonempty (Frame (d.localAction i) W)) : d.toNative.IsLocallyRegular := by
  intro i x
  obtain ⟨W, _hW, hx, ⟨e⟩⟩ := regular i x.val x.property
  refine ⟨(Opens.map (U i).inclusion').obj W, hx, ⟨e.onOpen (U i).isOpenEmbedding _ ?_⟩⟩
  rintro y ⟨z, hz, rfl⟩
  exact hz

def toNativeLineIso (cover : ∀ x : X, ∃ i, x ∈ U i)
    (regular : ∀ i (x : X), x ∈ U i → ∃ (W : Opens X) (_h : W ≤ U i),
      x ∈ W ∧ Nonempty (Frame (d.localAction i) W)) :
    d.line cover regular ≅ d.toNative.line cover (d.toNative_regular regular) where
  hom := d.toNativeIso.hom
  inv := d.toNativeIso.inv
  hom_inv_id := d.toNativeIso.hom_inv_id
  inv_hom_id := d.toNativeIso.inv_hom_id

/-- Refinement followed by native-site presentation recovers the same line. -/
def refinementNativeLineIso {κ : Type u} (V : κ → Opens X) (r : κ → ι)
    (hV : ∀ a, V a ≤ U (r a)) (cover : ∀ x : X, ∃ i, x ∈ U i)
    (coverV : ∀ x : X, ∃ a, x ∈ V a)
    (regular : ∀ i (x : X), x ∈ U i → ∃ (W : Opens X) (_h : W ≤ U i),
      x ∈ W ∧ Nonempty (Frame (d.localAction i) W)) :
    d.line cover regular ≅ (d.refine V r hV).toNative.line coverV
      ((d.refine V r hV).toNative_regular (d.refine_regular V r hV regular)) :=
  d.refinementLineIso V r hV cover coverV regular ≪≫
    (d.refine V r hV).toNativeLineIso coverV (d.refine_regular V r hV regular)

end OpenActionData
end BandScalarSheaf

namespace BandLine.Cocycle
open BandScalarSheaf
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (d : Cocycle O U)

/-- Unit-transition scalar charts are a specialization of arbitrary linear
open-action descent, with their full scalar transition retained. -/
def openActionData : BandScalarSheaf.OpenActionData O U where
  localAction _ := regular O
  transition i j := {
    app W h x := by
      change O.1.obj (op W) at x ⊢
      exact (d.transition i j W (h.trans inf_le_left) (h.trans inf_le_right) : O.1.obj (op W)) * x
    naturality {V W} h hU x := by
      change O.1.obj (op W) at x
      change _ * res h x = res h (_ * x)
      rw [map_mul, d.res_transition]
    map_zero W h := by change (_ : O.1.obj (op W)) * 0 = 0; exact mul_zero _
    map_smul W h a x := by
      change O.1.obj (op W) at x
      change _ * (a * x) = a * (_ * x)
      ac_rfl }
  identity i W h s := by
    change O.1.obj (op W) at s
    change (d.transition i i W h h : O.1.obj (op W)) * s = s
    rw [d.identity, Units.val_one, one_mul]
  cocycle i j k W hi hj hk s := by
    change O.1.obj (op W) at s
    change (d.transition i j W hi hj : O.1.obj (op W)) *
      ((d.transition j k W hj hk : O.1.obj (op W)) * s) =
        (d.transition i k W hi hk : O.1.obj (op W)) * s
    rw [← mul_assoc, ← Units.val_mul, d.cocycle]

/-- The general descent action and the direct scalar-chart action have the
same compatible sections and operations; this comparison keeps every section. -/
def actionDescentIso : d.action ≅ d.openActionData.action where
  hom := {
    hom := {
      app W := TypeCat.ofHom fun s => ⟨s.val, s.property⟩
      naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro s; rfl }
    map_zero _ := rfl
    map_smul _ _ _ := rfl }
  inv := {
    hom := {
      app W := TypeCat.ofHom fun s => ⟨s.val, s.property⟩
      naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro s; rfl }
    map_zero _ := rfl
    map_smul _ _ _ := rfl }
  hom_inv_id := Action.Hom.ext fun _ _ => rfl
  inv_hom_id := Action.Hom.ext fun _ _ => rfl

theorem chartRegular (i : ι) (x : X) (hx : x ∈ U i) :
    ∃ (V : Opens X) (_hV : V ≤ U i), x ∈ V ∧ Nonempty (Frame (d.openActionData.localAction i) V) :=
  ⟨U i, le_rfl, hx, ⟨regularFrame O (U i)⟩⟩

def lineDescentIso (cover : ∀ x : X, ∃ i, x ∈ U i) :
    d.line cover ≅ d.openActionData.line cover d.chartRegular where
  hom := d.actionDescentIso.hom
  inv := d.actionDescentIso.inv
  hom_inv_id := d.actionDescentIso.hom_inv_id
  inv_hom_id := d.actionDescentIso.inv_hom_id

end BandLine.Cocycle

namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}

/-- Evaluate a displayed native section on its supported ambient open using
the checked native restriction/display pullback comparison. -/
def Action.displayValue (L : Action.{u,u,u} O) (U W : Opens X)
    (h : (openSheaf U).obj.obj (op W))
    (s : (L.onOpen U.isOpenEmbedding).Sections ((Opens.map U.inclusion').obj W)) : L.Sections W :=
  (restrictionProjection L.sheaf U).hom.app (op W) ⟨h, s⟩

def Action.displayEquiv (L : Action.{u,u,u} O) (U W : Opens X)
    (h : (openSheaf U).obj.obj (op W)) :
    (L.onOpen U.isOpenEmbedding).Sections ((Opens.map U.inclusion').obj W) ≃ L.Sections W where
  toFun := L.displayValue U W h
  invFun := L.restrict (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).le
  left_inv s := by
    change L.restrict _ (L.restrict _ s) = s
    rw [Action.restrict_restrict, Action.restrict_refl]
  right_inv s := by
    change L.restrict _ (L.restrict _ s) = s
    rw [Action.restrict_restrict, Action.restrict_refl]

theorem Action.displayValue_zero (L : Action.{u,u,u} O) (U W : Opens X)
    (h : (openSheaf U).obj.obj (op W)) :
    L.displayValue U W h ((L.onOpen U.isOpenEmbedding).zero ((Opens.map U.inclusion').obj W)) =
      L.zero W := by
  change L.restrict _ (L.zero _) = L.zero W
  exact L.restrict_zero _

/-- The display comparison transports the actual scalar action, using the
same comparison for scalars and for carrier sections. -/
theorem Action.displayValue_smul (L : Action.{u,u,u} O) (U W : Opens X)
    (h : (openSheaf U).obj.obj (op W))
    (a : (BandScalarSheaf.onOpen U.isOpenEmbedding O).obj.obj
      (op ((Opens.map U.inclusion').obj W)))
    (s : (L.onOpen U.isOpenEmbedding).Sections ((Opens.map U.inclusion').obj W)) :
    L.displayValue U W h ((L.onOpen U.isOpenEmbedding).smul _ a s) =
      L.smul W ((regular O).displayValue U W h a) (L.displayValue U W h s) := by
  change L.restrict _ (L.smul _ a s) = L.smul W _ (L.restrict _ s)
  exact L.restrict_smul _ a s

/-- The display comparison commutes with every pointed scalar-linear map. -/
theorem Action.Hom.displayValue {L M : Action.{u,u,u} O} (f : L ⟶ M) (U W : Opens X)
    (h : (openSheaf U).obj.obj (op W))
    (s : (L.onOpen U.isOpenEmbedding).Sections ((Opens.map U.inclusion').obj W)) :
    f.hom.app (op W) (L.displayValue U W h s) =
      M.displayValue U W h ((f.onOpen U.isOpenEmbedding).hom.app
        (op ((Opens.map U.inclusion').obj W)) s) := by
  exact f.naturality _ s

end BandScalarSheaf

namespace BandLine.Line
open BandScalarSheaf SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}

/-- The actual display pullback comparison preserves and reflects exact
finite nullity, with the same scalar comparison used by its action law. -/
theorem null_displayValue_iff (L : Line O) (U W : Opens X)
    (h : (openSheaf U).obj.obj (op W))
    (s : Multiset ((L.onOpen U.isOpenEmbedding).Sections ((Opens.map U.inclusion').obj W))) :
    (L.onOpen U.isOpenEmbedding).Null s ↔ L.Null (s.map (L.action.displayValue U W h)) := by
  have hb : W ≤ U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj W) :=
    (openImagePreEq U.isOpenEmbedding W (by simpa only [Opens.isOpenEmbedding_obj_top] using h.down.le)).ge
  change (L.onOpen U.isOpenEmbedding).Null s ↔ L.Null (s.map (L.action.restrict hb))
  constructor
  · intro hs
    exact L.null_restrict hb ((L.null_onOpen_iff U.isOpenEmbedding _ s).mp hs)
  · intro hs
    apply (L.null_onOpen_iff U.isOpenEmbedding _ s).mpr
    have hh := L.null_restrict (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).le hs
    simp only [Multiset.map_map, Function.comp_def, Action.restrict_restrict,
      Action.restrict_refl] at hh
    change L.Null (s.map id) at hh
    simpa only [Multiset.map_id] using hh

theorem null_displayEquiv_symm_iff (L : Line O) (U W : Opens X)
    (h : (openSheaf U).obj.obj (op W)) (s : Multiset (L.Sections W)) :
    (L.onOpen U.isOpenEmbedding).Null (s.map (L.action.displayEquiv U W h).symm) ↔ L.Null s := by
  rw [L.null_displayValue_iff U W h]
  have he : (s.map (L.action.displayEquiv U W h).symm).map (L.action.displayValue U W h) = s := by
    change (s.map (L.action.displayEquiv U W h).symm).map (L.action.displayEquiv U W h) = s
    simp only [Multiset.map_map, Function.comp_def, Equiv.apply_symm_apply, Multiset.map_id']
  rw [he]

end BandLine.Line

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
/-- Identity and composition are transported through effective all-map recovery.\nThe local component equations below identify them with the original native maps. -/
def Hom.identity (d : NativeOpenActionData O U) : Hom d d :=
  d.homEquiv d (𝟙 d.action)
def Hom.compose {d e z : NativeOpenActionData O U} (a : Hom d e) (b : Hom e z) : Hom d z :=
  d.homEquiv z ((d.homEquiv e).symm a ≫ (e.homEquiv z).symm b)
instance : Category (NativeOpenActionData O U) where
  Hom := Hom
  id := Hom.identity
  comp := Hom.compose
  id_comp {d e} a := by
    apply (d.homEquiv e).symm.injective
    simp only [Hom.compose, Hom.identity, Equiv.symm_apply_apply, Category.id_comp]
  comp_id {d e} a := by
    apply (d.homEquiv e).symm.injective
    simp only [Hom.compose, Hom.identity, Equiv.symm_apply_apply, Category.comp_id]
  assoc {a b c d} f g h := by
    apply (a.homEquiv d).symm.injective
    simp only [Hom.compose, Equiv.symm_apply_apply, Category.assoc]
/-- The actual compatible-section construction, acting on every compatible local map. -/
def descentFunctor : NativeOpenActionData O U ⥤ Action.{u,u,u} O where
  obj d := d.action
  map {d e} a := (d.homEquiv e).symm a
  map_id d := (d.homEquiv d).symm_apply_apply (𝟙 d.action)
  map_comp {d _e z} _a _b := (d.homEquiv z).symm_apply_apply _
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
theorem homEquiv_local {d e : NativeOpenActionData O U} (f : d.action ⟶ e.action) (i : ι) :
    (d.homEquiv e f).localMap i =
      (d.recovery i).inv ≫ f.onOpen (U i).isOpenEmbedding ≫ (e.recovery i).hom := by
  apply Action.Hom.ext
  intro V s
  rfl
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
theorem identity_local (d : NativeOpenActionData O U) (i : ι) :
    (𝟙 d : d ⟶ d).localMap i = 𝟙 (d.localAction i) := by
  change (d.homEquiv d (𝟙 d.action)).localMap i = _
  rw [homEquiv_local]
  change (d.recovery i).inv ≫ 𝟙 _ ≫ (d.recovery i).hom = _
  rw [Category.id_comp, Iso.inv_hom_id]
theorem compose_local {d e z : NativeOpenActionData O U} (a : d ⟶ e) (b : e ⟶ z) (i : ι) :
    (a ≫ b).localMap i = a.localMap i ≫ b.localMap i := by
  have ha := homEquiv_local ((d.homEquiv e).symm a) i
  have hb := homEquiv_local ((e.homEquiv z).symm b) i
  rw [Equiv.apply_symm_apply] at ha hb
  change (d.homEquiv z ((d.homEquiv e).symm a ≫ (e.homEquiv z).symm b)).localMap i = _
  rw [homEquiv_local, ha, hb]
  change (d.recovery i).inv ≫
    (((d.homEquiv e).symm a).onOpen (U i).isOpenEmbedding ≫
      ((e.homEquiv z).symm b).onOpen (U i).isOpenEmbedding) ≫ (z.recovery i).hom = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
theorem recovery_naturality {d e : NativeOpenActionData O U} (a : d ⟶ e) (i : ι) :
    ((descentFunctor (O := O) (U := U)).map a).onOpen (U i).isOpenEmbedding ≫
      (e.recovery i).hom = (d.recovery i).hom ≫ a.localMap i := by
  have ha := homEquiv_local ((d.homEquiv e).symm a) i
  rw [Equiv.apply_symm_apply] at ha
  rw [ha, Iso.hom_inv_id_assoc]
  rfl
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
def descentFullyFaithful : (descentFunctor (O := O) (U := U)).FullyFaithful where
  preimage {d e} f := d.homEquiv e f
  map_preimage {d e} f := (d.homEquiv e).symm_apply_apply f
  preimage_map {d e} f := (d.homEquiv e).apply_symm_apply f
/-- Restriction to the actual native cover sites; maps are ordinary native restriction. -/
def restrictionFunctor (cover : ∀ x : X, ∃ i, x ∈ U i) : Action.{u,u,u} O ⥤ NativeOpenActionData O U where
  obj A := ofGlobal A
  map f := restrictionHomEquiv _ _ cover f
  map_id A := by
    apply Hom.ext
    intro i
    rw [restrictionHomEquiv_local, identity_local]
    rfl
  map_comp f g := by
    apply Hom.ext
    intro i
    rw [restrictionHomEquiv_local, compose_local, restrictionHomEquiv_local, restrictionHomEquiv_local]
    rfl
theorem restriction_descent_map (cover : ∀ x : X, ∃ i, x ∈ U i)
    {A B : Action.{u,u,u} O} (f : A ⟶ B) :
    (descentFunctor (O := O) (U := U)).map ((restrictionFunctor cover).map f) =
      (globalRecovery A cover).inv ≫ f ≫ (globalRecovery B cover).hom :=
  ((ofGlobal A).homEquiv (ofGlobal B)).symm_apply_apply _
def globalRecoveryNatIso (cover : ∀ x : X, ∃ i, x ∈ U i) :
    𝟭 (Action.{u,u,u} O) ≅ restrictionFunctor cover ⋙ descentFunctor :=
  NatIso.ofComponents (fun A => globalRecovery A cover) (fun f => by
    change f ≫ (globalRecovery _ cover).hom =
      (globalRecovery _ cover).hom ≫ (descentFunctor.map ((restrictionFunctor cover).map f))
    rw [restriction_descent_map, Iso.hom_inv_id_assoc])
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
def localRecoveryNatIso (cover : ∀ x : X, ∃ i, x ∈ U i) :
    descentFunctor (O := O) (U := U) ⋙ restrictionFunctor cover ≅ 𝟭 (NativeOpenActionData O U) :=
  NatIso.ofComponents (fun d => descentFullyFaithful.preimageIso (globalRecovery d.action cover).symm)
    (fun {d e} a => by
      apply descentFullyFaithful.map_injective
      rw [Functor.map_comp, Functor.map_comp]
      change descentFunctor.map ((restrictionFunctor cover).map (descentFunctor.map a)) ≫
        descentFunctor.map (descentFullyFaithful.preimage (globalRecovery e.action cover).inv) =
        descentFunctor.map (descentFullyFaithful.preimage (globalRecovery d.action cover).inv) ≫
          descentFunctor.map a
      rw [Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage,
        restriction_descent_map]
      change ((globalRecovery d.action cover).inv ≫ descentFunctor.map a ≫
        (globalRecovery e.action cover).hom) ≫ (globalRecovery e.action cover).inv =
        (globalRecovery d.action cover).inv ≫ descentFunctor.map a
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id])
/-- Effective descent of pointed scalar-action sheaves and all linear maps on a cover. -/
def descentEquivalence (cover : ∀ x : X, ∃ i, x ∈ U i) :
    NativeOpenActionData O U ≌ Action.{u,u,u} O where
  functor := descentFunctor
  inverse := restrictionFunctor cover
  unitIso := (localRecoveryNatIso cover).symm
  counitIso := (globalRecoveryNatIso cover).symm
  functor_unitIso_comp d := by
    change descentFunctor.map (descentFullyFaithful.preimage (globalRecovery d.action cover).hom) ≫
      (globalRecovery d.action cover).inv = 𝟙 _
    rw [Functor.FullyFaithful.map_preimage, Iso.hom_inv_id]
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
theorem globalRecovery_local (A : Action.{u,u,u} O) (cover : ∀ x : X, ∃ i, x ∈ U i) (i : ι) :
    (globalRecovery A cover).hom.onOpen (U i).isOpenEmbedding ≫
      ((ofGlobal A).recovery i).hom = 𝟙 (A.onOpen (U i).isOpenEmbedding) := by
  apply Action.Hom.ext
  intro V s
  let W := (U i).isOpenEmbedding.functor.obj V
  have hW : W ≤ U i := by
    rintro _ ⟨z, hz, rfl⟩
    exact z.property
  change A.restrict
    ((U i).isOpenEmbedding.functor.map ((U i).isOpenEmbedding.isOpenMap.adjunction.unit.app V)).le
    (A.restrict
      ((U i).isOpenEmbedding.functor.map ((Opens.map (U i).inclusion').map
        (homOfLE (le_inf le_rfl hW)))).le
      (A.restrict ((U i).isOpenEmbedding.isOpenMap.adjunction.counit.app (W ⊓ U i)).le
        (A.restrict inf_le_left s))) = s
  rw [Action.restrict_restrict, Action.restrict_restrict, Action.restrict_restrict, Action.restrict_refl]
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
theorem globalRecovery_local_inv (A : Action.{u,u,u} O) (cover : ∀ x : X, ∃ i, x ∈ U i) (i : ι) :
    (globalRecovery A cover).inv.onOpen (U i).isOpenEmbedding = ((ofGlobal A).recovery i).hom := by
  have hi : (globalRecovery A cover).inv.onOpen (U i).isOpenEmbedding ≫
      (globalRecovery A cover).hom.onOpen (U i).isOpenEmbedding =
        𝟙 ((ofGlobal A).action.onOpen (U i).isOpenEmbedding) :=
    congrArg (fun a : (ofGlobal A).action ⟶ (ofGlobal A).action => a.onOpen (U i).isOpenEmbedding)
      (globalRecovery A cover).inv_hom_id
  have h := congrArg (fun a : A.onOpen (U i).isOpenEmbedding ⟶ A.onOpen (U i).isOpenEmbedding =>
      (globalRecovery A cover).inv.onOpen (U i).isOpenEmbedding ≫ a)
    (globalRecovery_local A cover i)
  rw [← Category.assoc, hi, Category.id_comp, Category.comp_id] at h
  exact h.symm
theorem localRecoveryNatIso_local (cover : ∀ x : X, ∃ i, x ∈ U i)
    (d : NativeOpenActionData O U) (i : ι) :
    ((localRecoveryNatIso cover).hom.app d).localMap i = (d.recovery i).hom := by
  change ((ofGlobal d.action).homEquiv d (globalRecovery d.action cover).inv).localMap i = _
  rw [homEquiv_local, globalRecovery_local_inv, Iso.inv_hom_id_assoc]
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {ι : Type u}
/-- Native descent data whose original local actions are intrinsically lines. -/
abbrev LineData (O : TopCat.Sheaf BandCat.{u} X) (U : ι → Opens X) :=
  ObjectProperty.FullSubcategory (fun d : NativeOpenActionData O U => d.IsLocallyRegular)
variable {O : TopCat.Sheaf BandCat.{u} X} {U : ι → Opens X}
def lineDescentFunctor (cover : ∀ x : X, ∃ i, x ∈ U i) : LineData O U ⥤ BandLine.Line O where
  obj d := d.obj.line cover d.property
  map a := descentFunctor.map a.hom
  map_id d := descentFunctor.map_id d.obj
  map_comp a b := descentFunctor.map_comp a.hom b.hom
def lineDescentFullyFaithful (cover : ∀ x : X, ∃ i, x ∈ U i) :
    (lineDescentFunctor (O := O) cover).FullyFaithful where
  preimage {d e} f := ObjectProperty.homMk (d.obj.homEquiv e.obj f)
  map_preimage {d e} f := (d.obj.homEquiv e.obj).symm_apply_apply f
  preimage_map {d e} f := by
    apply ObjectProperty.hom_ext
    exact (d.obj.homEquiv e.obj).apply_symm_apply f.hom
def lineRestrictionFunctor (cover : ∀ x : X, ∃ i, x ∈ U i) : BandLine.Line O ⥤ LineData O U where
  obj L := ⟨ofGlobal L.action, ofGlobal_regular L⟩
  map a := ObjectProperty.homMk ((restrictionFunctor cover).map a)
  map_id L := by
    apply ObjectProperty.hom_ext
    exact (restrictionFunctor cover).map_id L.action
  map_comp a b := by
    apply ObjectProperty.hom_ext
    exact (restrictionFunctor cover).map_comp a b
def globalLineRecoveryNatIso (cover : ∀ x : X, ∃ i, x ∈ U i) :
    𝟭 (BandLine.Line O) ≅ lineRestrictionFunctor cover ⋙ lineDescentFunctor cover :=
  NatIso.ofComponents (fun L => globalLineRecovery L cover)
    (fun a => (globalRecoveryNatIso cover).hom.naturality a)
def localLineRecoveryNatIso (cover : ∀ x : X, ∃ i, x ∈ U i) :
    lineDescentFunctor (O := O) cover ⋙ lineRestrictionFunctor cover ≅ 𝟭 (LineData O U) :=
  NatIso.ofComponents (fun d => ObjectProperty.isoMk (fun e : NativeOpenActionData O U => e.IsLocallyRegular)
      ((localRecoveryNatIso cover).app d.obj))
    (fun a => by
      apply ObjectProperty.hom_ext
      exact (localRecoveryNatIso cover).hom.naturality a.hom)
/-- Effective descent of intrinsic lines and every linear map on a native open cover. -/
def lineDescentEquivalence (cover : ∀ x : X, ∃ i, x ∈ U i) : LineData O U ≌ BandLine.Line O where
  functor := lineDescentFunctor cover
  inverse := lineRestrictionFunctor cover
  unitIso := (localLineRecoveryNatIso cover).symm
  counitIso := (globalLineRecoveryNatIso cover).symm
  functor_unitIso_comp d := by
    change descentFunctor.map (descentFullyFaithful.preimage (globalRecovery d.obj.action cover).hom) ≫
      (globalRecovery d.obj.action cover).inv = 𝟙 _
    rw [Functor.FullyFaithful.map_preimage, Iso.hom_inv_id]
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
theorem localLineRecoveryNatIso_local (cover : ∀ x : X, ∃ i, x ∈ U i)
    (d : LineData O U) (i : ι) :
    (((localLineRecoveryNatIso cover).hom.app d).hom).localMap i =
      (d.obj.lineRecovery cover d.property i).hom :=
  localRecoveryNatIso_local cover d.obj i
theorem lineRestrictionFunctor_map_local (cover : ∀ x : X, ∃ i, x ∈ U i)
    {L M : BandLine.Line O} (a : L ⟶ M) (i : ι) :
    (((lineRestrictionFunctor cover).map a).hom).localMap i = a.onOpen (U i).isOpenEmbedding :=
  restrictionHomEquiv_local cover a i
theorem lineRecovery_naturality (cover : ∀ x : X, ∃ i, x ∈ U i)
    {d e : LineData O U} (a : d ⟶ e) (i : ι) :
    ((lineDescentFunctor cover).map a).onOpen (U i).isOpenEmbedding ≫
      (e.obj.lineRecovery cover e.property i).hom =
    (d.obj.lineRecovery cover d.property i).hom ≫ a.hom.localMap i :=
  recovery_naturality a.hom i
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (d : NativeOpenActionData O U)
    (A : ∀ i, Action.{u,u,u} (BandScalarSheaf.onOpen (U i).isOpenEmbedding O))
    (e : ∀ i, d.localAction i ≅ A i)
def transportPresentationIso (i : ι) :
    (d.localAction i).openDirectImage (U i).isOpenEmbedding O ≅
      (A i).openDirectImage (U i).isOpenEmbedding O :=
  (openDirectImageFunctor (U i).isOpenEmbedding O).mapIso (e i)
/-- Change local objects along actual native scalar-action isomorphisms,
conjugating every original overlap map. -/
def transport : NativeOpenActionData O U where
  localAction := A
  transition i j := {
    app W h s := (d.transportPresentationIso A e i).hom.hom.app (op W)
      ((d.transition i j).app W h ((d.transportPresentationIso A e j).inv.hom.app (op W) s))
    naturality h hW s := by
      rw [(d.transportPresentationIso A e j).inv.naturality,
        (d.transition i j).naturality, (d.transportPresentationIso A e i).hom.naturality]
    map_zero W h := by
      rw [(d.transportPresentationIso A e j).inv.map_zero,
        (d.transition i j).map_zero, (d.transportPresentationIso A e i).hom.map_zero]
    map_smul W h a s := by
      rw [(d.transportPresentationIso A e j).inv.map_smul,
        (d.transition i j).map_smul, (d.transportPresentationIso A e i).hom.map_smul] }
  identity i W h s := by
    change (d.transportPresentationIso A e i).hom.hom.app (op W)
      ((d.transition i i).app W _ ((d.transportPresentationIso A e i).inv.hom.app (op W) s)) = s
    rw [d.identity i W h]
    exact congrArg (fun a : (A i).openDirectImage (U i).isOpenEmbedding O ⟶
      (A i).openDirectImage (U i).isOpenEmbedding O => a.hom.app (op W) s)
      (d.transportPresentationIso A e i).inv_hom_id
  cocycle i j k W hi hj hk s := by
    change (d.transportPresentationIso A e i).hom.hom.app (op W)
      ((d.transition i j).app W _ ((d.transportPresentationIso A e j).inv.hom.app (op W)
        ((d.transportPresentationIso A e j).hom.hom.app (op W)
          ((d.transition j k).app W _ ((d.transportPresentationIso A e k).inv.hom.app (op W) s))))) = _
    have hc (x : ((d.localAction j).openDirectImage (U j).isOpenEmbedding O).Sections W) :
        (d.transportPresentationIso A e j).inv.hom.app (op W)
          ((d.transportPresentationIso A e j).hom.hom.app (op W) x) = x :=
      congrArg (fun a : (d.localAction j).openDirectImage (U j).isOpenEmbedding O ⟶
        (d.localAction j).openDirectImage (U j).isOpenEmbedding O => a.hom.app (op W) x)
        (d.transportPresentationIso A e j).hom_inv_id
    rw [hc, d.cocycle i j k W hi hj hk]
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
theorem localMapEquiv_symm {d e : NativeOpenActionData O U} (i : ι)
    (a : d.localAction i ⟶ e.localAction i) :
    (d.localMapEquiv e i).symm a =
      (Action.Hom.openDirectImage (U i).isOpenEmbedding O a).local (U i) := by
  apply (d.localMapEquiv e i).injective
  rw [Equiv.apply_symm_apply, localMapEquiv_openDirectImage]
variable (d : NativeOpenActionData O U)
    (A : ∀ i, Action.{u,u,u} (BandScalarSheaf.onOpen (U i).isOpenEmbedding O))
    (e : ∀ i, d.localAction i ≅ A i)
def transportHom : d ⟶ d.transport A e where
  localMap i := (e i).hom
  compatible i j W hi hj s := by
    rw [localMapEquiv_symm, localMapEquiv_symm]
    change (d.transportPresentationIso A e i).hom.hom.app (op W) ((d.transition i j).app W _ s) =
      (d.transportPresentationIso A e i).hom.hom.app (op W) ((d.transition i j).app W _
        ((d.transportPresentationIso A e j).inv.hom.app (op W)
          ((d.transportPresentationIso A e j).hom.hom.app (op W) s)))
    exact congrArg (fun x => (d.transportPresentationIso A e i).hom.hom.app (op W)
      ((d.transition i j).app W (le_inf hi hj) x))
      (congrArg (fun a : (d.localAction j).openDirectImage (U j).isOpenEmbedding O ⟶
        (d.localAction j).openDirectImage (U j).isOpenEmbedding O => a.hom.app (op W) s)
        (d.transportPresentationIso A e j).hom_inv_id).symm
def transportInv : d.transport A e ⟶ d where
  localMap i := (e i).inv
  compatible i j W hi hj s := by
    rw [localMapEquiv_symm, localMapEquiv_symm]
    change (d.transportPresentationIso A e i).inv.hom.app (op W)
      ((d.transportPresentationIso A e i).hom.hom.app (op W)
        ((d.transition i j).app W _ ((d.transportPresentationIso A e j).inv.hom.app (op W) s))) = _
    exact congrArg (fun a : (d.localAction i).openDirectImage (U i).isOpenEmbedding O ⟶
      (d.localAction i).openDirectImage (U i).isOpenEmbedding O => a.hom.app (op W)
        ((d.transition i j).app W (le_inf hi hj) ((d.transportPresentationIso A e j).inv.hom.app (op W) s)))
      (d.transportPresentationIso A e i).hom_inv_id
/-- The changed local objects recover the original data with the specified components. -/
def transportIso : d ≅ d.transport A e where
  hom := d.transportHom A e
  inv := d.transportInv A e
  hom_inv_id := by
    apply Hom.ext
    intro i
    rw [compose_local, identity_local]
    exact (e i).hom_inv_id
  inv_hom_id := by
    apply Hom.ext
    intro i
    rw [compose_local, identity_local]
    exact (e i).inv_hom_id
theorem transport_regular (hd : d.IsLocallyRegular) : (d.transport A e).IsLocallyRegular := by
  intro i x
  obtain ⟨V, hx, ⟨frame⟩⟩ := hd i x
  exact ⟨V, hx, ⟨frame.mapIso (e i)⟩⟩
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (d : NativeOpenActionData O U)
    (A : ∀ i, Action.{u,u,u} (BandScalarSheaf.onOpen (U i).isOpenEmbedding O))
    (e : ∀ i, d.localAction i ≅ A i)
/-- Descent of transported local lines agrees with descent of the original data. -/
def transportLineIso (cover : ∀ x : X, ∃ i, x ∈ U i) (hd : d.IsLocallyRegular) :
    d.line cover hd ≅ (d.transport A e).line cover (d.transport_regular A e hd) :=
  (lineDescentFunctor cover).mapIso
    (ObjectProperty.isoMk (fun c : NativeOpenActionData O U => c.IsLocallyRegular)
      (X := (⟨d, hd⟩ : LineData O U))
      (Y := (⟨d.transport A e, d.transport_regular A e hd⟩ : LineData O U)) (d.transportIso A e))
theorem transportLineIso_local (cover : ∀ x : X, ∃ i, x ∈ U i) (hd : d.IsLocallyRegular) (i : ι) :
    (d.transportLineIso A e cover hd).hom.onOpen (U i).isOpenEmbedding ≫
      ((d.transport A e).lineRecovery cover (d.transport_regular A e hd) i).hom =
    (d.lineRecovery cover hd i).hom ≫ (e i).hom :=
  recovery_naturality (d.transportHom A e) i
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {d c : NativeOpenActionData O U}
    (A B : ∀ i, Action.{u,u,u} (BandScalarSheaf.onOpen (U i).isOpenEmbedding O))
    (e : ∀ i, d.localAction i ≅ A i) (k : ∀ i, c.localAction i ≅ B i)
/-- Transport retains every compatible linear map, not only isomorphisms. -/
def transportMap (a : d ⟶ c) : d.transport A e ⟶ c.transport B k :=
  (d.transportIso A e).inv ≫ a ≫ (c.transportIso B k).hom
theorem transportMap_local (a : d ⟶ c) (i : ι) :
    (transportMap A B e k a).localMap i = (e i).inv ≫ a.localMap i ≫ (k i).hom := by
  rw [transportMap, compose_local, compose_local]
  rfl
theorem transportMap_id :
    transportMap A A e e (𝟙 d) = 𝟙 (d.transport A e) := by
  rw [transportMap, Category.id_comp, Iso.inv_hom_id]
theorem transportMap_comp {b : NativeOpenActionData O U}
    (C : ∀ i, Action.{u,u,u} (BandScalarSheaf.onOpen (U i).isOpenEmbedding O))
    (l : ∀ i, b.localAction i ≅ C i) (a : d ⟶ c) (z : c ⟶ b) :
    transportMap A C e l (a ≫ z) = transportMap A B e k a ≫ transportMap B C k l z := by
  simp only [transportMap, Category.assoc, Iso.hom_inv_id_assoc]
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {d c : NativeOpenActionData O U}
    (A B : ∀ i, Action.{u,u,u} (BandScalarSheaf.onOpen (U i).isOpenEmbedding O))
    (e : ∀ i, d.localAction i ≅ A i) (k : ∀ i, c.localAction i ≅ B i)
/-- Changing local presentations cannot turn a noninvertible map into an isomorphism. -/
theorem transportMap_isIso_iff (a : d ⟶ c) :
    IsIso (transportMap A B e k a) ↔ IsIso a := by
  constructor
  · intro h
    have heq : a = (d.transportIso A e).hom ≫ transportMap A B e k a ≫ (c.transportIso B k).inv := by
      simp [transportMap, Category.assoc]
    rw [heq]
    infer_instance
  · intro h
    unfold transportMap
    infer_instance
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {d c : NativeOpenActionData O U}
    (A B : ∀ i, Action.{u,u,u} (BandScalarSheaf.onOpen (U i).isOpenEmbedding O))
    (e : ∀ i, d.localAction i ≅ A i) (k : ∀ i, c.localAction i ≅ B i)
theorem transportDescent_naturality (a : d ⟶ c) :
    descentFunctor.map a ≫ descentFunctor.map (c.transportIso B k).hom =
    descentFunctor.map (d.transportIso A e).hom ≫ descentFunctor.map (transportMap A B e k a) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  simp only [transportMap, Iso.hom_inv_id_assoc]

def transportGlobalIso (cover : ∀ x : X, ∃ i, x ∈ U i) (L : Action.{u,u,u} O)
    (A : ∀ i, Action.{u,u,u} (BandScalarSheaf.onOpen (U i).isOpenEmbedding O))
    (e : ∀ i, (L.onOpen (U i).isOpenEmbedding) ≅ A i) :
    L ≅ ((ofGlobal L).transport A e).action :=
  globalRecovery L cover ≪≫ descentFunctor.mapIso ((ofGlobal L).transportIso A e)

theorem transportGlobalIso_naturality (cover : ∀ x : X, ∃ i, x ∈ U i)
    {L M : Action.{u,u,u} O}
    (A B : ∀ i, Action.{u,u,u} (BandScalarSheaf.onOpen (U i).isOpenEmbedding O))
    (e : ∀ i, (L.onOpen (U i).isOpenEmbedding) ≅ A i)
    (k : ∀ i, (M.onOpen (U i).isOpenEmbedding) ≅ B i) (a : L ⟶ M) :
    a ≫ (transportGlobalIso cover M B k).hom =
    (transportGlobalIso cover L A e).hom ≫ descentFunctor.map
      (transportMap A B e k ((restrictionFunctor cover).map a)) := by
  change a ≫ (globalRecovery M cover).hom ≫ descentFunctor.map ((ofGlobal M).transportIso B k).hom =
    ((globalRecovery L cover).hom ≫ descentFunctor.map ((ofGlobal L).transportIso A e).hom) ≫ _
  rw [← Category.assoc]
  have hn : a ≫ (globalRecovery M cover).hom =
      (globalRecovery L cover).hom ≫ descentFunctor.map ((restrictionFunctor cover).map a) :=
    (globalRecoveryNatIso cover).hom.naturality a
  rw [hn, Category.assoc]
  exact (congrArg (fun f : (ofGlobal (U := U) L).action ⟶ ((ofGlobal M).transport B k).action =>
    (globalRecovery L cover).hom ≫ f)
    (transportDescent_naturality (d := ofGlobal L) (c := ofGlobal M) A B e k
      ((restrictionFunctor cover).map a))).trans (Category.assoc _ _ _).symm
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
theorem transportGlobalIso_local (cover : ∀ x : X, ∃ i, x ∈ U i) (L : Action.{u,u,u} O)
    (A : ∀ i, Action.{u,u,u} (BandScalarSheaf.onOpen (U i).isOpenEmbedding O))
    (e : ∀ i, (L.onOpen (U i).isOpenEmbedding) ≅ A i) (i : ι) :
    (transportGlobalIso cover L A e).hom.onOpen (U i).isOpenEmbedding ≫
      (((ofGlobal L).transport A e).recovery i).hom = (e i).hom := by
  change (globalRecovery L cover).hom.onOpen (U i).isOpenEmbedding ≫
    (descentFunctor.map ((ofGlobal L).transportIso A e).hom).onOpen (U i).isOpenEmbedding ≫
    (((ofGlobal L).transport A e).recovery i).hom = _
  have ht : (descentFunctor.map ((ofGlobal L).transportIso A e).hom).onOpen (U i).isOpenEmbedding ≫
      (((ofGlobal L).transport A e).recovery i).hom =
      ((ofGlobal L).recovery i).hom ≫ (e i).hom := recovery_naturality ((ofGlobal L).transportHom A e) i
  rw [ht, ← Category.assoc, globalRecovery_local, Category.id_comp]
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
def localLineFunctor (i : ι) : LineData O U ⥤ Line (BandScalarSheaf.onOpen (U i).isOpenEmbedding O) where
  obj d := d.obj.localLine d.property i
  map a := a.hom.localMap i
  map_id d := identity_local d.obj i
  map_comp a b := compose_local a.hom b.hom i
end BandScalarSheaf.NativeOpenActionData


namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
/-- A pointed scalar action relative to the represented open. Zero exists on
supported ambient opens; unsupported opens have no sections. No native recovery
or descent equivalence is assumed in these operation laws. -/
structure DisplayAction where
  display : Over (openSheaf U)
  zero (W : Opens X) (h : W ≤ U) : display.left.obj.obj (op W)
  smul (W : Opens X) : O.1.obj (op W) → display.left.obj.obj (op W) → display.left.obj.obj (op W)
  one_smul W s : smul W 1 s = s
  mul_smul W a b s : smul W (a * b) s = smul W a (smul W b s)
  zero_smul W s : smul W 0 s = zero W (display.hom.hom.app (op W) s).down.le
  smul_zero W h a : smul W a (zero W h) = zero W h
  restrict_zero {W V : Opens X} (i : W ⟶ V) (h : V ≤ U) :
    display.left.obj.map i.op (zero V h) = zero W (i.le.trans h)
  restrict_smul {W V : Opens X} (i : W ⟶ V) a s :
    display.left.obj.map i.op (smul V a s) = smul W (O.1.map i.op a) (display.left.obj.map i.op s)
end BandScalarSheaf
namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
def Action.toDisplay (L : Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O)) : DisplayAction O U where
  display := (nativeDisplayEquivalence U).functor.obj L.sheaf
  zero W h := ⟨⟨homOfLE h⟩, L.zero ((Opens.map U.inclusion').obj W)⟩
  smul W a s := ⟨s.1, L.smul ((Opens.map U.inclusion').obj W)
    (O.1.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op a) s.2⟩
  one_smul W s := by
    apply (nativeDisplaySectionEquiv U L.sheaf W).injective
    apply Prod.ext
    · rfl
    · change L.smul _ (O.1.map _ 1) s.2 = s.2
      rw [map_one, L.one_smul]
  mul_smul W a b s := by
    apply (nativeDisplaySectionEquiv U L.sheaf W).injective
    apply Prod.ext
    · rfl
    · change L.smul _ (O.1.map _ (a * b)) s.2 = L.smul _ (O.1.map _ a) (L.smul _ (O.1.map _ b) s.2)
      rw [map_mul, L.mul_smul]
  zero_smul W s := by
    apply (nativeDisplaySectionEquiv U L.sheaf W).injective
    apply Prod.ext
    · apply ULift.ext
      change (_ : W ⟶ U) = _
      apply Subsingleton.elim
    · change L.smul _ (O.1.map _ 0) s.2 = L.zero _
      rw [map_zero, L.zero_smul]
  smul_zero W h a := by
    apply (nativeDisplaySectionEquiv U L.sheaf W).injective
    apply Prod.ext
    · rfl
    · exact L.smul_zero _ _
  restrict_zero {W V} i h := by
    apply (nativeDisplaySectionEquiv U L.sheaf W).injective
    apply Prod.ext
    · apply ULift.ext
      change (_ : W ⟶ U) = _
      apply Subsingleton.elim
    · exact L.restrict_zero ((Opens.map U.inclusion').map i)
  restrict_smul {W V} i a s := by
    apply (nativeDisplaySectionEquiv U L.sheaf W).injective
    apply Prod.ext
    · rfl
    · change L.sheaf.1.map ((Opens.map U.inclusion').map i).op
        (L.smul _ (O.1.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V).op a) s.2) =
        L.smul _ (O.1.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op (O.1.map i.op a))
          (L.sheaf.1.map ((Opens.map U.inclusion').map i).op s.2)
      rw [L.restrict_smul]
      congr 1
      change O.1.map _ (O.1.map _ a) = O.1.map _ (O.1.map _ a)
      have he : O.1.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V).op ≫
          O.1.map (U.isOpenEmbedding.functor.map ((Opens.map U.inclusion').map i)).op =
          O.1.map i.op ≫ O.1.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op := by
        rw [← O.1.map_comp, ← O.1.map_comp]
        rfl
      exact congrArg (fun k => k a) he
end BandScalarSheaf

namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
def DisplayAction.toNative (A : DisplayAction O U) : Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O) where
  sheaf := (nativeDisplayEquivalence U).inverse.obj A.display
  zero V := (displayNativeSectionEquiv U A.display V).symm (A.zero _ (image_le U V))
  smul V a s := (displayNativeSectionEquiv U A.display V).symm
    (A.smul _ a ((displayNativeSectionEquiv U A.display V) s))
  one_smul V s := by
    apply (displayNativeSectionEquiv U A.display V).injective
    exact A.one_smul _ _
  mul_smul V a b s := by
    apply (displayNativeSectionEquiv U A.display V).injective
    exact A.mul_smul _ _ _ _
  zero_smul V s := by
    apply (displayNativeSectionEquiv U A.display V).injective
    exact A.zero_smul _ _
  smul_zero V a := by
    apply (displayNativeSectionEquiv U A.display V).injective
    exact A.smul_zero _ _ _
  restrict_zero {V W} i := by
    apply (displayNativeSectionEquiv U A.display V).injective
    exact A.restrict_zero ((imageFunctor U).map i) (image_le U W)
  restrict_smul {V W} i a s := by
    apply (displayNativeSectionEquiv U A.display V).injective
    exact A.restrict_smul ((imageFunctor U).map i) a s.1
end BandScalarSheaf
namespace BandScalarSheaf.DisplayAction
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U : Opens X}
structure Hom (A B : DisplayAction O U) where
  map : A.display ⟶ B.display
  map_zero (W : Opens X) (h : W ≤ U) : map.left.hom.app (op W) (A.zero W h) = B.zero W h
  map_smul (W : Opens X) a s : map.left.hom.app (op W) (A.smul W a s) =
    B.smul W a (map.left.hom.app (op W) s)
@[ext] theorem Hom.ext {A B : DisplayAction O U} {a b : Hom A B} (h : a.map = b.map) : a = b := by
  cases a
  cases b
  cases h
  rfl
def Hom.id (A : DisplayAction O U) : Hom A A where
  map := 𝟙 A.display
  map_zero _ _ := rfl
  map_smul _ _ _ := rfl
def Hom.comp {A B C : DisplayAction O U} (a : Hom A B) (b : Hom B C) : Hom A C where
  map := a.map ≫ b.map
  map_zero W h := by
    change b.map.left.hom.app (op W) (a.map.left.hom.app (op W) (A.zero W h)) = _
    rw [a.map_zero, b.map_zero]
  map_smul W c s := by
    change b.map.left.hom.app (op W) (a.map.left.hom.app (op W) (A.smul W c s)) = _
    rw [a.map_smul, b.map_smul]
    rfl
instance : Category (DisplayAction O U) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp a := by apply Hom.ext; exact Category.id_comp a.map
  comp_id a := by apply Hom.ext; exact Category.comp_id a.map
  assoc a b c := by apply Hom.ext; exact Category.assoc a.map b.map c.map
end BandScalarSheaf.DisplayAction
namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
def Action.toDisplayMap {L M : Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O)} (f : L ⟶ M) :
    L.toDisplay O U ⟶ M.toDisplay O U where
  map := (nativeDisplayEquivalence U).functor.map ⟨f.hom⟩
  map_zero W h := by
    apply (nativeDisplaySectionEquiv U M.sheaf W).injective
    apply Prod.ext
    · rfl
    · exact f.map_zero _
  map_smul W a s := by
    apply (nativeDisplaySectionEquiv U M.sheaf W).injective
    apply Prod.ext
    · rfl
    · exact f.map_smul _ _ _
def DisplayAction.toNativeMap {A B : DisplayAction O U} (f : A ⟶ B) :
    A.toNative O U ⟶ B.toNative O U where
  hom := ((nativeDisplayEquivalence U).inverse.map f.map).hom
  map_zero V := by
    apply (displayNativeSectionEquiv U B.display V).injective
    exact f.map_zero _ _
  map_smul V a s := by
    apply (displayNativeSectionEquiv U B.display V).injective
    exact f.map_smul _ a s.1
end BandScalarSheaf
namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
def nativeDisplayActionFunctor : Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O) ⥤ DisplayAction O U where
  obj L := L.toDisplay O U
  map f := Action.toDisplayMap O U f
  map_id L := by
    apply DisplayAction.Hom.ext
    exact (nativeDisplayEquivalence U).functor.map_id L.sheaf
  map_comp a b := by
    apply DisplayAction.Hom.ext
    exact (nativeDisplayEquivalence U).functor.map_comp ⟨a.hom⟩ ⟨b.hom⟩
def displayNativeActionFunctor : DisplayAction O U ⥤ Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O) where
  obj A := A.toNative O U
  map f := DisplayAction.toNativeMap O U f
  map_id A := by
    apply Action.Hom.ext
    intro V s
    exact congrArg (fun a => a.hom.app (op V) s) ((nativeDisplayEquivalence U).inverse.map_id A.display)
  map_comp {A B C} a b := by
    apply Action.Hom.ext
    intro V s
    exact congrArg (fun a => a.hom.app (op V) s) ((nativeDisplayEquivalence U).inverse.map_comp a.map b.map)
theorem DisplayAction.sections_nonempty_iff (A : DisplayAction O U) (W : Opens X) :
    Nonempty (A.display.left.obj.obj (op W)) ↔ W ≤ U :=
  ⟨fun ⟨s⟩ => (A.display.hom.hom.app (op W) s).down.le, fun h => ⟨A.zero W h⟩⟩
theorem Action.display_not_directImage (L : Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O))
    (W : Opens X) (h : ¬ W ≤ U) :
    ¬ Nonempty ((L.toDisplay O U).display.left.obj.obj (op W)) ∧
      Nonempty ((L.openDirectImage U.isOpenEmbedding O).Sections W) :=
  ⟨fun hn => h (((L.toDisplay O U).sections_nonempty_iff O U W).mp hn),
    ⟨(L.openDirectImage U.isOpenEmbedding O).zero W⟩⟩
end BandScalarSheaf
namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
def Action.displayNativeCompare (L : Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O)) :
    (L.toDisplay O U).toNative O U ⟶ (L.openDirectImage U.isOpenEmbedding O).onOpen U.isOpenEmbedding where
  hom := {
    app V := TypeCat.ofHom fun s => s.1.2
    naturality V W i := by apply ConcreteCategory.hom_ext; intro s; rfl }
  map_zero _ := rfl
  map_smul _ _ _ := rfl
def Action.displayNativeCompareInv (L : Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O)) :
    (L.openDirectImage U.isOpenEmbedding O).onOpen U.isOpenEmbedding ⟶ (L.toDisplay O U).toNative O U where
  hom := {
    app V := TypeCat.ofHom fun s => ⟨⟨⟨homOfLE (image_le U V.unop)⟩, s⟩, by
      apply ULift.ext
      change (_ : (imageFunctor U).obj V.unop ⟶ U) = _
      exact Subsingleton.elim _ _⟩
    naturality V W i := by
      apply ConcreteCategory.hom_ext
      intro s
      apply (displayNativeSectionEquiv U (L.toDisplay O U).display W.unop).injective
      apply (nativeDisplaySectionEquiv U L.sheaf ((imageFunctor U).obj W.unop)).injective
      apply Prod.ext
      · apply ULift.ext
        change (_ : (imageFunctor U).obj W.unop ⟶ U) = _
        exact Subsingleton.elim _ _
      · rfl }
  map_zero _ := rfl
  map_smul _ _ _ := rfl
def Action.displayNativeCompareIso (L : Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O)) :
    (L.toDisplay O U).toNative O U ≅ (L.openDirectImage U.isOpenEmbedding O).onOpen U.isOpenEmbedding where
  hom := L.displayNativeCompare O U
  inv := L.displayNativeCompareInv O U
  hom_inv_id := by
    apply Action.Hom.ext
    intro V s
    apply (displayNativeSectionEquiv U (L.toDisplay O U).display V).injective
    apply (nativeDisplaySectionEquiv U L.sheaf ((imageFunctor U).obj V)).injective
    apply Prod.ext
    · apply ULift.ext
      change (_ : (imageFunctor U).obj V ⟶ U) = _
      exact Subsingleton.elim _ _
    · rfl
  inv_hom_id := by apply Action.Hom.ext; intro V s; rfl
def Action.displayNativeRecovery (L : Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O)) :
    (L.toDisplay O U).toNative O U ≅ L :=
  L.displayNativeCompareIso O U ≪≫ L.openDirectImageRecovery U.isOpenEmbedding O
end BandScalarSheaf
namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
def DisplayAction.nativeDisplayProjection (A : DisplayAction O U) :
    ((A.toNative O U).toDisplay O U).display.left ⟶ (restrictionDisplay A.display.left U).left where
  hom := {
    app W := TypeCat.ofHom fun s => ⟨s.1, s.2.1⟩
    naturality V W i := by apply ConcreteCategory.hom_ext; intro s; rfl }
def DisplayAction.nativeDisplayRecoveryHom (A : DisplayAction O U) :
    (A.toNative O U).toDisplay O U ⟶ A where
  map := Over.homMk (A.nativeDisplayProjection O U ≫ restrictionProjection A.display.left U) (by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro s
    apply ULift.ext
    change (_ : W.unop ⟶ U) = _
    exact Subsingleton.elim _ _)
  map_zero W h := by
    change A.display.left.obj.map _ (A.zero _ _) = A.zero W h
    exact A.restrict_zero _ _
  map_smul W a s := by
    let i : W ⟶ (imageFunctor U).obj ((Opens.map U.inclusion').obj W) := homOfLE (by
      intro x hx
      exact ⟨⟨x, s.1.down.le hx⟩, hx, rfl⟩)
    change A.display.left.obj.map i.op
      (A.smul _ (O.1.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op a) s.2.1) =
      A.smul W a (A.display.left.obj.map i.op s.2.1)
    refine (A.restrict_smul i _ _).trans ?_
    congr 1
    change (O.1.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op ≫ O.1.map i.op) a = a
    rw [← O.1.map_comp]
    change O.1.map (𝟙 (op W)) a = a
    rw [O.1.map_id]
    rfl
end BandScalarSheaf
namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
def DisplayAction.nativeDisplayRecoveryInv (A : DisplayAction O U) :
    A ⟶ (A.toNative O U).toDisplay O U where
  map := Over.homMk {
    hom := {
      app W := TypeCat.ofHom fun s => ⟨A.display.hom.hom.app W s,
        ⟨A.display.left.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop).op s, by
          apply ULift.ext
          change (_ : (imageFunctor U).obj ((Opens.map U.inclusion').obj W.unop) ⟶ U) = _
          exact Subsingleton.elim _ _⟩⟩
      naturality V W i := by
        apply ConcreteCategory.hom_ext
        intro s
        apply (nativeDisplaySectionEquiv U (A.toNative O U).sheaf W.unop).injective
        apply Prod.ext
        · exact ConcreteCategory.congr_hom (A.display.hom.hom.naturality i) s
        · apply Subtype.ext
          change (A.display.left.obj.map i ≫
            A.display.left.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop).op) s =
            (A.display.left.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V.unop).op ≫
              A.display.left.obj.map ((imageFunctor U).map ((Opens.map U.inclusion').map i.unop)).op) s
          have he : A.display.left.obj.map i ≫
              A.display.left.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop).op =
              A.display.left.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V.unop).op ≫
                A.display.left.obj.map ((imageFunctor U).map ((Opens.map U.inclusion').map i.unop)).op := by
            rw [← A.display.left.obj.map_comp, ← A.display.left.obj.map_comp]
            rfl
          exact ConcreteCategory.congr_hom he s }
    } (by rfl)
  map_zero W h := by
    apply (nativeDisplaySectionEquiv U (A.toNative O U).sheaf W).injective
    apply Prod.ext
    · apply ULift.ext
      change (_ : W ⟶ U) = _
      exact Subsingleton.elim _ _
    · apply Subtype.ext
      exact A.restrict_zero (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W) h
  map_smul W a s := by
    apply (nativeDisplaySectionEquiv U (A.toNative O U).sheaf W).injective
    apply Prod.ext
    · apply ULift.ext
      change (_ : W ⟶ U) = _
      exact Subsingleton.elim _ _
    · apply Subtype.ext
      exact A.restrict_smul (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W) a s
end BandScalarSheaf
namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
def DisplayAction.nativeDisplayRecovery (A : DisplayAction O U) :
    (A.toNative O U).toDisplay O U ≅ A where
  hom := A.nativeDisplayRecoveryHom O U
  inv := A.nativeDisplayRecoveryInv O U
  hom_inv_id := by
    apply DisplayAction.Hom.ext
    apply Over.OverMorphism.ext
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro s
    apply (nativeDisplaySectionEquiv U (A.toNative O U).sheaf W.unop).injective
    apply Prod.ext
    · apply ULift.ext
      change (_ : W.unop ⟶ U) = _
      exact Subsingleton.elim _ _
    · apply Subtype.ext
      let i : W.unop ⟶ (imageFunctor U).obj ((Opens.map U.inclusion').obj W.unop) := homOfLE (by
        intro x hx
        exact ⟨⟨x, s.1.down.le hx⟩, hx, rfl⟩)
      change (A.display.left.obj.map i.op ≫
        A.display.left.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop).op) s.2.1 = s.2.1
      rw [← A.display.left.obj.map_comp]
      change A.display.left.obj.map (𝟙 _) s.2.1 = s.2.1
      rw [A.display.left.obj.map_id]
      rfl
  inv_hom_id := by
    apply DisplayAction.Hom.ext
    apply Over.OverMorphism.ext
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro s
    let i : W.unop ⟶ (imageFunctor U).obj ((Opens.map U.inclusion').obj W.unop) := homOfLE (by
      intro x hx
      exact ⟨⟨x, (A.display.hom.hom.app W s).down.le hx⟩, hx, rfl⟩)
    change (A.display.left.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop).op ≫
      A.display.left.obj.map i.op) s = s
    rw [← A.display.left.obj.map_comp]
    change A.display.left.obj.map (𝟙 _) s = s
    rw [A.display.left.obj.map_id]
    rfl
end BandScalarSheaf
namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
theorem Action.displayNativeRecovery_naturality
    {L M : Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O)} (f : L ⟶ M) :
    (displayNativeActionFunctor O U).map ((nativeDisplayActionFunctor O U).map f) ≫
      (M.displayNativeRecovery O U).hom = (L.displayNativeRecovery O U).hom ≫ f := by
  apply Action.Hom.ext
  intro V s
  exact congrArg (fun q : (L.openDirectImage U.isOpenEmbedding O).onOpen U.isOpenEmbedding ⟶ M =>
    q.hom.app (op V) s.1.2) ((openDirectImageRecoveryNatIso U.isOpenEmbedding O).hom.naturality f)
def nativeDisplayActionUnit : 𝟭 (Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O)) ≅
    nativeDisplayActionFunctor O U ⋙ displayNativeActionFunctor O U :=
  (NatIso.ofComponents (fun L => L.displayNativeRecovery O U)
    (fun f => Action.displayNativeRecovery_naturality O U f)).symm
theorem DisplayAction.nativeDisplayRecovery_naturality {A B : DisplayAction O U} (f : A ⟶ B) :
    (nativeDisplayActionFunctor O U).map ((displayNativeActionFunctor O U).map f) ≫
      (B.nativeDisplayRecovery O U).hom = (A.nativeDisplayRecovery O U).hom ≫ f := by
  apply DisplayAction.Hom.ext
  apply Over.OverMorphism.ext
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  apply ConcreteCategory.hom_ext
  intro s
  let i : W.unop ⟶ (imageFunctor U).obj ((Opens.map U.inclusion').obj W.unop) := homOfLE (by
    intro x hx
    exact ⟨⟨x, s.1.down.le hx⟩, hx, rfl⟩)
  exact (ConcreteCategory.congr_hom (f.map.left.hom.naturality i.op) s.2.1).symm
def nativeDisplayActionCounit : displayNativeActionFunctor O U ⋙ nativeDisplayActionFunctor O U ≅
    𝟭 (DisplayAction O U) :=
  NatIso.ofComponents (fun A => A.nativeDisplayRecovery O U)
    (fun f => DisplayAction.nativeDisplayRecovery_naturality O U f)
/-- The actual native/display sheaf equivalence lifts to pointed scalar actions
and all linear maps. Both recovery isomorphisms were constructed above;
`Equivalence.mk` supplies their adjointification. -/
def nativeDisplayActionEquivalence :
    Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O) ≌ DisplayAction O U :=
  CategoryTheory.Equivalence.mk (nativeDisplayActionFunctor O U) (displayNativeActionFunctor O U)
    (nativeDisplayActionUnit O U) (nativeDisplayActionCounit O U)
end BandScalarSheaf
namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
theorem nativeDisplayAction_allMaps_recovered
    (L M : Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O))
    (f : L.toDisplay O U ⟶ M.toDisplay O U) :
    ∃! g : L ⟶ M, (nativeDisplayActionFunctor O U).map g = f := by
  let F := (nativeDisplayActionEquivalence O U).functor
  refine ⟨F.preimage f, F.map_preimage f, ?_⟩
  intro g hg
  apply F.map_injective
  exact hg.trans (F.map_preimage f).symm
theorem nativeDisplayAction_isIso_iff
    {L M : Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O)} (f : L ⟶ M) :
    IsIso ((nativeDisplayActionFunctor O U).map f) ↔ IsIso f := by
  constructor
  · intro h
    have : IsIso ((nativeDisplayActionEquivalence O U).functor.map f) := h
    exact (nativeDisplayActionEquivalence O U).fullyFaithfulFunctor.isIso_of_isIso_map f
  · intro h
    infer_instance
end BandScalarSheaf



namespace BandScalarSheaf
open BandLine
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
/-- Local regularity is tested on the constructed native action, with no
choice of frame or prescribed null ideal in the display data. -/
def DisplayAction.IsLocallyRegular (A : DisplayAction O U) : Prop :=
  ∀ x : TopCat.of U, ∃ V : Opens (TopCat.of U), x ∈ V ∧ Nonempty (Frame (A.toNative O U) V)
abbrev DisplayLine := ObjectProperty.FullSubcategory (DisplayAction.IsLocallyRegular O U)
def DisplayLine.nativeLine (A : DisplayLine O U) : Line (BandScalarSheaf.onOpen U.isOpenEmbedding O) :=
  ⟨A.obj.toNative O U, A.property⟩
def nativeDisplayLine (L : Line (BandScalarSheaf.onOpen U.isOpenEmbedding O)) : DisplayLine O U :=
  ⟨L.action.toDisplay O U, by
    intro x
    obtain ⟨V, hx, ⟨e⟩⟩ := L.locally_free x
    exact ⟨V, hx, ⟨e.mapIso (L.action.displayNativeRecovery O U).symm⟩⟩⟩
def nativeDisplayLineFunctor : Line (BandScalarSheaf.onOpen U.isOpenEmbedding O) ⥤ DisplayLine O U where
  obj L := nativeDisplayLine O U L
  map f := ObjectProperty.homMk (Action.toDisplayMap O U f)
  map_id L := by
    apply ObjectProperty.hom_ext
    exact (nativeDisplayActionFunctor O U).map_id L.action
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact (nativeDisplayActionFunctor O U).map_comp f g
def displayNativeLineFunctor : DisplayLine O U ⥤ Line (BandScalarSheaf.onOpen U.isOpenEmbedding O) where
  obj A := A.nativeLine O U
  map f := DisplayAction.toNativeMap O U f.hom
  map_id A := (displayNativeActionFunctor O U).map_id A.obj
  map_comp f g := (displayNativeActionFunctor O U).map_comp f.hom g.hom
def nativeLineDisplayRecovery (L : Line (BandScalarSheaf.onOpen U.isOpenEmbedding O)) :
    (displayNativeLineFunctor O U).obj ((nativeDisplayLineFunctor O U).obj L) ≅ L where
  hom := (L.action.displayNativeRecovery O U).hom
  inv := (L.action.displayNativeRecovery O U).inv
  hom_inv_id := (L.action.displayNativeRecovery O U).hom_inv_id
  inv_hom_id := (L.action.displayNativeRecovery O U).inv_hom_id
def DisplayLine.nativeRecovery (A : DisplayLine O U) :
    (nativeDisplayLineFunctor O U).obj ((displayNativeLineFunctor O U).obj A) ≅ A :=
  ObjectProperty.isoMk (DisplayAction.IsLocallyRegular O U) (A.obj.nativeDisplayRecovery O U)
def nativeDisplayLineUnit : 𝟭 (Line (BandScalarSheaf.onOpen U.isOpenEmbedding O)) ≅
    nativeDisplayLineFunctor O U ⋙ displayNativeLineFunctor O U :=
  (NatIso.ofComponents (fun L => nativeLineDisplayRecovery O U L)
    (fun f => Action.displayNativeRecovery_naturality O U f)).symm
def nativeDisplayLineCounit : displayNativeLineFunctor O U ⋙ nativeDisplayLineFunctor O U ≅
    𝟭 (DisplayLine O U) :=
  NatIso.ofComponents (fun A => A.nativeRecovery O U) (fun f => by
    apply ObjectProperty.hom_ext
    exact DisplayAction.nativeDisplayRecovery_naturality O U f.hom)
def nativeDisplayLineEquivalence :
    Line (BandScalarSheaf.onOpen U.isOpenEmbedding O) ≌ DisplayLine O U :=
  CategoryTheory.Equivalence.mk (nativeDisplayLineFunctor O U) (displayNativeLineFunctor O U)
    (nativeDisplayLineUnit O U) (nativeDisplayLineCounit O U)
end BandScalarSheaf

namespace BandScalarSheaf
open BandLine
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
theorem Action.displayNativeRecovery_section
    (L : Action.{u,u,u} (BandScalarSheaf.onOpen U.isOpenEmbedding O))
    (W : Opens X) (s : (L.toDisplay O U).display.left.obj.obj (op W)) :
    (L.displayNativeRecovery O U).hom.hom.app (op ((Opens.map U.inclusion').obj W))
      (displayToNativeSection U (L.toDisplay O U).display W s) = s.2 := by
  change (L.sheaf.obj.map ((Opens.map U.inclusion').map
      (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W)).op ≫
    L.sheaf.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.unit.app ((Opens.map U.inclusion').obj W)).op) s.2 = s.2
  rw [← L.sheaf.obj.map_comp]
  change L.sheaf.obj.map (𝟙 _) s.2 = s.2
  rw [L.sheaf.obj.map_id]
  rfl
variable {O U} in
/-- Exact finite nullity on actual displayed sections, derived from the
native line and its section comparison. -/
def DisplayLine.Null (A : DisplayLine O U) {W : Opens X}
    (s : Multiset (A.obj.display.left.obj.obj (op W))) : Prop :=
  (A.nativeLine O U).Null (s.map (displayToNativeSection U A.obj.display W))
theorem nativeDisplayLine_null_iff (L : Line (BandScalarSheaf.onOpen U.isOpenEmbedding O)) {W : Opens X}
    (s : Multiset ((L.action.toDisplay O U).display.left.obj.obj (op W))) :
    (nativeDisplayLine O U L).Null s ↔ L.Null (U := (Opens.map U.inclusion').obj W) (s.map (fun t => t.2)) := by
  unfold DisplayLine.Null
  refine (Line.null_iff_iso (nativeLineDisplayRecovery O U L)
    (s.map (displayToNativeSection U (L.action.toDisplay O U).display W))).trans ?_
  rw [Multiset.map_map]
  have he : (fun t => (nativeLineDisplayRecovery O U L).hom.hom.app (op ((Opens.map U.inclusion').obj W))
      (displayToNativeSection U (L.action.toDisplay O U).display W t)) = (fun t => t.2) := by
    funext t
    exact L.action.displayNativeRecovery_section O U W t
  exact Iff.of_eq (congrArg (fun f : (L.action.toDisplay O U).display.left.obj.obj (op W) →
    L.Sections ((Opens.map U.inclusion').obj W) => L.Null (s.map f)) he)
end BandScalarSheaf
namespace BandScalarSheaf
open BandLine
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U : Opens X}
theorem DisplayAction.toNativeSection_naturality {A B : DisplayAction O U} (f : A ⟶ B)
    (W : Opens X) (s : A.display.left.obj.obj (op W)) :
    (DisplayAction.toNativeMap O U f).hom.app (op ((Opens.map U.inclusion').obj W))
      (displayToNativeSection U A.display W s) =
      displayToNativeSection U B.display W (f.map.left.hom.app (op W) s) := by
  apply Subtype.ext
  exact ConcreteCategory.congr_hom
    (f.map.left.hom.naturality (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op) s
theorem DisplayLine.map_null {A B : DisplayLine O U} (f : A ⟶ B) {W : Opens X}
    {s : Multiset (A.obj.display.left.obj.obj (op W))} (hs : A.Null s) :
    B.Null (s.map (f.hom.map.left.hom.app (op W))) := by
  have hm := Line.map_null ((displayNativeLineFunctor O U).map f) hs
  change (B.nativeLine O U).Null
    ((s.map (f.hom.map.left.hom.app (op W))).map (displayToNativeSection U B.obj.display W))
  rw [Multiset.map_map]
  have he : (fun t => (DisplayAction.toNativeMap O U f.hom).hom.app (op ((Opens.map U.inclusion').obj W))
      (displayToNativeSection U A.obj.display W t)) =
      (fun t => displayToNativeSection U B.obj.display W (f.hom.map.left.hom.app (op W) t)) := by
    funext t
    exact DisplayAction.toNativeSection_naturality f.hom W t
  have hs' := congrArg (fun k : A.obj.display.left.obj.obj (op W) →
    (B.nativeLine O U).Sections ((Opens.map U.inclusion').obj W) => (B.nativeLine O U).Null (s.map k)) he
  change (B.nativeLine O U).Null
    ((s.map (displayToNativeSection U A.obj.display W)).map
      ((DisplayAction.toNativeMap O U f.hom).hom.app (op ((Opens.map U.inclusion').obj W)))) at hm
  rw [Multiset.map_map] at hm
  exact hs'.mp hm
theorem DisplayLine.null_iff_iso {A B : DisplayLine O U} (e : A ≅ B) {W : Opens X}
    (s : Multiset (A.obj.display.left.obj.obj (op W))) :
    A.Null s ↔ B.Null (s.map (e.hom.hom.map.left.hom.app (op W))) := by
  constructor
  · exact DisplayLine.map_null e.hom
  · intro hs
    have hn := DisplayLine.map_null e.inv hs
    have hc : (fun t => e.inv.hom.map.left.hom.app (op W) (e.hom.hom.map.left.hom.app (op W) t)) = id := by
      funext t
      exact congrArg (fun f : A ⟶ A => f.hom.map.left.hom.app (op W) t) e.hom_inv_id
    have he : (s.map (e.hom.hom.map.left.hom.app (op W))).map
        (e.inv.hom.map.left.hom.app (op W)) = s := by
      rw [Multiset.map_map]
      exact (congrArg (fun k => s.map k) hc).trans (Multiset.map_id s)
    exact (congrArg (fun q => A.Null q) he).mp hn
end BandScalarSheaf

namespace BandScalarSheaf
open BandLine
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U : Opens X}
theorem DisplayLine.null_restrict_iff_native (A : DisplayLine O U) {V W : Opens X} (h : V ≤ W)
    (s : Multiset (A.obj.display.left.obj.obj (op W))) :
    A.Null (s.map (A.obj.display.left.obj.map (homOfLE h).op)) ↔
    (A.nativeLine O U).Null ((s.map (displayToNativeSection U A.obj.display W)).map
      ((A.nativeLine O U).action.restrict ((Opens.map U.inclusion').map (homOfLE h)).le)) := by
  change (A.nativeLine O U).Null ((s.map (A.obj.display.left.obj.map (homOfLE h).op)).map
      (displayToNativeSection U A.obj.display V)) ↔ _
  rw [Multiset.map_map, Multiset.map_map]
  have he : (fun t => (A.nativeLine O U).action.restrict ((Opens.map U.inclusion').map (homOfLE h)).le
      (displayToNativeSection U A.obj.display W t)) =
      (fun t => displayToNativeSection U A.obj.display V (A.obj.display.left.obj.map (homOfLE h).op t)) := by
    funext t
    exact displayToNativeSection_restrict U A.obj.display (homOfLE h) t
  exact (Iff.of_eq (congrArg (fun k => (A.nativeLine O U).Null (s.map k)) he)).symm
theorem DisplayLine.null_restrict (A : DisplayLine O U) {V W : Opens X} (h : V ≤ W)
    {s : Multiset (A.obj.display.left.obj.obj (op W))} (hs : A.Null s) :
    A.Null (s.map (A.obj.display.left.obj.map (homOfLE h).op)) :=
  (A.null_restrict_iff_native h s).mpr
    ((A.nativeLine O U).null_restrict ((Opens.map U.inclusion').map (homOfLE h)).le hs)
theorem DisplayLine.null_of_cover (A : DisplayLine O U) {ι : Type u} (V : ι → Opens X) (W : Opens X)
    (h : ∀ i, V i ≤ W) (cover : ∀ x ∈ W, ∃ i, x ∈ V i)
    (s : Multiset (A.obj.display.left.obj.obj (op W)))
    (hs : ∀ i, A.Null (s.map (A.obj.display.left.obj.map (homOfLE (h i)).op))) : A.Null s := by
  apply (A.nativeLine O U).null_of_cover (fun i => (Opens.map U.inclusion').obj (V i))
    ((Opens.map U.inclusion').obj W) (fun i => ((Opens.map U.inclusion').map (homOfLE (h i))).le)
    (fun x hx => cover x.val hx)
  intro i
  exact (A.null_restrict_iff_native (h i) s).mp (hs i)
end BandScalarSheaf
namespace BandScalarSheaf
open BandLine
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U : Opens X}
theorem DisplayAction.toNativeSection_zero (A : DisplayAction O U) (W : Opens X) (h : W ≤ U) :
    displayToNativeSection U A.display W (A.zero W h) =
      (A.toNative O U).zero ((Opens.map U.inclusion').obj W) := by
  apply Subtype.ext
  exact A.restrict_zero (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W) h
theorem DisplayAction.toNativeSection_smul (A : DisplayAction O U) (W : Opens X)
    (a : O.1.obj (op W)) (s : A.display.left.obj.obj (op W)) :
    displayToNativeSection U A.display W (A.smul W a s) =
      (A.toNative O U).smul ((Opens.map U.inclusion').obj W)
        (O.1.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op a)
        (displayToNativeSection U A.display W s) := by
  apply Subtype.ext
  exact A.restrict_smul (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W) a s
theorem DisplayLine.null_empty (A : DisplayLine O U) (W : Opens X) :
    A.Null (0 : Multiset (A.obj.display.left.obj.obj (op W))) :=
  (A.nativeLine O U).null_empty ((Opens.map U.inclusion').obj W)
theorem DisplayLine.null_zero_cons (A : DisplayLine O U) {W : Opens X} (h : W ≤ U)
    (s : Multiset (A.obj.display.left.obj.obj (op W))) : A.Null (A.obj.zero W h ::ₘ s) ↔ A.Null s := by
  unfold DisplayLine.Null
  rw [Multiset.map_cons, DisplayAction.toNativeSection_zero]
  exact (A.nativeLine O U).null_zero_cons _
theorem DisplayLine.null_add (A : DisplayLine O U) {W : Opens X}
    {s t : Multiset (A.obj.display.left.obj.obj (op W))} (hs : A.Null s) (ht : A.Null t) :
    A.Null (s + t) := by
  unfold DisplayLine.Null
  rw [Multiset.map_add]
  exact (A.nativeLine O U).null_add hs ht
theorem DisplayLine.null_smul (A : DisplayLine O U) {W : Opens X} (a : O.1.obj (op W))
    {s : Multiset (A.obj.display.left.obj.obj (op W))} (hs : A.Null s) : A.Null (s.map (A.obj.smul W a)) := by
  have hn := (A.nativeLine O U).null_smul (O.1.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op a) hs
  change (A.nativeLine O U).Null ((s.map (A.obj.smul W a)).map (displayToNativeSection U A.obj.display W))
  change (A.nativeLine O U).Null ((s.map (displayToNativeSection U A.obj.display W)).map
    ((A.obj.toNative O U).smul ((Opens.map U.inclusion').obj W)
      (O.1.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op a))) at hn
  rw [Multiset.map_map] at hn ⊢
  have he : (fun t => displayToNativeSection U A.obj.display W (A.obj.smul W a t)) =
      (fun t => (A.obj.toNative O U).smul ((Opens.map U.inclusion').obj W)
        (O.1.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op a)
        (displayToNativeSection U A.obj.display W t)) := by
    funext t
    exact A.obj.toNativeSection_smul W a t
  exact (congrArg (fun k => (A.nativeLine O U).Null (s.map k)) he).mpr hn
end BandScalarSheaf
namespace BandScalarSheaf
open BandLine
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
theorem nativeDisplayLine_allMaps_recovered
    (L M : Line (BandScalarSheaf.onOpen U.isOpenEmbedding O))
    (f : nativeDisplayLine O U L ⟶ nativeDisplayLine O U M) :
    ∃! g : L ⟶ M, (nativeDisplayLineFunctor O U).map g = f := by
  let F := (nativeDisplayLineEquivalence O U).functor
  refine ⟨F.preimage f, F.map_preimage f, ?_⟩
  intro g hg
  apply F.map_injective
  exact hg.trans (F.map_preimage f).symm
end BandScalarSheaf

namespace BandScalarSheaf
variable {X : TopCat.{u}}
open SquareKit.SheafOpenCoverDescent
variable (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
/-- The actual carrier display, including its represented-open projection. -/
def DisplayAction.carrierFunctor : DisplayAction O U ⥤ Over (openSheaf U) where
  obj A := A.display
  map f := f.map
  map_id _ := rfl
  map_comp _ _ := rfl
instance : (DisplayAction.carrierFunctor O U).Faithful where
  map_injective h := DisplayAction.Hom.ext h

theorem nativeDisplayAction_carrier :
    nativeDisplayActionFunctor O U ⋙ DisplayAction.carrierFunctor O U =
      Action.carrierFunctor (BandScalarSheaf.onOpen U.isOpenEmbedding O) ⋙
        (nativeDisplayEquivalence U).functor := rfl

theorem displayNativeAction_carrier :
    displayNativeActionFunctor O U ⋙ Action.carrierFunctor (BandScalarSheaf.onOpen U.isOpenEmbedding O) =
      DisplayAction.carrierFunctor O U ⋙ (nativeDisplayEquivalence U).inverse := rfl
end BandScalarSheaf
namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) (U : Opens X)
theorem restrictionAction_carrier :
    BandScalarSheaf.restrictionFunctor (O := O) U.isOpenEmbedding ⋙
      Action.carrierFunctor (BandScalarSheaf.onOpen U.isOpenEmbedding O) =
    Action.carrierFunctor O ⋙ nativeRestrictionFunctor U := rfl

def restrictionActionDisplayPullback :
    BandScalarSheaf.restrictionFunctor (O := O) U.isOpenEmbedding ⋙
      nativeDisplayActionFunctor O U ⋙ DisplayAction.carrierFunctor O U ≅
    Action.carrierFunctor O ⋙ globalDisplayFunctor ⋙
      Over.pullback (inclusion (show U ≤ ⊤ from le_top)) :=
  Functor.isoWhiskerLeft (Action.carrierFunctor O) (restrictionPullbackNatIso U)
end BandScalarSheaf

namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U : Opens X}
/-- Actual supported displayed sections and native sections, with both
restriction composites proved to be identities. -/
def DisplayAction.supportedSectionEquiv (A : DisplayAction O U) (W : Opens X) (h : W ≤ U) :
    A.display.left.obj.obj (op W) ≃ (A.toNative O U).Sections ((Opens.map U.inclusion').obj W) where
  toFun := displayToNativeSection U A.display W
  invFun s := A.display.left.obj.map (homOfLE (show W ≤ (imageFunctor U).obj ((Opens.map U.inclusion').obj W) from
    fun x hx => ⟨⟨x, h hx⟩, hx, rfl⟩)).op s.1
  left_inv s := by
    change (A.display.left.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op ≫
      A.display.left.obj.map (homOfLE _).op) s = s
    rw [← A.display.left.obj.map_comp]
    change A.display.left.obj.map (𝟙 _) s = s
    rw [A.display.left.obj.map_id]
    rfl
  right_inv s := by
    apply Subtype.ext
    change (A.display.left.obj.map (homOfLE _).op ≫
      A.display.left.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op) s.1 = s.1
    rw [← A.display.left.obj.map_comp]
    change A.display.left.obj.map (𝟙 _) s.1 = s.1
    rw [A.display.left.obj.map_id]
    rfl
end BandScalarSheaf
namespace BandScalarSheaf
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U : Opens X}
theorem DisplayAction.supportedSectionEquiv_restrict (A : DisplayAction O U)
    {V W : Opens X} (i : V ≤ W) (h : W ≤ U) (s) :
    A.supportedSectionEquiv V (i.trans h) (A.display.left.obj.map (homOfLE i).op s) =
      ((A.toNative O U).openDirectImage U.isOpenEmbedding O).restrict i
        (A.supportedSectionEquiv W h s) :=
  (displayToNativeSection_restrict U A.display (homOfLE i) s).symm

theorem DisplayAction.supportedSectionEquiv_zero (A : DisplayAction O U)
    (W : Opens X) (h : W ≤ U) :
    A.supportedSectionEquiv W h (A.zero W h) =
      ((A.toNative O U).openDirectImage U.isOpenEmbedding O).zero W :=
  A.toNativeSection_zero W h

theorem DisplayAction.supportedSectionEquiv_smul (A : DisplayAction O U)
    (W : Opens X) (h : W ≤ U) (a : O.1.obj (op W)) (s) :
    A.supportedSectionEquiv W h (A.smul W a s) =
      ((A.toNative O U).openDirectImage U.isOpenEmbedding O).smul W a
        (A.supportedSectionEquiv W h s) :=
  A.toNativeSection_smul W a s
end BandScalarSheaf
namespace BandScalarSheaf
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U T V : Opens X}
structure DisplayAction.LocalMap (A : DisplayAction O U) (B : DisplayAction O T)
    (hU : V ≤ U) (hT : V ≤ T) where
  app (W : Opens X) (h : W ≤ V) : A.display.left.obj.obj (op W) → B.display.left.obj.obj (op W)
  naturality {W Z : Opens X} (i : W ≤ Z) (h : Z ≤ V) (s) :
    app W (i.trans h) (A.display.left.obj.map (homOfLE i).op s) =
      B.display.left.obj.map (homOfLE i).op (app Z h s)
  map_zero (W) (h : W ≤ V) : app W h (A.zero W (h.trans hU)) = B.zero W (h.trans hT)
  map_smul (W) (h : W ≤ V) (a) (s) : app W h (A.smul W a s) = B.smul W a (app W h s)
end BandScalarSheaf
namespace BandScalarSheaf
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U T V : Opens X}
variable {A : DisplayAction O U} {B : DisplayAction O T} {hU : V ≤ U} {hT : V ≤ T}
def DisplayAction.LocalMap.toNative (f : DisplayAction.LocalMap A B hU hT) :
    LocalHom ((A.toNative O U).openDirectImage U.isOpenEmbedding O)
      ((B.toNative O T).openDirectImage T.isOpenEmbedding O) V where
  app W h s := B.supportedSectionEquiv W (h.trans hT)
    (f.app W h ((A.supportedSectionEquiv W (h.trans hU)).symm s))
  naturality {W Z} i h s := by
    obtain ⟨s, rfl⟩ := (A.supportedSectionEquiv Z (h.trans hU)).surjective s
    rw [← A.supportedSectionEquiv_restrict i (h.trans hU), Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, f.naturality, B.supportedSectionEquiv_restrict]
  map_zero W h := by
    rw [← A.supportedSectionEquiv_zero W (h.trans hU), Equiv.symm_apply_apply,
      f.map_zero, B.supportedSectionEquiv_zero]
  map_smul W h a s := by
    obtain ⟨s, rfl⟩ := (A.supportedSectionEquiv W (h.trans hU)).surjective s
    rw [← A.supportedSectionEquiv_smul W (h.trans hU), Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, f.map_smul, B.supportedSectionEquiv_smul]
end BandScalarSheaf
namespace BandScalarSheaf
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U T V : Opens X}
variable {A : DisplayAction O U} {B : DisplayAction O T} (hU : V ≤ U) (hT : V ≤ T)
def DisplayAction.LocalMap.ofNative
    (f : LocalHom ((A.toNative O U).openDirectImage U.isOpenEmbedding O)
      ((B.toNative O T).openDirectImage T.isOpenEmbedding O) V) :
    DisplayAction.LocalMap A B hU hT where
  app W h s := (B.supportedSectionEquiv W (h.trans hT)).symm
    (f.app W h (A.supportedSectionEquiv W (h.trans hU) s))
  naturality {W Z} i h s := by
    apply (B.supportedSectionEquiv W ((i.trans h).trans hT)).injective
    rw [Equiv.apply_symm_apply, A.supportedSectionEquiv_restrict, f.naturality,
      B.supportedSectionEquiv_restrict i (h.trans hT), Equiv.apply_symm_apply]
  map_zero W h := by
    apply (B.supportedSectionEquiv W (h.trans hT)).injective
    rw [Equiv.apply_symm_apply, A.supportedSectionEquiv_zero, f.map_zero,
      B.supportedSectionEquiv_zero]
  map_smul W h a s := by
    apply (B.supportedSectionEquiv W (h.trans hT)).injective
    rw [Equiv.apply_symm_apply, A.supportedSectionEquiv_smul, f.map_smul,
      B.supportedSectionEquiv_smul, Equiv.apply_symm_apply]

@[ext] theorem DisplayAction.LocalMap.ext {f g : DisplayAction.LocalMap A B hU hT}
    (h : ∀ W hW s, f.app W hW s = g.app W hW s) : f = g := by
  have he : f.app = g.app := by funext W hW s; exact h W hW s
  cases f
  cases g
  cases he
  rfl

def DisplayAction.localMapEquiv : DisplayAction.LocalMap A B hU hT ≃
    LocalHom ((A.toNative O U).openDirectImage U.isOpenEmbedding O)
      ((B.toNative O T).openDirectImage T.isOpenEmbedding O) V where
  toFun := DisplayAction.LocalMap.toNative
  invFun := DisplayAction.LocalMap.ofNative hU hT
  left_inv f := by
    apply DisplayAction.LocalMap.ext
    intro W h s
    exact (congrArg (fun t => (B.supportedSectionEquiv W (h.trans hT)).symm
      (B.supportedSectionEquiv W (h.trans hT) (f.app W h t)))
      ((A.supportedSectionEquiv W (h.trans hU)).symm_apply_apply s)).trans
      ((B.supportedSectionEquiv W (h.trans hT)).symm_apply_apply _)
  right_inv f := by
    apply LocalHom.ext
    intro W h s
    change B.supportedSectionEquiv W (h.trans hT)
      ((B.supportedSectionEquiv W (h.trans hT)).symm
        (f.app W h (A.supportedSectionEquiv W (h.trans hU)
          ((A.supportedSectionEquiv W (h.trans hU)).symm s)))) = f.app W h s
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
end BandScalarSheaf
namespace BandScalarSheaf
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) {ι : Type u} (U : ι → Opens X)
/-- Independent displayed scalar actions and all-common-subopen transition
maps. Effectivity is derived below, not part of this input. -/
structure DisplayOpenActionData where
  localAction (i : ι) : DisplayAction O (U i)
  transition (i j : ι) : DisplayAction.LocalMap (localAction j) (localAction i)
    (show U i ⊓ U j ≤ U j from inf_le_right) (show U i ⊓ U j ≤ U i from inf_le_left)
  identity (i : ι) (W : Opens X) (h : W ≤ U i) (s) :
    (transition i i).app W (le_inf h h) s = s
  cocycle (i j k : ι) (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) (s) :
    (transition i j).app W (le_inf hi hj) ((transition j k).app W (le_inf hj hk) s) =
      (transition i k).app W (le_inf hi hk) s
namespace DisplayOpenActionData
variable {O U} (d : DisplayOpenActionData O U)
def toNative : NativeOpenActionData O U where
  localAction i := (d.localAction i).toNative O (U i)
  transition i j := (d.transition i j).toNative
  identity i W h s := by
    change (d.localAction i).supportedSectionEquiv W _
      ((d.transition i i).app W _ ((d.localAction i).supportedSectionEquiv W _ |>.symm <| s)) = s
    rw [d.identity i W h, Equiv.apply_symm_apply]
  cocycle i j k W hi hj hk s := by
    change (d.localAction i).supportedSectionEquiv W _
      ((d.transition i j).app W _ ((d.localAction j).supportedSectionEquiv W _ |>.symm <|
        (d.localAction j).supportedSectionEquiv W _ ((d.transition j k).app W _
          ((d.localAction k).supportedSectionEquiv W _ |>.symm <| s)))) =
      (d.localAction i).supportedSectionEquiv W _ ((d.transition i k).app W _
        ((d.localAction k).supportedSectionEquiv W _ |>.symm <| s))
    rw [Equiv.symm_apply_apply, d.cocycle i j k W hi hj hk]
end DisplayOpenActionData
end BandScalarSheaf
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable (d : DisplayOpenActionData O U)
def action : Action.{u,u,u} O := d.toNative.action
def recovery (i : ι) : (d.action.onOpen (U i).isOpenEmbedding).toDisplay O (U i) ≅ d.localAction i :=
  (nativeDisplayActionFunctor O (U i)).mapIso (d.toNative.recovery i) ≪≫
    (d.localAction i).nativeDisplayRecovery O (U i)
variable (e : DisplayOpenActionData O U)
structure Hom where
  localMap (i : ι) : d.localAction i ⟶ e.localAction i
  compatible (i j : ι) (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j) (s) :
    (localMap i).map.left.hom.app (op W) ((d.transition i j).app W (le_inf hi hj) s) =
      (e.transition i j).app W (le_inf hi hj) ((localMap j).map.left.hom.app (op W) s)
variable {d e}
def Hom.toNative (a : Hom d e) : NativeOpenActionData.Hom d.toNative e.toNative where
  localMap i := DisplayAction.toNativeMap O (U i) (a.localMap i)
  compatible i j W hi hj s := by
    have he i : (d.toNative.localMapEquiv e.toNative i).symm
        (DisplayAction.toNativeMap O (U i) (a.localMap i)) =
        (Action.Hom.openDirectImage (U i).isOpenEmbedding O
          (DisplayAction.toNativeMap O (U i) (a.localMap i))).local (U i) := by
      apply (d.toNative.localMapEquiv e.toNative i).injective
      rw [Equiv.apply_symm_apply]
      exact (NativeOpenActionData.localMapEquiv_openDirectImage d.toNative e.toNative i (DisplayAction.toNativeMap O (U i) (a.localMap i))).symm
    rw [he i, he j]
    obtain ⟨s, rfl⟩ := ((d.localAction j).supportedSectionEquiv W hj).surjective s
    change (DisplayAction.toNativeMap O (U i) (a.localMap i)).hom.app _
      ((d.localAction i).supportedSectionEquiv W hi
        ((d.transition i j).app W (le_inf hi hj)
          (((d.localAction j).supportedSectionEquiv W hj).symm
            ((d.localAction j).supportedSectionEquiv W hj s)))) = _
    rw [Equiv.symm_apply_apply]
    change (DisplayAction.toNativeMap O (U i) (a.localMap i)).hom.app _
      (SquareKit.SheafOpenCoverDescent.displayToNativeSection (U i) (d.localAction i).display W
        ((d.transition i j).app W (le_inf hi hj) s)) = _
    rw [DisplayAction.toNativeSection_naturality]
    change (e.localAction i).supportedSectionEquiv W hi
      ((a.localMap i).map.left.hom.app (op W) ((d.transition i j).app W (le_inf hi hj) s)) =
      (e.localAction i).supportedSectionEquiv W hi ((e.transition i j).app W (le_inf hi hj)
        (((e.localAction j).supportedSectionEquiv W hj).symm
          ((DisplayAction.toNativeMap O (U j) (a.localMap j)).hom.app _
            (SquareKit.SheafOpenCoverDescent.displayToNativeSection (U j) (d.localAction j).display W s))))
    rw [DisplayAction.toNativeSection_naturality]
    change _ = (e.localAction i).supportedSectionEquiv W hi ((e.transition i j).app W (le_inf hi hj)
      (((e.localAction j).supportedSectionEquiv W hj).symm
        ((e.localAction j).supportedSectionEquiv W hj ((a.localMap j).map.left.hom.app (op W) s))))
    rw [Equiv.symm_apply_apply, a.compatible i j W hi hj]
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U : Opens X}
def DisplayAction.nativeHomEquiv (A B : DisplayAction O U) :
    (A ⟶ B) ≃ (A.toNative O U ⟶ B.toNative O U) :=
  (Functor.FullyFaithful.ofFullyFaithful (nativeDisplayActionEquivalence O U).inverse).homEquiv
end BandScalarSheaf
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable {d e : DisplayOpenActionData O U}
def Hom.ofNative (a : NativeOpenActionData.Hom d.toNative e.toNative) : Hom d e where
  localMap i := ((d.localAction i).nativeHomEquiv (e.localAction i)).symm (a.localMap i)
  compatible i j W hi hj s := by
    let b i := ((d.localAction i).nativeHomEquiv (e.localAction i)).symm (a.localMap i)
    have hb i : DisplayAction.toNativeMap O (U i) (b i) = a.localMap i :=
      ((d.localAction i).nativeHomEquiv (e.localAction i)).apply_symm_apply _
    have he i : (d.toNative.localMapEquiv e.toNative i).symm (a.localMap i) =
        (Action.Hom.openDirectImage (U i).isOpenEmbedding O (a.localMap i)).local (U i) := by
      apply (d.toNative.localMapEquiv e.toNative i).injective
      rw [Equiv.apply_symm_apply]
      exact (NativeOpenActionData.localMapEquiv_openDirectImage d.toNative e.toNative i (a.localMap i)).symm
    have hc := a.compatible i j W hi hj ((d.localAction j).supportedSectionEquiv W hj s)
    rw [he i, he j, ← hb i, ← hb j] at hc
    change (DisplayAction.toNativeMap O (U i) (b i)).hom.app _
      ((d.localAction i).supportedSectionEquiv W hi ((d.transition i j).app W (le_inf hi hj)
        (((d.localAction j).supportedSectionEquiv W hj).symm
          ((d.localAction j).supportedSectionEquiv W hj s)))) =
      (e.localAction i).supportedSectionEquiv W hi ((e.transition i j).app W (le_inf hi hj)
        (((e.localAction j).supportedSectionEquiv W hj).symm
          ((DisplayAction.toNativeMap O (U j) (b j)).hom.app _
            (SquareKit.SheafOpenCoverDescent.displayToNativeSection (U j) (d.localAction j).display W s)))) at hc
    rw [Equiv.symm_apply_apply, DisplayAction.toNativeSection_naturality] at hc
    change (DisplayAction.toNativeMap O (U i) (b i)).hom.app _
      (SquareKit.SheafOpenCoverDescent.displayToNativeSection (U i) (d.localAction i).display W
        ((d.transition i j).app W (le_inf hi hj) s)) =
      (e.localAction i).supportedSectionEquiv W hi ((e.transition i j).app W (le_inf hi hj)
        (((e.localAction j).supportedSectionEquiv W hj).symm
          ((e.localAction j).supportedSectionEquiv W hj ((b j).map.left.hom.app (op W) s)))) at hc
    rw [DisplayAction.toNativeSection_naturality, Equiv.symm_apply_apply] at hc
    exact ((e.localAction i).supportedSectionEquiv W hi).injective hc
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable {d e : DisplayOpenActionData O U}
@[ext] theorem Hom.ext {a b : Hom d e} (h : ∀ i, a.localMap i = b.localMap i) : a = b := by
  have he : a.localMap = b.localMap := funext h
  cases a
  cases b
  cases he
  rfl

def homNativeEquiv (d e : DisplayOpenActionData O U) : Hom d e ≃ NativeOpenActionData.Hom d.toNative e.toNative where
  toFun := Hom.toNative
  invFun := Hom.ofNative
  left_inv a := by
    apply Hom.ext
    intro i
    exact ((d.localAction i).nativeHomEquiv (e.localAction i)).symm_apply_apply (a.localMap i)
  right_inv a := by
    apply NativeOpenActionData.Hom.ext
    intro i
    exact ((d.localAction i).nativeHomEquiv (e.localAction i)).apply_symm_apply (a.localMap i)

/-- Every compatible displayed map is uniquely recovered from the actual
global compatible-section construction. -/
def homEquiv (d e : DisplayOpenActionData O U) : (d.action ⟶ e.action) ≃ Hom d e :=
  (d.toNative.homEquiv e.toNative).trans (homNativeEquiv d e).symm
end BandScalarSheaf.DisplayOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable (d : NativeOpenActionData O U)
def displayPresentation : NativeOpenActionData O U :=
  d.transport (fun i => ((d.localAction i).toDisplay O (U i)).toNative O (U i))
    (fun i => ((d.localAction i).displayNativeRecovery O (U i)).symm)
def toDisplay : DisplayOpenActionData O U where
  localAction i := (d.localAction i).toDisplay O (U i)
  transition i j := DisplayAction.LocalMap.ofNative inf_le_right inf_le_left
    (d.displayPresentation.transition i j)
  identity i W h s := by
    apply ((d.localAction i).toDisplay O (U i)).supportedSectionEquiv W h |>.injective
    change ((d.localAction i).toDisplay O (U i)).supportedSectionEquiv W h
      ((((d.localAction i).toDisplay O (U i)).supportedSectionEquiv W h).symm
        ((d.displayPresentation.transition i i).app W (le_inf h h)
          (((d.localAction i).toDisplay O (U i)).supportedSectionEquiv W h s))) = _
    rw [Equiv.apply_symm_apply, d.displayPresentation.identity i W h]
  cocycle i j k W hi hj hk s := by
    apply ((d.localAction i).toDisplay O (U i)).supportedSectionEquiv W hi |>.injective
    change ((d.localAction i).toDisplay O (U i)).supportedSectionEquiv W hi
      ((((d.localAction i).toDisplay O (U i)).supportedSectionEquiv W hi).symm
        ((d.displayPresentation.transition i j).app W (le_inf hi hj)
          (((d.localAction j).toDisplay O (U j)).supportedSectionEquiv W hj
            ((((d.localAction j).toDisplay O (U j)).supportedSectionEquiv W hj).symm
              ((d.displayPresentation.transition j k).app W (le_inf hj hk)
                (((d.localAction k).toDisplay O (U k)).supportedSectionEquiv W hk s)))))) =
      ((d.localAction i).toDisplay O (U i)).supportedSectionEquiv W hi
        ((((d.localAction i).toDisplay O (U i)).supportedSectionEquiv W hi).symm
          ((d.displayPresentation.transition i k).app W (le_inf hi hk)
            (((d.localAction k).toDisplay O (U k)).supportedSectionEquiv W hk s)))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      d.displayPresentation.cocycle i j k W hi hj hk]
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable (d : NativeOpenActionData O U)
theorem toDisplay_transition (i j : ι) :
    d.toDisplay.toNative.transition i j = d.displayPresentation.transition i j :=
  (DisplayAction.localMapEquiv (A := (d.localAction j).toDisplay O (U j))
    (B := (d.localAction i).toDisplay O (U i)) inf_le_right inf_le_left).apply_symm_apply _

def displayPresentationHom : d.toDisplay.toNative ⟶ d.displayPresentation where
  localMap i := 𝟙 _
  compatible i j W hi hj s := by
    rw [localMapEquiv_symm, localMapEquiv_symm]
    change (d.toDisplay.toNative.transition i j).app W (le_inf hi hj) s =
      (d.displayPresentation.transition i j).app W (le_inf hi hj) s
    rw [d.toDisplay_transition]
def displayPresentationInv : d.displayPresentation ⟶ d.toDisplay.toNative where
  localMap i := 𝟙 _
  compatible i j W hi hj s := by
    rw [localMapEquiv_symm, localMapEquiv_symm]
    change (d.displayPresentation.transition i j).app W (le_inf hi hj) s =
      (d.toDisplay.toNative.transition i j).app W (le_inf hi hj) s
    rw [d.toDisplay_transition]
def displayPresentationIso : d.toDisplay.toNative ≅ d.displayPresentation where
  hom := d.displayPresentationHom
  inv := d.displayPresentationInv
  hom_inv_id := by
    apply Hom.ext
    intro i
    rw [compose_local, identity_local]
    exact Category.id_comp _
  inv_hom_id := by
    apply Hom.ext
    intro i
    rw [compose_local, identity_local]
    exact Category.id_comp _
/-- Recover the original native transition data, not only its local objects. -/
def displayRecovery : d.toDisplay.toNative ≅ d :=
  d.displayPresentationIso ≪≫ (d.transportIso
    (fun i => ((d.localAction i).toDisplay O (U i)).toNative O (U i))
    (fun i => ((d.localAction i).displayNativeRecovery O (U i)).symm)).symm
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
def Hom.identity (d : DisplayOpenActionData O U) : Hom d d := d.homEquiv d (𝟙 d.action)
def Hom.compose {d e z : DisplayOpenActionData O U} (a : Hom d e) (b : Hom e z) : Hom d z :=
  d.homEquiv z ((d.homEquiv e).symm a ≫ (e.homEquiv z).symm b)
instance : Category (DisplayOpenActionData O U) where
  Hom := Hom
  id := Hom.identity
  comp := Hom.compose
  id_comp {d e} a := by
    apply (d.homEquiv e).symm.injective
    simp only [Hom.compose, Hom.identity, Equiv.symm_apply_apply, Category.id_comp]
  comp_id {d e} a := by
    apply (d.homEquiv e).symm.injective
    simp only [Hom.compose, Hom.identity, Equiv.symm_apply_apply, Category.comp_id]
  assoc {a b c d} f g h := by
    apply (a.homEquiv d).symm.injective
    simp only [Hom.compose, Equiv.symm_apply_apply, Category.assoc]
def descentFunctor : DisplayOpenActionData O U ⥤ Action.{u,u,u} O where
  obj d := d.action
  map {d e} a := (d.homEquiv e).symm a
  map_id d := (d.homEquiv d).symm_apply_apply (𝟙 d.action)
  map_comp {d _e z} _a _b := (d.homEquiv z).symm_apply_apply _
def descentFullyFaithful : (descentFunctor (O := O) (U := U)).FullyFaithful where
  preimage {d e} f := d.homEquiv e f
  map_preimage {d e} f := (d.homEquiv e).symm_apply_apply f
  preimage_map {d e} f := (d.homEquiv e).apply_symm_apply f

def globalRecovery (A : Action.{u,u,u} O) (cover : ∀ x : X, ∃ i, x ∈ U i) :
    ((NativeOpenActionData.ofGlobal (U := U) A).toDisplay).action ≅ A :=
  NativeOpenActionData.descentFunctor.mapIso ((NativeOpenActionData.ofGlobal (U := U) A).displayRecovery) ≪≫
    (NativeOpenActionData.globalRecovery A cover).symm

/-- Independent displayed scalar transition data are effective on an actual
open cover, with all compatible maps retained. -/
def descentEquivalence (cover : ∀ x : X, ∃ i, x ∈ U i) :
    DisplayOpenActionData O U ≌ Action.{u,u,u} O := by
  let F := descentFunctor (O := O) (U := U)
  letI : F.Full := descentFullyFaithful.full
  letI : F.Faithful := descentFullyFaithful.faithful
  letI : F.EssSurj := ⟨fun A => ⟨(NativeOpenActionData.ofGlobal (U := U) A).toDisplay,
    ⟨globalRecovery A cover⟩⟩⟩
  letI : F.IsEquivalence := {}
  exact F.asEquivalence
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
theorem toNative_homEquiv (d e : DisplayOpenActionData O U) (f : d.action ⟶ e.action) :
    (d.homEquiv e f).toNative = d.toNative.homEquiv e.toNative f :=
  (homNativeEquiv d e).apply_symm_apply _
def toNativeFunctor : DisplayOpenActionData O U ⥤ NativeOpenActionData O U where
  obj d := d.toNative
  map a := a.toNative
  map_id d := toNative_homEquiv d d (𝟙 d.action)
  map_comp {d e z} a b := by
    change (d.homEquiv z ((d.homEquiv e).symm a ≫ (e.homEquiv z).symm b)).toNative = _
    rw [toNative_homEquiv]
    rfl

theorem identity_local (d : DisplayOpenActionData O U) (i : ι) :
    (𝟙 d : d ⟶ d).localMap i = 𝟙 (d.localAction i) := by
  apply ((d.localAction i).nativeHomEquiv (d.localAction i)).injective
  have h := congrArg (fun a : d.toNative ⟶ d.toNative => a.localMap i)
    (toNativeFunctor.map_id d)
  rw [NativeOpenActionData.identity_local] at h
  exact h

theorem compose_local {d e z : DisplayOpenActionData O U} (a : d ⟶ e) (b : e ⟶ z) (i : ι) :
    (a ≫ b).localMap i = a.localMap i ≫ b.localMap i := by
  apply ((d.localAction i).nativeHomEquiv (z.localAction i)).injective
  have h := congrArg (fun a : d.toNative ⟶ z.toNative => a.localMap i)
    (toNativeFunctor.map_comp a b)
  rw [NativeOpenActionData.compose_local] at h
  exact h
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
theorem recovery_naturality {d e : DisplayOpenActionData O U} (a : d ⟶ e) (i : ι) :
    (nativeDisplayActionFunctor O (U i)).map ((descentFunctor.map a).onOpen (U i).isOpenEmbedding) ≫
      (e.recovery i).hom = (d.recovery i).hom ≫ a.localMap i := by
  let F := nativeDisplayActionFunctor O (U i)
  have hn := NativeOpenActionData.recovery_naturality a.toNative i
  have hf := congrArg F.map hn
  rw [F.map_comp, F.map_comp] at hf
  change F.map ((NativeOpenActionData.descentFunctor.map a.toNative).onOpen (U i).isOpenEmbedding) ≫
    (F.map (e.toNative.recovery i).hom ≫ ((e.localAction i).nativeDisplayRecovery O (U i)).hom) =
    (F.map (d.toNative.recovery i).hom ≫ ((d.localAction i).nativeDisplayRecovery O (U i)).hom) ≫ a.localMap i
  rw [← Category.assoc, hf, Category.assoc]
  exact (congrArg (fun k => F.map (d.toNative.recovery i).hom ≫ k)
    (DisplayAction.nativeDisplayRecovery_naturality O (U i) (a.localMap i))).trans
    (Category.assoc _ _ _).symm
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
theorem descent_isIso_iff {d e : DisplayOpenActionData O U} (a : d ⟶ e) :
    IsIso (descentFunctor.map a) ↔ IsIso a := by
  constructor
  · intro h
    have : IsIso (descentFunctor.map a) := h
    exact descentFullyFaithful.isIso_of_isIso_map a
  · intro h
    infer_instance
end BandScalarSheaf.DisplayOpenActionData

namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable (d : DisplayOpenActionData O U)
/-- Local regularity of the independent original displayed actions. -/
def IsLocallyRegular : Prop := ∀ i, DisplayAction.IsLocallyRegular O (U i) (d.localAction i)
def line (cover : ∀ x : X, ∃ i, x ∈ U i) (h : d.IsLocallyRegular) : Line O :=
  d.toNative.line cover h
def localLine (h : d.IsLocallyRegular) (i : ι) : DisplayLine O (U i) :=
  ⟨d.localAction i, h i⟩
def lineRecovery (cover : ∀ x : X, ∃ i, x ∈ U i) (h : d.IsLocallyRegular) (i : ι) :
    nativeDisplayLine O (U i) ((d.line cover h).onOpen (U i).isOpenEmbedding) ≅ d.localLine h i :=
  ObjectProperty.isoMk (DisplayAction.IsLocallyRegular O (U i)) (d.recovery i)
theorem lineRecovery_null (cover : ∀ x : X, ∃ i, x ∈ U i) (h : d.IsLocallyRegular)
    (i : ι) (W : Opens X)
    (s : Multiset ((nativeDisplayLine O (U i) ((d.line cover h).onOpen (U i).isOpenEmbedding)).obj.display.left.obj.obj (op W))) :
    (nativeDisplayLine O (U i) ((d.line cover h).onOpen (U i).isOpenEmbedding)).Null s ↔
      (d.localLine h i).Null (s.map ((d.lineRecovery cover h i).hom.hom.map.left.hom.app (op W))) :=
  DisplayLine.null_iff_iso (d.lineRecovery cover h i) s
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X : TopCat.{u}} {ι : Type u}
abbrev LineData (O : TopCat.Sheaf BandCat.{u} X) (U : ι → Opens X) :=
  ObjectProperty.FullSubcategory (fun d : DisplayOpenActionData O U => d.IsLocallyRegular)
variable {O : TopCat.Sheaf BandCat.{u} X} {U : ι → Opens X}
def lineDescentFunctor (cover : ∀ x : X, ∃ i, x ∈ U i) : LineData O U ⥤ Line O where
  obj d := d.obj.line cover d.property
  map a := descentFunctor.map a.hom
  map_id d := descentFunctor.map_id d.obj
  map_comp a b := descentFunctor.map_comp a.hom b.hom
def lineDescentFullyFaithful (cover : ∀ x : X, ∃ i, x ∈ U i) :
    (lineDescentFunctor (O := O) cover).FullyFaithful where
  preimage {d e} f := ObjectProperty.homMk (d.obj.homEquiv e.obj f)
  map_preimage {d e} f := (d.obj.homEquiv e.obj).symm_apply_apply f
  preimage_map {d e} f := by
    apply ObjectProperty.hom_ext
    exact (d.obj.homEquiv e.obj).apply_symm_apply f.hom

def ofGlobalLine (L : Line O) : LineData O U :=
  ⟨(NativeOpenActionData.ofGlobal (U := U) L.action).toDisplay,
    fun i => (nativeDisplayLine O (U i) (L.onOpen (U i).isOpenEmbedding)).property⟩
def globalLineRecovery (L : Line O) (cover : ∀ x : X, ∃ i, x ∈ U i) :
    (lineDescentFunctor cover).obj (ofGlobalLine L) ≅ L where
  hom := (globalRecovery L.action cover).hom
  inv := (globalRecovery L.action cover).inv
  hom_inv_id := (globalRecovery L.action cover).hom_inv_id
  inv_hom_id := (globalRecovery L.action cover).inv_hom_id

def lineDescentEquivalence (cover : ∀ x : X, ∃ i, x ∈ U i) : LineData O U ≌ Line O := by
  let F := lineDescentFunctor (O := O) cover
  letI : F.Full := (lineDescentFullyFaithful cover).full
  letI : F.Faithful := (lineDescentFullyFaithful cover).faithful
  letI : F.EssSurj := ⟨fun L => ⟨ofGlobalLine L, ⟨globalLineRecovery L cover⟩⟩⟩
  letI : F.IsEquivalence := {}
  exact F.asEquivalence
end BandScalarSheaf.DisplayOpenActionData

namespace BandScalarSheaf.DisplayOpenActionData
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable (d : DisplayOpenActionData O U)
def splitLocal (i : ι) : SquareKit.SplitSheaf.Ty (openSheaf (U i)) :=
  SquareKit.SplitSheaf.fromOver.obj (d.localAction i).display

def splitTransition {Y : CategoryTheory.Sheaf (J (X := X)) (Type u)} {i j : ι}
    (f : Y ⟶ openSheaf (U i)) (g : Y ⟶ openSheaf (U j)) :
    (SquareKit.SplitSheaf.restriction f).obj (d.splitLocal i) ⟶
      (SquareKit.SplitSheaf.restriction g).obj (d.splitLocal j) where
  app x := TypeCat.ofHom fun s =>
    ⟨(d.transition j i).app x.obj.unop
      (le_inf (g.hom.app x.obj x.val).down.le (f.hom.app x.obj x.val).down.le) s.1, by
        apply ULift.ext
        change (_ : x.obj.unop ⟶ U j) = _
        exact Subsingleton.elim _ _⟩
  naturality {x y} k := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact (d.transition j i).naturality k.hom.unop.le
      (le_inf (g.hom.app x.obj x.val).down.le (f.hom.app x.obj x.val).down.le) s.1
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable (d : DisplayOpenActionData O U)
/-- Actual fixed-site descent data from the original displayed transitions,
including arbitrary test sheaves over pairs of cover opens. -/
def splitData :
    (SquareKit.SplitSheaf.pseudofunctor (J := J (X := X))).DescentData
      (fun i => inclusion (show U i ≤ ⊤ from le_top)) where
  obj := d.splitLocal
  hom {_} _ {_ _} f g _ _ := d.splitTransition f g
  pullHom_hom {_ _} g q q' hq {_ _} f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
    subst gf₁ gf₂
    rfl
  hom_self {_} q {_} g hg := by
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact d.identity _ x.obj.unop (g.hom.app x.obj x.val).down.le s.1
  hom_comp {_} q {_ _ _} f g h hf hg hh := by
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact d.cocycle _ _ _ x.obj.unop (h.hom.app x.obj x.val).down.le
      (g.hom.app x.obj x.val).down.le (f.hom.app x.obj x.val).down.le s.1
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
def splitMap {d e : DisplayOpenActionData O U} (a : d ⟶ e) : d.splitData ⟶ e.splitData where
  hom i := SquareKit.SplitSheaf.fromOver.map (a.localMap i).map
  comm {_} q {_ _} f g hf hg := by
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact (a.compatible _ _ x.obj.unop (g.hom.app x.obj x.val).down.le
      (f.hom.app x.obj x.val).down.le s.1).symm

def splitFunctor : DisplayOpenActionData O U ⥤
    (SquareKit.SplitSheaf.pseudofunctor (J := J (X := X))).DescentData
      (fun i => inclusion (show U i ≤ ⊤ from le_top)) where
  obj d := d.splitData
  map a := splitMap a
  map_id d := by
    apply Pseudofunctor.DescentData.Hom.ext
    funext i
    change SquareKit.SplitSheaf.fromOver.map ((𝟙 d : d ⟶ d).localMap i).map = _
    rw [identity_local]
    rfl
  map_comp a b := by
    apply Pseudofunctor.DescentData.Hom.ext
    funext i
    change SquareKit.SplitSheaf.fromOver.map ((a ≫ b).localMap i).map = _
    rw [compose_local]
    rfl
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable (d : DisplayOpenActionData O U)
def splitGlobal : SquareKit.SplitSheaf.Ty (openSheaf (⊤ : Opens X)) :=
  SquareKit.SplitSheaf.fromOver.obj (globalDisplayFunctor.obj d.action.sheaf)
def splitGlobalLocalHom (i : ι) :
    (SquareKit.SplitSheaf.restriction (inclusion (show U i ≤ ⊤ from le_top))).obj d.splitGlobal ⟶
      d.splitLocal i where
  app x := TypeCat.ofHom fun s =>
    ⟨((d.localAction i).supportedSectionEquiv x.obj.unop x.val.down.le).symm
      ((d.toNative.toAmbient.projection i).app x.obj.unop x.val.down.le s.1), by
        apply ULift.ext
        change (_ : x.obj.unop ⟶ U i) = _
        exact Subsingleton.elim _ _⟩
  naturality {x y} k := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change ((d.localAction i).supportedSectionEquiv y.obj.unop y.val.down.le).symm
      ((d.toNative.toAmbient.projection i).app y.obj.unop y.val.down.le
        (d.action.restrict k.hom.unop.le s.1)) =
      (d.localAction i).display.left.obj.map k.hom
        (((d.localAction i).supportedSectionEquiv x.obj.unop x.val.down.le).symm
          ((d.toNative.toAmbient.projection i).app x.obj.unop x.val.down.le s.1))
    apply ((d.localAction i).supportedSectionEquiv y.obj.unop y.val.down.le).injective
    rw [Equiv.apply_symm_apply]
    have he := (d.localAction i).supportedSectionEquiv_restrict k.hom.unop.le x.val.down.le
      (((d.localAction i).supportedSectionEquiv x.obj.unop x.val.down.le).symm
        ((d.toNative.toAmbient.projection i).app x.obj.unop x.val.down.le s.1))
    rw [Equiv.apply_symm_apply] at he
    exact ((d.toNative.toAmbient.projection i).naturality k.hom.unop.le x.val.down.le s.1).trans he.symm

end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable (d : DisplayOpenActionData O U)
theorem splitGlobalLocalHom_bijective (i : ι) (x : (openSheaf (U i)).obj.Elements) :
    Function.Bijective ((d.splitGlobalLocalHom i).app x) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply (d.toNative.toAmbient.projection_bijective i x.obj.unop x.val.down.le).injective
    exact ((d.localAction i).supportedSectionEquiv x.obj.unop x.val.down.le).symm.injective
      (congrArg Subtype.val h)
  · intro b
    obtain ⟨a, ha⟩ := (d.toNative.toAmbient.projection_bijective i x.obj.unop x.val.down.le).surjective
      ((d.localAction i).supportedSectionEquiv x.obj.unop x.val.down.le b.1)
    refine ⟨⟨a, ?_⟩, ?_⟩
    · apply ULift.ext
      change (_ : x.obj.unop ⟶ ⊤) = _
      exact Subsingleton.elim _ _
    · apply Subtype.ext
      change ((d.localAction i).supportedSectionEquiv x.obj.unop x.val.down.le).symm
        ((d.toNative.toAmbient.projection i).app x.obj.unop x.val.down.le a) = b.1
      rw [ha, Equiv.symm_apply_apply]

def splitGlobalLocalIso (i : ι) :
    (SquareKit.SplitSheaf.restriction (inclusion (show U i ≤ ⊤ from le_top))).obj d.splitGlobal ≅
      d.splitLocal i := by
  letI : ∀ x, IsIso ((d.splitGlobalLocalHom i).app x) :=
    fun x => (isIso_iff_bijective _).mpr (d.splitGlobalLocalHom_bijective i x)
  haveI := NatIso.isIso_of_isIso_app (d.splitGlobalLocalHom i)
  exact SquareKit.SplitSheaf.isoMk (asIso (show
    ((SquareKit.SplitSheaf.restriction (inclusion (show U i ≤ ⊤ from le_top))).obj d.splitGlobal).family ⟶
      (d.splitLocal i).family from d.splitGlobalLocalHom i))
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable (d : DisplayOpenActionData O U)
def splitGlobalRecoveryIso :
    ((SquareKit.SplitSheaf.pseudofunctor (J := J (X := X))).toDescentData
      (fun i => inclusion (show U i ≤ ⊤ from le_top))).obj d.splitGlobal ≅ d.splitData :=
  Pseudofunctor.DescentData.isoMk (fun i => d.splitGlobalLocalIso i) (by
    intro Y q i j f g hf hg
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change (d.transition j i).app x.obj.unop
      (le_inf (g.hom.app x.obj x.val).down.le (f.hom.app x.obj x.val).down.le)
      (((d.localAction i).supportedSectionEquiv x.obj.unop (f.hom.app x.obj x.val).down.le).symm
        ((d.toNative.toAmbient.projection i).app x.obj.unop (f.hom.app x.obj x.val).down.le s.1)) =
      ((d.localAction j).supportedSectionEquiv x.obj.unop (g.hom.app x.obj x.val).down.le).symm
        ((d.toNative.toAmbient.projection j).app x.obj.unop (g.hom.app x.obj x.val).down.le s.1)
    apply ((d.localAction j).supportedSectionEquiv x.obj.unop (g.hom.app x.obj x.val).down.le).injective
    rw [Equiv.apply_symm_apply]
    exact (d.toNative.toAmbient.projection_transition j i x.obj.unop
      (g.hom.app x.obj x.val).down.le (f.hom.app x.obj x.val).down.le s.1).symm)
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
def splitGlobalFunctor : DisplayOpenActionData O U ⥤ SquareKit.SplitSheaf.Ty (openSheaf (⊤ : Opens X)) :=
  descentFunctor ⋙ Action.carrierFunctor O ⋙ globalDisplayFunctor ⋙ SquareKit.SplitSheaf.fromOver

theorem projection_map {d e : DisplayOpenActionData O U} (a : d ⟶ e)
    (i : ι) (W : Opens X) (h : W ≤ U i) (s : d.action.Sections W) :
    (e.toNative.toAmbient.projection i).app W h ((descentFunctor.map a).hom.app (op W) s) =
      (DisplayAction.toNativeMap O (U i) (a.localMap i)).hom.app (op ((Opens.map (U i).inclusion').obj W))
        ((d.toNative.toAmbient.projection i).app W h s) := by
  have ht := OpenActionData.Hom.projection_map d.toNative.toAmbient a.toNative.toAmbient i W h s
  change _ = ((d.toNative.localMapEquiv e.toNative i).symm (a.toNative.localMap i)).app W h _ at ht
  rw [NativeOpenActionData.localMapEquiv_symm] at ht
  exact ht

def splitGlobalRecoveryNatIso :
    splitGlobalFunctor (O := O) (U := U) ⋙
      (SquareKit.SplitSheaf.pseudofunctor (J := J (X := X))).toDescentData
        (fun i => inclusion (show U i ≤ ⊤ from le_top)) ≅ splitFunctor :=
  NatIso.ofComponents (fun d => d.splitGlobalRecoveryIso) (by
    intro d e a
    apply Pseudofunctor.DescentData.Hom.ext
    funext i
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change ((e.localAction i).supportedSectionEquiv x.obj.unop x.val.down.le).symm
      ((e.toNative.toAmbient.projection i).app x.obj.unop x.val.down.le
        ((descentFunctor.map a).hom.app x.obj s.1)) =
      (a.localMap i).map.left.hom.app x.obj
        (((d.localAction i).supportedSectionEquiv x.obj.unop x.val.down.le).symm
          ((d.toNative.toAmbient.projection i).app x.obj.unop x.val.down.le s.1))
    apply ((e.localAction i).supportedSectionEquiv x.obj.unop x.val.down.le).injective
    rw [Equiv.apply_symm_apply, projection_map]
    have hn := DisplayAction.toNativeSection_naturality (a.localMap i) x.obj.unop
      (((d.localAction i).supportedSectionEquiv x.obj.unop x.val.down.le).symm
        ((d.toNative.toAmbient.projection i).app x.obj.unop x.val.down.le s.1))
    change (DisplayAction.toNativeMap O (U i) (a.localMap i)).hom.app _
      ((d.localAction i).supportedSectionEquiv x.obj.unop x.val.down.le
        (((d.localAction i).supportedSectionEquiv x.obj.unop x.val.down.le).symm
          ((d.toNative.toAmbient.projection i).app x.obj.unop x.val.down.le s.1))) = _ at hn
    rw [Equiv.apply_symm_apply] at hn
    exact hn)
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
/-- Fixed-site recovery agrees naturally with the native compatible-section
carrier, through the independently constructed transition comparison. -/
def fixedSiteRecoveryNatIso (cover : ∀ x : X, ∃ i, x ∈ U i) :
    splitFunctor (O := O) (U := U) ⋙
      (openCoverRecovery U ⊤ (fun _ => le_top) (fun x _ => cover x)).inverse ≅
    descentFunctor ⋙ Action.carrierFunctor O ⋙ globalDisplayFunctor :=
  Functor.isoWhiskerRight splitGlobalRecoveryNatIso.symm
      (openCoverRecovery U ⊤ (fun _ => le_top) (fun x _ => cover x)).inverse ≪≫
    Functor.isoWhiskerLeft (descentFunctor ⋙ Action.carrierFunctor O ⋙ globalDisplayFunctor)
      (openCoverRecovery U ⊤ (fun _ => le_top) (fun x _ => cover x)).unitIso.symm
end BandScalarSheaf.DisplayOpenActionData

namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable (cover : ∀ x : X, ∃ i, x ∈ U i) (d : DisplayOpenActionData O U)
def fixedSiteCarrier : TopCat.Sheaf (Type u) X :=
  ((openCoverRecovery U ⊤ (fun _ => le_top) (fun x _ => cover x)).inverse.obj d.splitData).left

def fixedSiteCarrierIso : d.fixedSiteCarrier cover ≅ d.action.sheaf :=
  (Over.forget (openSheaf (⊤ : Opens X))).mapIso ((fixedSiteRecoveryNatIso cover).app d)
/-- Scalar action on the exact carrier selected by fixed-site sheaf descent. -/
def fixedSiteAction : Action.{u,u,u} O := d.action.onCarrier (d.fixedSiteCarrierIso cover)
def fixedSiteActionIso : d.fixedSiteAction cover ≅ d.action :=
  d.action.onCarrierIso (d.fixedSiteCarrierIso cover)
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
open SquareKit.SheafOpenCoverDescent
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable (cover : ∀ x : X, ∃ i, x ∈ U i)
def fixedSiteActionFunctor : DisplayOpenActionData O U ⥤ Action.{u,u,u} O where
  obj d := d.fixedSiteAction cover
  map {d e} a := (d.fixedSiteActionIso cover).hom ≫ descentFunctor.map a ≫ (e.fixedSiteActionIso cover).inv
  map_id d := by
    rw [descentFunctor.map_id]
    change (d.fixedSiteActionIso cover).hom ≫ 𝟙 d.action ≫ (d.fixedSiteActionIso cover).inv = 𝟙 _
    rw [Category.id_comp, Iso.hom_inv_id]
  map_comp {d e z} a b := by
    rw [descentFunctor.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

def fixedSiteActionNatIso : fixedSiteActionFunctor (O := O) cover ≅ descentFunctor :=
  NatIso.ofComponents (fun d => d.fixedSiteActionIso cover) (by
    intro d e a
    change ((d.fixedSiteActionIso cover).hom ≫ descentFunctor.map a ≫ (e.fixedSiteActionIso cover).inv) ≫
      (e.fixedSiteActionIso cover).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

theorem fixedSiteActionFunctor_carrier {d e : DisplayOpenActionData O U} (a : d ⟶ e) :
    (Action.carrierFunctor O).map ((fixedSiteActionFunctor cover).map a) =
      (Over.forget (openSheaf (⊤ : Opens X))).map
        ((openCoverRecovery U ⊤ (fun _ => le_top) (fun x _ => cover x)).inverse.map (splitFunctor.map a)) := by
  have h := (fixedSiteRecoveryNatIso cover).hom.naturality a
  have hh := congrArg (Over.forget (openSheaf (⊤ : Opens X))).map h
  rw [Functor.map_comp, Functor.map_comp] at hh
  have he := congrArg (fun f => f ≫ (e.fixedSiteCarrierIso cover).inv) hh
  change _ ≫ (e.fixedSiteCarrierIso cover).hom ≫ (e.fixedSiteCarrierIso cover).inv = _ at he
  rw [Iso.hom_inv_id, Category.comp_id] at he
  exact he.symm
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable (cover : ∀ x : X, ∃ i, x ∈ U i) (d : DisplayOpenActionData O U)
def fixedSiteLine (h : d.IsLocallyRegular) : Line O where
  action := d.fixedSiteAction cover
  locally_free x := by
    obtain ⟨V, hx, ⟨e⟩⟩ := (d.line cover h).locally_free x
    exact ⟨V, hx, ⟨e.mapIso (d.fixedSiteActionIso cover).symm⟩⟩
def fixedSiteLineIso (h : d.IsLocallyRegular) : d.fixedSiteLine cover h ≅ d.line cover h where
  hom := (d.fixedSiteActionIso cover).hom
  inv := (d.fixedSiteActionIso cover).inv
  hom_inv_id := (d.fixedSiteActionIso cover).hom_inv_id
  inv_hom_id := (d.fixedSiteActionIso cover).inv_hom_id

theorem fixedSiteLine_null_iff (h : d.IsLocallyRegular) {W : Opens X}
    (s : Multiset ((d.fixedSiteLine cover h).Sections W)) :
    (d.fixedSiteLine cover h).Null s ↔ (d.line cover h).Null
      (s.map ((d.fixedSiteLineIso cover h).hom.hom.app (op W))) :=
  Line.null_iff_iso (d.fixedSiteLineIso cover h) s

variable {d}
def fixedSiteLineFunctor : LineData O U ⥤ Line O where
  obj d := d.obj.fixedSiteLine cover d.property
  map a := (fixedSiteActionFunctor cover).map a.hom
  map_id d := (fixedSiteActionFunctor cover).map_id d.obj
  map_comp a b := (fixedSiteActionFunctor cover).map_comp a.hom b.hom

def fixedSiteLineNatIso : fixedSiteLineFunctor (O := O) cover ≅ lineDescentFunctor cover :=
  NatIso.ofComponents (fun d => d.obj.fixedSiteLineIso cover d.property)
    (fun a => (fixedSiteActionNatIso cover).hom.naturality a.hom)

def fixedSiteActionEquivalence : DisplayOpenActionData O U ≌ Action.{u,u,u} O :=
  (descentEquivalence cover).changeFunctor (fixedSiteActionNatIso cover).symm
def fixedSiteLineEquivalence : LineData O U ≌ Line O :=
  (lineDescentEquivalence cover).changeFunctor (fixedSiteLineNatIso cover).symm
end BandScalarSheaf.DisplayOpenActionData

namespace BandScalarSheaf.Frame
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
    {L M : Action.{u,u,u} O} {U : Opens X}
def localMap (e : Frame L U) (d : Frame M U) : LocalHom L M U where
  app V h x := d.equiv V h ((e.equiv V h).symm x)
  naturality h hW x := by rw [e.symm_naturality, d.naturality]
  map_zero V h := by rw [e.symm_zero, d.map_zero]
  map_smul V h a x := by rw [e.symm_smul, d.map_smul]
end BandScalarSheaf.Frame
