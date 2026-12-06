import Applications.Geometry.BandLineTensor
import Applications.Geometry.BandGluing

/-! # Scalar-changing pullback of band lines

The geometric input is a continuous map with a morphism from source scalars
to the direct image of target scalars. Local transition units are mapped to
target scalars and restricted on actual inverse-image opens.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TopologicalSpace Opposite
open Applications.Matroid.Coefficients BandScalarSheaf
universe u v

namespace BandScalarSheaf
variable {X Y : TopCat.{u}}

/-- The scalar part of a geometric map; no inverse-image/target scalar
equality is assumed. -/
structure ScalarMap (O : TopCat.Sheaf BandCat.{u} Y) (R : TopCat.Sheaf BandCat.{u} X) where
  base : X ⟶ Y
  hom : O.1 ⟶ (Opens.map base).op ⋙ R.1

namespace ScalarMap
variable {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    (f : ScalarMap O R)

def pre (U : Opens Y) : Opens X := (Opens.map f.base).obj U

theorem pre_mono {U V : Opens Y} (h : U ≤ V) : f.pre U ≤ f.pre V :=
  (Opens.map f.base).map (homOfLE h) |>.le

/-- Apply the scalar map and then restrict to any target open lying over U. -/
def app {U : Opens Y} {V : Opens X} (h : V ≤ f.pre U) : O.1.obj (op U) ⟶ R.1.obj (op V) :=
  f.hom.app (op U) ≫ R.1.map (homOfLE h).op

theorem app_target {U : Opens Y} {V W : Opens X} (h : V ≤ f.pre U) (k : W ≤ V) :
    f.app h ≫ R.1.map (homOfLE k).op = f.app (k.trans h) := by
  rw [app, Category.assoc, ← R.1.map_comp]
  rfl

theorem app_source {U W : Opens Y} {V : Opens X} (k : U ≤ W) (h : V ≤ f.pre U) :
    O.1.map (homOfLE k).op ≫ f.app h = f.app (h.trans (f.pre_mono k)) := by
  rw [app, ← Category.assoc, f.hom.naturality, Category.assoc]
  change f.hom.app (op W) ≫ R.1.map _ ≫ R.1.map _ = _
  rw [← R.1.map_comp]
  rfl

theorem app_target_apply {U : Opens Y} {V W : Opens X} (h : V ≤ f.pre U) (k : W ≤ V)
    (a : O.1.obj (op U)) :
    R.1.map (homOfLE k).op (f.app h a) = f.app (k.trans h) a :=
  congrArg (fun g : O.1.obj (op U) ⟶ R.1.obj (op W) => g a) (f.app_target h k)

theorem app_source_apply {U W : Opens Y} {V : Opens X} (k : U ≤ W) (h : V ≤ f.pre U)
    (a : O.1.obj (op W)) :
    f.app h (O.1.map (homOfLE k).op a) = f.app (h.trans (f.pre_mono k)) a :=
  congrArg (fun g : O.1.obj (op W) ⟶ R.1.obj (op V) => g a) (f.app_source k h)

theorem app_self (U : Opens Y) : f.app (U := U) le_rfl = f.hom.app (op U) := by
  change f.hom.app (op U) ≫ R.1.map (𝟙 (op (f.pre U))) = _
  exact (congrArg (fun g => f.hom.app (op U) ≫ g) (R.1.map_id (op (f.pre U)))).trans
    (Category.comp_id _)

def id (O : TopCat.Sheaf BandCat.{u} Y) : ScalarMap O O where
  base := 𝟙 Y
  hom := 𝟙 O.1

def comp {Z : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z} (g : ScalarMap R S) : ScalarMap O S where
  base := g.base ≫ f.base
  hom := {
    app U := f.hom.app U ≫ g.hom.app (op (f.pre U.unop))
    naturality U V h := by
      rw [← Category.assoc, f.hom.naturality, Category.assoc]
      change f.hom.app U ≫ R.1.map _ ≫ g.hom.app _ = _
      rw [g.hom.naturality, ← Category.assoc]
      rfl }

theorem id_comp : (ScalarMap.id O).comp f = f := by cases f; rfl

theorem comp_id : f.comp (ScalarMap.id R) = f := by cases f; rfl

theorem comp_assoc {Z T : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z}
    {Q : TopCat.Sheaf BandCat.{u} T} (g : ScalarMap R S) (h : ScalarMap S Q) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

theorem comp_app {Z : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z} (g : ScalarMap R S)
    (U : Opens Y) (a : O.1.obj (op U)) :
    (f.comp g).app le_rfl a = g.app le_rfl (f.app le_rfl a) := by
  rw [(f.comp g).app_self, f.app_self, g.app_self]
  rfl

/-- Restrict scalars after pushing a target action sheaf forward along the
actual continuous map. This retains all target sections on inverse-image opens. -/
def directImage (N : Action.{u,u,u} R) : Action.{u,u,u} O where
  sheaf := (TopCat.Sheaf.pushforward (Type u) f.base).obj N.sheaf
  zero U := N.zero (f.pre U)
  smul U a x := N.smul (f.pre U) (f.app le_rfl a) x
  one_smul U x := by rw [(f.app le_rfl).map_one, N.one_smul]
  mul_smul U a b x := by rw [(f.app le_rfl).map_mul, N.mul_smul]
  zero_smul U x := by rw [(f.app le_rfl).map_zero, N.zero_smul]
  smul_zero U a := N.smul_zero _ _
  restrict_zero h := N.restrict_zero ((Opens.map f.base).map h)
  restrict_smul h a x := by
    have hr := N.restrict_smul ((Opens.map f.base).map h) (f.app le_rfl a) x
    change N.restrict (f.pre_mono h.le) (N.smul _ _ _) = N.smul _ _ _ at hr
    refine hr.trans ?_
    apply congrArg (fun c => N.smul _ c (N.restrict (f.pre_mono h.le) x))
    exact (f.app_target_apply le_rfl (f.pre_mono h.le) a).trans
      (f.app_source_apply h.le le_rfl a).symm

def imageUnit {U : Opens Y} {V : Opens X} (h : V ≤ f.pre U) (a : (O.1.obj (op U))ˣ) :
    (R.1.obj (op V))ˣ := Units.map (f.app h).toMonoidWithZeroHom.toMonoidHom a

theorem imageUnit_target {U : Opens Y} {V W : Opens X} (h : V ≤ f.pre U) (k : W ≤ V)
    (a : (O.1.obj (op U))ˣ) :
    Units.map (R.1.map (homOfLE k).op).toMonoidWithZeroHom.toMonoidHom (f.imageUnit h a) =
      f.imageUnit (k.trans h) a := by
  apply Units.ext
  exact congrArg (fun g : O.1.obj (op U) ⟶ R.1.obj (op W) => g a) (f.app_target h k)

theorem imageUnit_source {U W : Opens Y} {V : Opens X} (k : U ≤ W) (h : V ≤ f.pre U)
    (a : (O.1.obj (op W))ˣ) :
    f.imageUnit h (Units.map (O.1.map (homOfLE k).op).toMonoidWithZeroHom.toMonoidHom a) =
      f.imageUnit (h.trans (f.pre_mono k)) a := by
  apply Units.ext
  exact congrArg (fun g : O.1.obj (op W) ⟶ R.1.obj (op V) => g a) (f.app_source k h)

/-- Intrinsic band-space maps supply exactly this geometric scalar input. -/
def ofSpaceMap {A B : BandSpace.Space.{u}} (g : A ⟶ B) :
    ScalarMap B.enrichment.sheaf A.enrichment.sheaf where
  base := g.hom.hom.base
  hom := g.toMap.toBand.hom.c

end ScalarMap

/-- Semilinear maps cover the given continuous base and use its actual map
of scalars. Their targets may be arbitrary pointed scalar-action sheaves. -/
structure Semilinear {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    (f : ScalarMap O R) (L : Action.{u,u,u} O) (N : Action.{u,u,u} R) where
  app (U : Opens Y) : L.Sections U → N.Sections (f.pre U)
  naturality {U V : Opens Y} (h : U ≤ V) (x) :
    N.restrict (f.pre_mono h) (app V x) = app U (L.restrict h x)
  map_zero U : app U (L.zero U) = N.zero (f.pre U)
  map_smul U a x : app U (L.smul U a x) = N.smul (f.pre U) (f.app le_rfl a) (app U x)

namespace NullCompatible
variable {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {N : Action.{u,u,u} R}

/-- Nullity on the direct image is tested on actual inverse-image opens;
scalar-null compatibility uses null preservation of the geometric scalar map. -/
def directImage (q : NullCompatible N) (f : ScalarMap O R) : NullCompatible (f.directImage N) where
  Null {U} s := q.Null (U := f.pre U) s
  restrict h s hs := q.restrict (f.pre_mono h) s hs
  locality s hs := by
    apply q.locality
    intro x hx
    obtain ⟨V, hV, hxV, hn⟩ := hs (f.base x) hx
    exact ⟨f.pre V, f.pre_mono hV, hxV, hn⟩
  scalar_null U s x hs := by
    have hn := q.scalar_null (f.pre U) (s.map (f.app le_rfl)) x ((f.app le_rfl).map_null hs)
    change q.Null (s.map (fun a => N.smul (f.pre U) (f.app le_rfl a) x))
    simpa only [Multiset.map_map, Function.comp_def] using hn

end NullCompatible

namespace Semilinear
variable {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {f : ScalarMap O R} {L : Action.{u,u,u} O} {N : Action.{u,u,u} R}

@[ext] theorem ext {b c : Semilinear f L N} (h : ∀ U x, b.app U x = c.app U x) : b = c := by
  have hh : b.app = c.app := by funext U x; exact h U x
  cases b
  cases c
  cases hh
  rfl

def postcomp {P : Action.{u,u,u} R} (b : Semilinear f L N) (g : N ⟶ P) : Semilinear f L P where
  app U x := g.hom.app (op (f.pre U)) (b.app U x)
  naturality h x := by rw [← g.naturality, b.naturality h]
  map_zero U := by rw [b.map_zero, g.map_zero]
  map_smul U a x := by rw [b.map_smul, g.map_smul]

def precomp {K : Action.{u,u,u} O} (b : Semilinear f L N) (g : K ⟶ L) : Semilinear f K N where
  app U x := b.app U (g.hom.app (op U) x)
  naturality h x := by rw [b.naturality h, ← g.naturality]
  map_zero U := by rw [g.map_zero, b.map_zero]
  map_smul U a x := by rw [g.map_smul, b.map_smul]

def precompEquiv {K : Action.{u,u,u} O} (e : K ≅ L) :
    Semilinear f L N ≃ Semilinear f K N where
  toFun b := b.precomp e.hom
  invFun b := b.precomp e.inv
  left_inv b := by
    apply ext
    intro U x
    have h := congrArg (fun g : L ⟶ L => g.hom.app (op U) x) e.inv_hom_id
    change e.hom.hom.app (op U) (e.inv.hom.app (op U) x) = x at h
    change b.app U _ = b.app U x
    rw [h]
  right_inv b := by
    apply ext
    intro U x
    have h := congrArg (fun g : K ⟶ K => g.hom.app (op U) x) e.hom_inv_id
    change e.inv.hom.app (op U) (e.hom.hom.app (op U) x) = x at h
    change b.app U _ = b.app U x
    rw [h]

def id (L : Action.{u,u,u} O) : Semilinear (ScalarMap.id O) L L where
  app _ x := x
  naturality _ _ := rfl
  map_zero _ := rfl
  map_smul U a x := by rw [(ScalarMap.id O).app_self]; rfl

def comp {Z : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z} {g : ScalarMap R S}
    {P : Action.{u,u,u} S} (b : Semilinear f L N) (c : Semilinear g N P) :
    Semilinear (f.comp g) L P where
  app U x := c.app (f.pre U) (b.app U x)
  naturality h x := by rw [c.naturality (f.pre_mono h), b.naturality h]
  map_zero U := by rw [b.map_zero, c.map_zero]; rfl
  map_smul U a x := by rw [b.map_smul, c.map_smul, f.comp_app g]; rfl

/-- A composite semilinear map is the same map with the target action pushed
forward and its scalars restricted along the second geometric map. -/
def compositeEquiv {Z : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z} (g : ScalarMap R S)
    (P : Action.{u,u,u} S) :
    Semilinear f L (g.directImage P) ≃ Semilinear (f.comp g) L P where
  toFun b := {
    app := b.app
    naturality h x := b.naturality h x
    map_zero := b.map_zero
    map_smul U a x := by
      rw [f.comp_app g]
      exact b.map_smul U a x }
  invFun b := {
    app := b.app
    naturality h x := b.naturality h x
    map_zero := b.map_zero
    map_smul U a x := by
      have hh := b.map_smul U a x
      rw [f.comp_app g] at hh
      exact hh }
  left_inv b := ext (fun _ _ => rfl)
  right_inv b := ext (fun _ _ => rfl)

def homEquiv : (L ⟶ f.directImage N) ≃ Semilinear f L N where
  toFun g := {
    app U := g.hom.app (op U)
    naturality h x := (g.naturality h x).symm
    map_zero := g.map_zero
    map_smul := g.map_smul }
  invFun b := {
    hom := {
      app U := TypeCat.ofHom (b.app U.unop)
      naturality U V h := by
        apply ConcreteCategory.hom_ext
        intro x
        exact (b.naturality h.unop.le x).symm }
    map_zero := b.map_zero
    map_smul := b.map_smul }
  left_inv g := Action.Hom.ext (fun _ _ => rfl)
  right_inv b := ext (fun _ _ => rfl)

end Semilinear

namespace ScalarMap
variable {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}

/-- The actual map of scalar sheaves is a semilinear map of regular actions. -/
def scalarSemilinear (f : ScalarMap O R) : Semilinear f (regular O) (regular R) where
  app U a := f.app le_rfl a
  naturality h a := by
    exact (f.app_target_apply le_rfl (f.pre_mono h) a).trans
      (f.app_source_apply h le_rfl a).symm
  map_zero _ := (f.app le_rfl).map_zero
  map_smul _ a b := (f.app le_rfl).map_mul a b

end ScalarMap
end BandScalarSheaf

namespace BandLine.Cocycle
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (d : BandLine.Cocycle O U) (f : ScalarMap O R)

def pulledTransition (i j : ι) (V : Opens X) (hi : V ≤ f.pre (U i)) (hj : V ≤ f.pre (U j)) :
    (R.1.obj (op V))ˣ :=
  f.imageUnit (show V ≤ f.pre (U i ⊓ U j) from fun _ hx => ⟨hi hx, hj hx⟩)
    (d.transition i j (U i ⊓ U j) inf_le_left inf_le_right)

/-- Any common source open computes the same pulled transition after scalar
extension and restriction; target opens need not themselves be inverse images. -/
theorem pulledTransition_on {W : Opens Y} {V : Opens X} (i j : ι)
    (hi : W ≤ U i) (hj : W ≤ U j) (h : V ≤ f.pre W) :
    d.pulledTransition f i j V (h.trans (f.pre_mono hi)) (h.trans (f.pre_mono hj)) =
      f.imageUnit h (d.transition i j W hi hj) := by
  have k : W ≤ U i ⊓ U j := le_inf hi hj
  rw [← d.transition_restrict i j k inf_le_left inf_le_right, f.imageUnit_source]
  rfl

def pullback : BandLine.Cocycle R (fun i => f.pre (U i)) where
  transition := d.pulledTransition f
  transition_restrict i j {V W} h hi hj := f.imageUnit_target _ h _
  identity i V hi := by
    dsimp only [pulledTransition]
    rw [d.identity]
    exact map_one _
  cocycle i j k V hi hj hk := by
    let W := (U i ⊓ U j) ⊓ U k
    have hw : V ≤ f.pre W := fun _ hx => ⟨⟨hi hx, hj hx⟩, hk hx⟩
    have wi : W ≤ U i := inf_le_left.trans inf_le_left
    have wj : W ≤ U j := inf_le_left.trans inf_le_right
    have wk : W ≤ U k := inf_le_right
    rw [d.pulledTransition_on f i j wi wj hw, d.pulledTransition_on f j k wj wk hw,
      d.pulledTransition_on f i k wi wk hw]
    change Units.map _ _ * Units.map _ _ = Units.map _ _
    rw [← map_mul, d.cocycle]

/-- Pull a section into target scalars on the actual inverse-image open. -/
def pullSection (W : Opens Y) (s : d.Carrier W) : (d.pullback f).Carrier (f.pre W) :=
  ⟨fun i => f.app (show f.pre W ⊓ f.pre (U i) ≤ f.pre (W ⊓ U i) from le_rfl) (s.val i), by
    intro i j V hW hi hj
    let A := (W ⊓ U i) ⊓ U j
    have hA : V ≤ f.pre A := fun _ hx => ⟨⟨hW hx, hi hx⟩, hj hx⟩
    have aw : A ≤ W := inf_le_left.trans inf_le_left
    have ai : A ≤ U i := inf_le_left.trans inf_le_right
    have aj : A ≤ U j := inf_le_right
    have hh := congrArg (fun a => f.app hA a) (s.property i j A aw ai aj)
    change f.app hA (O.1.map (homOfLE (le_inf aw ai)).op (s.val i)) =
      f.app hA ((d.transition i j A ai aj : O.1.obj (op A)) *
        O.1.map (homOfLE (le_inf aw aj)).op (s.val j)) at hh
    rw [(f.app hA).map_mul, f.app_source_apply, f.app_source_apply] at hh
    change R.1.map (homOfLE (le_inf hW hi)).op (f.app le_rfl (s.val i)) =
      (d.pulledTransition f i j V hi hj : R.1.obj (op V)) *
        R.1.map (homOfLE (le_inf hW hj)).op (f.app le_rfl (s.val j))
    calc
      _ = f.app (show V ≤ f.pre (W ⊓ U i) from le_inf hW hi) (s.val i) :=
        f.app_target_apply (V := f.pre W ⊓ f.pre (U i)) le_rfl (le_inf hW hi) (s.val i)
      _ = f.app hA (d.transition i j A ai aj) *
          f.app (show V ≤ f.pre (W ⊓ U j) from le_inf hW hj) (s.val j) := hh
      _ = _ := congrArg₂ (fun x y : R.1.obj (op V) => x * y)
        (congrArg Units.val (d.pulledTransition_on f i j ai aj hA).symm)
        (f.app_target_apply (V := f.pre W ⊓ f.pre (U j)) le_rfl (le_inf hW hj) (s.val j)).symm⟩

theorem pullSection_restrict {V W : Opens Y} (h : V ≤ W) (s : d.Carrier W) :
    (d.pullback f).restrict (f.pre_mono h) (d.pullSection f W s) =
      d.pullSection f V (d.restrict h s) := by
  apply carrier_ext
  intro i
  change R.1.map (homOfLE (show f.pre V ⊓ f.pre (U i) ≤ f.pre W ⊓ f.pre (U i) from
      inf_le_inf (f.pre_mono h) le_rfl)).op (f.app le_rfl (s.val i)) =
    f.app le_rfl (O.1.map (homOfLE (inf_le_inf h le_rfl)).op (s.val i))
  exact (f.app_target_apply (V := f.pre W ⊓ f.pre (U i)) le_rfl
    (inf_le_inf (f.pre_mono h) le_rfl) (s.val i)).trans
      (f.app_source_apply (V := f.pre V ⊓ f.pre (U i))
        (inf_le_inf h le_rfl) le_rfl (s.val i)).symm

def pullSemilinear : Semilinear f d.action (d.pullback f).action where
  app := d.pullSection f
  naturality h s := d.pullSection_restrict f h s
  map_zero W := by
    apply carrier_ext
    intro i
    exact (f.app (U := W ⊓ U i) le_rfl).map_zero
  map_smul W a s := by
    apply carrier_ext
    intro i
    change f.app (U := W ⊓ U i) (V := f.pre W ⊓ f.pre (U i)) le_rfl
      (O.1.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op a * s.val i) =
      R.1.map (homOfLE (inf_le_left : f.pre W ⊓ f.pre (U i) ≤ f.pre W)).op
        (f.app le_rfl a) * f.app (V := f.pre W ⊓ f.pre (U i)) le_rfl (s.val i)
    refine ((f.app (U := W ⊓ U i) (V := f.pre W ⊓ f.pre (U i)) le_rfl).map_mul _ _).trans ?_
    exact congrArg₂ (fun x y : R.1.obj (op (f.pre W ⊓ f.pre (U i))) => x * y)
      ((f.app_source_apply (V := f.pre W ⊓ f.pre (U i)) inf_le_left le_rfl a).trans
        (f.app_target_apply (U := W) le_rfl inf_le_left a).symm) rfl

theorem coordinate_pullSection (i : ι) (W : Opens Y) (hi : W ≤ U i) (s : d.Carrier W) :
    (d.pullback f).coordinate i (f.pre W) (f.pre_mono hi) (d.pullSection f W s) =
      f.app le_rfl (d.coordinate i W hi s) := by
  change R.1.map (homOfLE (le_inf le_rfl (f.pre_mono hi))).op
    (f.app (V := f.pre W ⊓ f.pre (U i)) le_rfl (s.val i)) =
    f.app le_rfl (O.1.map (homOfLE (le_inf le_rfl hi)).op (s.val i))
  exact (f.app_target_apply (V := f.pre W ⊓ f.pre (U i)) le_rfl
    (le_inf le_rfl (f.pre_mono hi)) (s.val i)).trans
      (f.app_source_apply (V := f.pre W) (le_inf le_rfl hi) le_rfl (s.val i)).symm

theorem pullSection_inFrame (i : ι) (W : Opens Y) (hi : W ≤ U i) (a : O.1.obj (op W)) :
    d.pullSection f W (d.inFrame i W hi a) =
      (d.pullback f).inFrame i (f.pre W) (f.pre_mono hi) (f.app le_rfl a) := by
  apply ((d.pullback f).frame i).equiv (f.pre W) (f.pre_mono hi) |>.symm.injective
  change (d.pullback f).coordinate i (f.pre W) (f.pre_mono hi) _ =
    (d.pullback f).coordinate i (f.pre W) (f.pre_mono hi) _
  rw [coordinate_pullSection d f i W hi, d.coordinate_inFrame, (d.pullback f).coordinate_inFrame]

section Extension
variable {N : Action.{u,u,u} R} (b : Semilinear f d.action N)

private def sourceValue (i : ι) (W : Opens Y) (hi : W ≤ U i) : N.Sections (f.pre W) :=
  b.app W (d.inFrame i W hi 1)

private theorem sourceValue_restrict (i : ι) {V W : Opens Y} (h : V ≤ W) (hi : W ≤ U i) :
    N.restrict (f.pre_mono h) (d.sourceValue f b i W hi) =
      d.sourceValue f b i V (h.trans hi) := by
  rw [sourceValue, b.naturality h]
  change b.app V (d.restrict h _) = _
  rw [d.inFrame_restrict, map_one]
  rfl

private theorem sourceValue_change (i j : ι) (W : Opens Y) (hi : W ≤ U i) (hj : W ≤ U j) :
    d.sourceValue f b j W hj =
      N.smul (f.pre W) (f.app le_rfl (d.transition i j W hi hj)) (d.sourceValue f b i W hi) := by
  rw [sourceValue, d.inFrame_change i j W hi hj, d.inFrame_smul, b.map_smul]
  rfl

private def localValue (i : ι) (V : Opens X) (hi : V ≤ f.pre (U i)) : N.Sections V :=
  N.restrict hi (d.sourceValue f b i (U i) le_rfl)

private theorem localValue_restrict (i : ι) {V W : Opens X} (h : V ≤ W) (hi : W ≤ f.pre (U i)) :
    N.restrict h (d.localValue f b i W hi) = d.localValue f b i V (h.trans hi) :=
  Action.restrict_restrict _ _ _ _

private theorem localValue_via (i : ι) (W : Opens Y) (hi : W ≤ U i)
    (V : Opens X) (h : V ≤ f.pre W) :
    d.localValue f b i V (h.trans (f.pre_mono hi)) = N.restrict h (d.sourceValue f b i W hi) := by
  rw [← d.sourceValue_restrict f b i hi le_rfl, Action.restrict_restrict]
  rfl

private theorem localValue_change (i j : ι) (V : Opens X)
    (hi : V ≤ f.pre (U i)) (hj : V ≤ f.pre (U j)) :
    d.localValue f b j V hj = N.smul V (d.pulledTransition f i j V hi hj)
      (d.localValue f b i V hi) := by
  let W := U i ⊓ U j
  have h : V ≤ f.pre W := le_inf hi hj
  rw [d.localValue_via f b j W inf_le_right V h, d.sourceValue_change f b i j W inf_le_left inf_le_right]
  have hr := N.restrict_smul (homOfLE h) (f.app le_rfl (d.transition i j W inf_le_left inf_le_right))
    (d.sourceValue f b i W inf_le_left)
  change N.restrict h (N.smul _ _ _) = N.smul V _ _ at hr
  rw [hr]
  exact congrArg₂ (N.smul V)
    (f.app_target_apply le_rfl h (d.transition i j W inf_le_left inf_le_right))
    (d.localValue_via f b i W inf_le_left V h).symm

/-- Local scalar-linear extension of a semilinear map after changing scalars. -/
def extensionLocal (i : ι) : LocalHom (d.pullback f).action N (f.pre (U i)) where
  app V hi s := N.smul V ((d.pullback f).coordinate i V hi s) (d.localValue f b i V hi)
  naturality h hi s := by
    change N.smul _ ((d.pullback f).coordinate _ _ _ ((d.pullback f).restrict h s)) _ =
      N.sheaf.1.map _ (N.smul _ _ _)
    rw [(d.pullback f).coordinate_restrict i h hi, N.restrict_smul]
    congr 1
    exact (d.localValue_restrict f b i h hi).symm
  map_zero V hi := by
    have hz := ((d.pullback f).frame i).symm_zero V hi
    change (d.pullback f).coordinate i V hi ((d.pullback f).zero V) = 0 at hz
    change N.smul V ((d.pullback f).coordinate i V hi ((d.pullback f).zero V)) _ = _
    rw [hz, N.zero_smul]
  map_smul V hi a s := by
    have hh := ((d.pullback f).frame i).symm_smul V hi a s
    change (d.pullback f).coordinate i V hi ((d.pullback f).smul V a s) =
      a * (d.pullback f).coordinate i V hi s at hh
    change N.smul V ((d.pullback f).coordinate i V hi ((d.pullback f).smul V a s)) _ = _
    rw [hh, N.mul_smul]

theorem extensionLocal_compatible : LocalHom.Compatible (d.extensionLocal f b) := by
  intro i j V hi hj s
  change N.smul V ((d.pullback f).coordinate i V hi s) (d.localValue f b i V hi) =
    N.smul V ((d.pullback f).coordinate j V hj s) (d.localValue f b j V hj)
  rw [(d.pullback f).coordinate_change i j V hi hj, d.localValue_change f b i j V hi hj,
    ← N.mul_smul, mul_comm]
  rfl

def extend (cover : ∀ y : Y, ∃ i, y ∈ U i) : (d.pullback f).action ⟶ N :=
  LocalHom.glue (d.extensionLocal f b) (d.extensionLocal_compatible f b)
    (fun x => cover (f.base x))

theorem extend_local (cover : ∀ y : Y, ∃ i, y ∈ U i) (i : ι) (V : Opens X)
    (hi : V ≤ f.pre (U i)) (s : (d.pullback f).Carrier V) :
    (d.extend f b cover).hom.app (op V) s =
      N.smul V ((d.pullback f).coordinate i V hi s) (d.localValue f b i V hi) :=
  LocalHom.glue_local (d.extensionLocal f b) (d.extensionLocal_compatible f b)
    (fun x => cover (f.base x)) i V hi s

private theorem sourceValue_formula (i : ι) (W : Opens Y) (hi : W ≤ U i) (s : d.Carrier W) :
    b.app W s = N.smul (f.pre W) (f.app le_rfl (d.coordinate i W hi s))
      (d.sourceValue f b i W hi) := by
  calc
    _ = b.app W (d.inFrame i W hi (d.coordinate i W hi s)) := by rw [d.inFrame_coordinate]
    _ = _ := by rw [d.inFrame_eq_smul, b.map_smul]; rfl

theorem extend_pullSection (cover : ∀ y : Y, ∃ i, y ∈ U i) (W : Opens Y) (s : d.Carrier W) :
    (d.extend f b cover).hom.app (op (f.pre W)) (d.pullSection f W s) = b.app W s := by
  apply N.sheaf.eq_of_locally_eq' (fun i => f.pre (W ⊓ U i)) (f.pre W)
    (fun _ => homOfLE (f.pre_mono inf_le_left)) (by
      intro x hx
      obtain ⟨i, hi⟩ := cover (f.base x)
      exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩)
  intro i
  change N.restrict (f.pre_mono (inf_le_left : W ⊓ U i ≤ W))
    ((d.extend f b cover).hom.app (op (f.pre W)) (d.pullSection f W s)) =
    N.restrict (f.pre_mono inf_le_left) (b.app W s)
  rw [← (d.extend f b cover).naturality, b.naturality (inf_le_left : W ⊓ U i ≤ W)]
  change (d.extend f b cover).hom.app (op (f.pre (W ⊓ U i)))
    ((d.pullback f).restrict (f.pre_mono inf_le_left) (d.pullSection f W s)) = _
  rw [d.pullSection_restrict f inf_le_left s,
    d.extend_local f b cover i _ (f.pre_mono inf_le_right),
    d.coordinate_pullSection f i (W ⊓ U i) inf_le_right,
    d.localValue_via f b i (W ⊓ U i) inf_le_right (f.pre (W ⊓ U i)) le_rfl,
    Action.restrict_refl]
  exact (d.sourceValue_formula f b i (W ⊓ U i) inf_le_right _).symm

theorem extend_unique (cover : ∀ y : Y, ∃ i, y ∈ U i) (g : (d.pullback f).action ⟶ N)
    (hg : ∀ W s, g.hom.app (op (f.pre W)) (d.pullSection f W s) = b.app W s) :
    g = d.extend f b cover := by
  have hunit (i : ι) : g.hom.app (op (f.pre (U i)))
      ((d.pullback f).inFrame i (f.pre (U i)) le_rfl 1) =
      d.sourceValue f b i (U i) le_rfl := by
    have hh := hg (U i) (d.inFrame i (U i) le_rfl 1)
    rw [d.pullSection_inFrame f i (U i) le_rfl, (f.app le_rfl).map_one] at hh
    exact hh
  have hlocalunit (i : ι) (V : Opens X) (hi : V ≤ f.pre (U i)) :
      g.hom.app (op V) ((d.pullback f).inFrame i V hi 1) = d.localValue f b i V hi := by
    have hh := congrArg (N.restrict hi) (hunit i)
    rw [← g.naturality] at hh
    change g.hom.app (op V) ((d.pullback f).restrict hi
      ((d.pullback f).inFrame i (f.pre (U i)) le_rfl 1)) = _ at hh
    rw [(d.pullback f).inFrame_restrict, map_one] at hh
    exact hh
  have hlocal (i : ι) (V : Opens X) (hi : V ≤ f.pre (U i)) (s : (d.pullback f).Carrier V) :
      g.hom.app (op V) s = (d.extensionLocal f b i).app V hi s := by
    calc
      _ = g.hom.app (op V) ((d.pullback f).inFrame i V hi ((d.pullback f).coordinate i V hi s)) := by
        rw [(d.pullback f).inFrame_coordinate]
      _ = _ := by
        rw [(d.pullback f).inFrame_eq_smul, g.map_smul, hlocalunit]
        rfl
  apply LocalHom.glue_unique (d.extensionLocal f b) (d.extensionLocal_compatible f b)
    (fun x => cover (f.base x)) g
  intro W s i
  rw [← g.naturality]
  exact hlocal i (W ⊓ f.pre (U i)) inf_le_right _

/-- Scalar-changing geometric extension represents semilinear maps into every
pointed target action sheaf. This is stronger than descent reindexing. -/
def pullbackUniversal (cover : ∀ y : Y, ∃ i, y ∈ U i) :
    ((d.pullback f).action ⟶ N) ≃ Semilinear f d.action N where
  toFun g := (d.pullSemilinear f).postcomp g
  invFun b := d.extend f b cover
  left_inv g := (d.extend_unique f ((d.pullSemilinear f).postcomp g) cover g (fun _ _ => rfl)).symm
  right_inv b := Semilinear.ext (d.extend_pullSection f b cover)

end Extension
end BandLine.Cocycle


namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    (L : Line O) (f : ScalarMap O R)

/-- Pullback changes both the base and scalar action. Local regularity is
proved using the images of the intrinsic line's frame transitions. -/
def pullback : Line R :=
  ((L.frameCocycle L.atlasOpen L.atlasFrame).pullback f).line
    (fun x => L.atlas_cover (f.base x))

def pullUnit : Semilinear f L.action (L.pullback f).action :=
  ((L.frameCocycle L.atlasOpen L.atlasFrame).pullSemilinear f).precomp
    (L.frameCoordinatesHom L.atlasOpen L.atlasFrame)

def pullbackSection (W : Opens Y) (s : L.Sections W) : (L.pullback f).Sections (f.pre W) :=
  (L.pullUnit f).app W s

def pullbackUniversal (N : Action.{u,u,u} R) :
    ((L.pullback f).action ⟶ N) ≃ Semilinear f L.action N :=
  ((L.frameCocycle L.atlasOpen L.atlasFrame).pullbackUniversal f L.atlas_cover).trans
    (Semilinear.precompEquiv (Action.isoOfBijective
      (L.frameCoordinatesHom L.atlasOpen L.atlasFrame)
      (L.frameCoordinates_bijective L.atlasOpen L.atlasFrame L.atlas_cover)))

theorem pullbackUniversal_apply (N : Action.{u,u,u} R) (g : (L.pullback f).action ⟶ N) :
    L.pullbackUniversal f N g = (L.pullUnit f).postcomp g := rfl

def pullbackLift {N : Action.{u,u,u} R} (b : Semilinear f L.action N) : (L.pullback f).action ⟶ N :=
  (L.pullbackUniversal f N).symm b

theorem pullbackLift_section {N : Action.{u,u,u} R} (b : Semilinear f L.action N)
    (W : Opens Y) (s : L.Sections W) :
    (L.pullbackLift f b).hom.app (op (f.pre W)) (L.pullbackSection f W s) = b.app W s :=
  congrArg (fun q : Semilinear f L.action N => q.app W s)
    ((L.pullbackUniversal f N).apply_symm_apply b)

theorem pullback_hom_ext {N : Action.{u,u,u} R} {g h : (L.pullback f).action ⟶ N}
    (he : ∀ W s, g.hom.app (op (f.pre W)) (L.pullbackSection f W s) =
      h.hom.app (op (f.pre W)) (L.pullbackSection f W s)) : g = h :=
  (L.pullbackUniversal f N).injective (Semilinear.ext he)

def pullbackMap {M : Line O} (g : L ⟶ M) : L.pullback f ⟶ M.pullback f :=
  L.pullbackLift f ((M.pullUnit f).precomp g)

theorem pullbackMap_section {M : Line O} (g : L ⟶ M) (W : Opens Y) (s : L.Sections W) :
    (L.pullbackMap f g).hom.app (op (f.pre W)) (L.pullbackSection f W s) =
      M.pullbackSection f W (g.hom.app (op W) s) :=
  L.pullbackLift_section f _ W s

theorem pullbackMap_id : L.pullbackMap f (𝟙 L) = 𝟙 (L.pullback f) := by
  apply L.pullback_hom_ext f
  intro W s
  exact L.pullbackMap_section f (𝟙 L) W s

theorem pullbackMap_comp {M N : Line O} (g : L ⟶ M) (h : M ⟶ N) :
    L.pullbackMap f (g ≫ h) = L.pullbackMap f g ≫ M.pullbackMap f h := by
  apply L.pullback_hom_ext f
  intro W s
  change _ = (M.pullbackMap f h).hom.app (op (f.pre W))
    ((L.pullbackMap f g).hom.app (op (f.pre W)) (L.pullbackSection f W s))
  rw [pullbackMap_section, pullbackMap_section, pullbackMap_section]
  rfl

def pullbackIdInv : L ⟶ L.pullback (ScalarMap.id O) where
  hom := {
    app U := TypeCat.ofHom ((L.pullUnit (ScalarMap.id O)).app U.unop)
    naturality U V h := by
      apply ConcreteCategory.hom_ext
      intro x
      exact ((L.pullUnit (ScalarMap.id O)).naturality h.unop.le x).symm }
  map_zero := (L.pullUnit (ScalarMap.id O)).map_zero
  map_smul U a x := by
    have hh := (L.pullUnit (ScalarMap.id O)).map_smul U a x
    rw [(ScalarMap.id O).app_self] at hh
    exact hh

/-- Identity pullback is the original line, by the semilinear universal
property and its section recovery, rather than by identifying chosen atlases. -/
def pullbackId : L.pullback (ScalarMap.id O) ≅ L where
  hom := L.pullbackLift (ScalarMap.id O) (Semilinear.id L.action)
  inv := L.pullbackIdInv
  hom_inv_id := by
    apply L.pullback_hom_ext (ScalarMap.id O)
    intro W s
    change L.pullbackIdInv.hom.app (op W)
      ((L.pullbackLift (ScalarMap.id O) (Semilinear.id L.action)).hom.app (op W)
        (L.pullbackSection (ScalarMap.id O) W s)) = _
    exact congrArg (fun t => L.pullbackIdInv.hom.app (op W) t)
      (L.pullbackLift_section (ScalarMap.id O) (Semilinear.id L.action) W s)
  inv_hom_id := by
    apply Action.Hom.ext
    intro W s
    exact L.pullbackLift_section (ScalarMap.id O) (Semilinear.id L.action) W s

theorem pullbackId_section (W : Opens Y) (s : L.Sections W) :
    L.pullbackId.hom.hom.app (op W) (L.pullbackSection (ScalarMap.id O) W s) = s :=
  L.pullbackLift_section (ScalarMap.id O) (Semilinear.id L.action) W s

def pullbackIso {M : Line O} (e : L ≅ M) : L.pullback f ≅ M.pullback f where
  hom := L.pullbackMap f e.hom
  inv := M.pullbackMap f e.inv
  hom_inv_id := by rw [← pullbackMap_comp, e.hom_inv_id, pullbackMap_id]
  inv_hom_id := by rw [← pullbackMap_comp, e.inv_hom_id, pullbackMap_id]

section Composition
variable {Z : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z} (g : ScalarMap R S)

def pullbackCompMap : (L.pullback f).pullback g ⟶ L.pullback (f.comp g) :=
  (L.pullback f).pullbackLift g (Semilinear.homEquiv (f := g)
    (L.pullbackLift f ((Semilinear.compositeEquiv g (L.pullback (f.comp g)).action).symm
      (L.pullUnit (f.comp g)))))

def pullbackCompInv : L.pullback (f.comp g) ⟶ (L.pullback f).pullback g :=
  L.pullbackLift (f.comp g) ((L.pullUnit f).comp ((L.pullback f).pullUnit g))

theorem pullbackCompMap_section (W : Opens Y) (s : L.Sections W) :
    (L.pullbackCompMap f g).hom.app (op ((f.comp g).pre W))
      ((L.pullback f).pullbackSection g (f.pre W) (L.pullbackSection f W s)) =
        L.pullbackSection (f.comp g) W s := by
  change ((L.pullback f).pullbackLift g _).hom.app (op (g.pre (f.pre W))) _ = _
  rw [pullbackLift_section]
  change (L.pullbackLift f _).hom.app (op (f.pre W)) (L.pullbackSection f W s) = _
  rw [pullbackLift_section]
  rfl

theorem pullbackCompInv_section (W : Opens Y) (s : L.Sections W) :
    (L.pullbackCompInv f g).hom.app (op ((f.comp g).pre W)) (L.pullbackSection (f.comp g) W s) =
      (L.pullback f).pullbackSection g (f.pre W) (L.pullbackSection f W s) :=
  L.pullbackLift_section (f.comp g) _ W s

theorem pullback_twice_hom_ext {P : Action.{u,u,u} S}
    {a b : ((L.pullback f).pullback g).action ⟶ P}
    (h : ∀ W s, a.hom.app (op ((f.comp g).pre W))
      ((L.pullback f).pullbackSection g (f.pre W) (L.pullbackSection f W s)) =
      b.hom.app (op ((f.comp g).pre W))
      ((L.pullback f).pullbackSection g (f.pre W) (L.pullbackSection f W s))) : a = b := by
  have hh : (Semilinear.homEquiv (f := g)).symm (((L.pullback f).pullUnit g).postcomp a) =
      (Semilinear.homEquiv (f := g)).symm (((L.pullback f).pullUnit g).postcomp b) :=
    L.pullback_hom_ext f h
  apply (L.pullback f).pullback_hom_ext g
  intro W t
  exact congrArg (fun k => k.hom.app (op W) t) hh

/-- Composition of geometric pullbacks, including the intermediate scalar
extension. Both inverse laws follow from section-level universal properties. -/
def pullbackComp : (L.pullback f).pullback g ≅ L.pullback (f.comp g) where
  hom := L.pullbackCompMap f g
  inv := L.pullbackCompInv f g
  hom_inv_id := by
    apply L.pullback_twice_hom_ext f g
    intro W s
    change (L.pullbackCompInv f g).hom.app (op ((f.comp g).pre W))
      ((L.pullbackCompMap f g).hom.app (op ((f.comp g).pre W)) _) = _
    rw [pullbackCompMap_section, pullbackCompInv_section]
    rfl
  inv_hom_id := by
    apply L.pullback_hom_ext (f.comp g)
    intro W s
    change (L.pullbackCompMap f g).hom.app (op ((f.comp g).pre W))
      ((L.pullbackCompInv f g).hom.app (op ((f.comp g).pre W)) _) = _
    rw [pullbackCompInv_section, pullbackCompMap_section]
    rfl

theorem pullbackComp_naturality {M : Line O} (a : L ⟶ M) :
    (L.pullback f).pullbackMap g (L.pullbackMap f a) ≫ (M.pullbackComp f g).hom =
      (L.pullbackComp f g).hom ≫ L.pullbackMap (f.comp g) a := by
  apply L.pullback_twice_hom_ext f g
  intro W s
  change (M.pullbackCompMap f g).hom.app (op ((f.comp g).pre W))
    (((L.pullback f).pullbackMap g (L.pullbackMap f a)).hom.app (op ((f.comp g).pre W)) _) =
      (L.pullbackMap (f.comp g) a).hom.app (op ((f.comp g).pre W))
        ((L.pullbackCompMap f g).hom.app (op ((f.comp g).pre W)) _)
  have h1 := (L.pullback f).pullbackMap_section g (L.pullbackMap f a) (f.pre W) (L.pullbackSection f W s)
  have h2 := congrArg (fun t => (M.pullback f).pullbackSection g (f.pre W) t)
    (L.pullbackMap_section f a W s)
  have hl := (congrArg (fun t => (M.pullbackCompMap f g).hom.app (op ((f.comp g).pre W)) t)
    (h1.trans h2)).trans (M.pullbackCompMap_section f g W (a.hom.app (op W) s))
  have hr := (congrArg (fun t => (L.pullbackMap (f.comp g) a).hom.app (op ((f.comp g).pre W)) t)
    (L.pullbackCompMap_section f g W s)).trans (L.pullbackMap_section (f.comp g) a W s)
  exact hl.trans hr.symm

end Composition

theorem pullback_left_identity :
    (L.pullback (ScalarMap.id O)).pullbackMap f L.pullbackId.hom =
      (L.pullbackComp (ScalarMap.id O) f).hom := by
  apply L.pullback_twice_hom_ext (ScalarMap.id O) f
  intro W s
  exact ((L.pullback (ScalarMap.id O)).pullbackMap_section f L.pullbackId.hom W
    (L.pullbackSection (ScalarMap.id O) W s)).trans
      ((congrArg (L.pullbackSection f W) (L.pullbackId_section W s)).trans
        (L.pullbackCompMap_section (ScalarMap.id O) f W s).symm)

theorem pullback_right_identity :
    (L.pullback f).pullbackId.hom = (L.pullbackComp f (ScalarMap.id R)).hom := by
  apply L.pullback_twice_hom_ext f (ScalarMap.id R)
  intro W s
  exact ((L.pullback f).pullbackId_section (f.pre W) (L.pullbackSection f W s)).trans
    (L.pullbackCompMap_section f (ScalarMap.id R) W s).symm

section TripleComposition
variable {Z T : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z}
    {Q : TopCat.Sheaf BandCat.{u} T} (g : ScalarMap R S) (h : ScalarMap S Q)

theorem pullback_three_hom_ext {P : Action.{u,u,u} Q}
    {a b : (((L.pullback f).pullback g).pullback h).action ⟶ P}
    (he : ∀ W s, a.hom.app (op (((f.comp g).comp h).pre W))
      (((L.pullback f).pullback g).pullbackSection h (g.pre (f.pre W))
        ((L.pullback f).pullbackSection g (f.pre W) (L.pullbackSection f W s))) =
      b.hom.app (op (((f.comp g).comp h).pre W))
      (((L.pullback f).pullback g).pullbackSection h (g.pre (f.pre W))
        ((L.pullback f).pullbackSection g (f.pre W) (L.pullbackSection f W s)))) : a = b := by
  let u := ((L.pullback f).pullUnit g).comp (((L.pullback f).pullback g).pullUnit h)
  have hh : (Semilinear.homEquiv (f := g.comp h)).symm (u.postcomp a) =
      (Semilinear.homEquiv (f := g.comp h)).symm (u.postcomp b) := L.pullback_hom_ext f he
  apply (L.pullback f).pullback_twice_hom_ext g h
  intro W s
  exact congrArg (fun k => k.hom.app (op W) s) hh

/-- The two comparisons from a threefold pullback to the composite-base
pullback agree. This is coherence of scalar extension, not just of base maps. -/
theorem pullback_composition_coherence :
    ((L.pullback f).pullback g).pullbackMap h (L.pullbackComp f g).hom ≫
      (L.pullbackComp (f.comp g) h).hom =
    ((L.pullback f).pullbackComp g h).hom ≫ (L.pullbackComp f (g.comp h)).hom := by
  apply L.pullback_three_hom_ext f g h
  intro W s
  have h1 := ((L.pullback f).pullback g).pullbackMap_section h (L.pullbackComp f g).hom
    (g.pre (f.pre W)) ((L.pullback f).pullbackSection g (f.pre W) (L.pullbackSection f W s))
  have h2 := congrArg ((L.pullback (f.comp g)).pullbackSection h ((f.comp g).pre W))
    (L.pullbackCompMap_section f g W s)
  have hl := (congrArg (fun t => (L.pullbackCompMap (f.comp g) h).hom.app
    (op (((f.comp g).comp h).pre W)) t) (h1.trans h2)).trans
      (L.pullbackCompMap_section (f.comp g) h W s)
  have hr := (congrArg (fun t => (L.pullbackCompMap f (g.comp h)).hom.app
    (op ((f.comp (g.comp h)).pre W)) t)
    ((L.pullback f).pullbackCompMap_section g h (f.pre W) (L.pullbackSection f W s))).trans
      (L.pullbackCompMap_section f (g.comp h) W s)
  exact hl.trans hr.symm

end TripleComposition

/-- Every geometric semilinear map preserves exact local nullity when its
target has the stated scalar-null compatibility. -/
theorem semilinear_map_null {N : Action.{u,u,u} R} (q : NullCompatible N)
    (b : Semilinear f L.action N) {W : Opens Y} {s : Multiset (L.Sections W)} (hs : L.Null s) :
    q.Null (s.map (b.app W)) :=
  map_null_action (q.directImage f) (Semilinear.homEquiv.symm b) hs

theorem pullbackSection_null {W : Opens Y} {s : Multiset (L.Sections W)} (hs : L.Null s) :
    (L.pullback f).Null (s.map (L.pullbackSection f W)) :=
  L.semilinear_map_null f (L.pullback f).nullCompatible (L.pullUnit f) hs

theorem pullbackSection_negative {W : Opens Y} (s : L.Sections W) :
    L.pullbackSection f W (L.negative s) = (L.pullback f).negative (L.pullbackSection f W s) := by
  apply (L.pullback f).eq_negative
  simpa only [Multiset.map_cons, Multiset.map_zero] using
    L.pullbackSection_null f (L.null_pair s)

/-- A source frame section remains a frame near every point of its actual
inverse-image open. Its unit coefficient is mapped into target scalars. -/
theorem pullbackSection_frame_local {W : Opens Y} {s : L.Sections W} (hs : L.IsFrameSection s)
    (x : X) (hx : x ∈ f.pre W) :
    ∃ (V : Opens X) (h : V ≤ f.pre W), x ∈ V ∧
      (L.pullback f).IsFrameSection ((L.pullback f).action.restrict h (L.pullbackSection f W s)) := by
  let y := f.base x
  let A := W ⊓ L.atlasOpen y
  have hA : x ∈ f.pre A := ⟨hx, L.mem_atlasOpen y⟩
  refine ⟨f.pre A, f.pre_mono inf_le_left, hA, ?_⟩
  have hsrc := L.isFrameSection_restrict (inf_le_left : A ≤ W) hs
  have hu := (L.isFrameSection_iff_unit ((L.atlasFrame y).restrict (inf_le_right : A ≤ L.atlasOpen y))
    (L.action.restrict inf_le_left s)).mp hsrc
  let d := L.frameCocycle L.atlasOpen L.atlasFrame
  let e := (d.pullback f).frame y |>.restrict (f.pre_mono (inf_le_right : A ≤ L.atlasOpen y))
  apply ((L.pullback f).isFrameSection_iff_unit e _).mpr
  have hn := (L.pullUnit f).naturality (inf_le_left : A ≤ W) s
  change (L.pullback f).action.restrict _ (L.pullbackSection f W s) =
    L.pullbackSection f A (L.action.restrict inf_le_left s) at hn
  rw [hn]
  change IsUnit ((d.pullback f).coordinate y (f.pre A) (f.pre_mono inf_le_right)
    (d.pullSection f A (L.frameCoordinates L.atlasOpen L.atlasFrame A (L.action.restrict inf_le_left s))))
  rw [d.coordinate_pullSection f y A inf_le_right, L.frameCoordinates_coordinate]
  exact hu.map (f.app le_rfl).toMonoidWithZeroHom.toMonoidHom

/-- Generation is preserved by geometric pullback, even when other sections
vanish after the scalar change. -/
theorem pullback_generates {ι : Type v} (s : ι → L.Sections ⊤) (hs : L.Generates s) :
    (L.pullback f).Generates (fun i => L.pullbackSection f ⊤ (s i)) := by
  intro x
  obtain ⟨i, W, hW, hxW, hi⟩ := hs (f.base x)
  obtain ⟨V, hV, hxV, hframe⟩ := L.pullbackSection_frame_local f hi x hxW
  refine ⟨i, V, le_top, hxV, ?_⟩
  have hn := (L.pullUnit f).naturality hW (s i)
  change (L.pullback f).action.restrict (f.pre_mono hW) (L.pullbackSection f ⊤ (s i)) =
    L.pullbackSection f W (L.action.restrict hW (s i)) at hn
  rw [← hn, Action.restrict_restrict] at hframe
  exact hframe

/-- Every intrinsic band-scheme map has the constructed scalar-changing
pullback, with the same universal property inherited from its scalar map. -/
def schemePullback {A B : BandSpace.Scheme.{u}} (g : A ⟶ B)
    (L : Line B.space.enrichment.sheaf) : Line A.space.enrichment.sheaf :=
  L.pullback (ScalarMap.ofSpaceMap g)

end BandLine.Line

namespace BandScalarSheaf.ScalarMap
variable {X Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    (O : TopCat.Sheaf BandCat.{u} X)
/-- The geometric scalar map attached to actual native open restriction. -/
def openEmbedding : ScalarMap O (BandScalarSheaf.onOpen hj O) where
  base := j
  hom := openRestrictionHom hj O
/-- The geometric and native direct images agree on sections and scalar action. -/
def openEmbeddingDirectImageIso (N : Action.{u,u,u} (BandScalarSheaf.onOpen hj O)) :
    (openEmbedding hj O).directImage N ≅ N.openDirectImage hj O where
  hom := {
    hom := 𝟙 _
    map_zero _ := rfl
    map_smul U a x := by
      change N.smul _ ((openEmbedding hj O).app le_rfl a) x =
        N.smul _ ((openRestrictionHom hj O).app (op U) a) x
      rw [app_self]
      rfl }
  inv := {
    hom := 𝟙 _
    map_zero _ := rfl
    map_smul U a x := by
      change N.smul _ ((openRestrictionHom hj O).app (op U) a) x =
        N.smul _ ((openEmbedding hj O).app le_rfl a) x
      rw [app_self]
      rfl }
  hom_inv_id := Action.Hom.ext (fun _ _ => rfl)
  inv_hom_id := Action.Hom.ext (fun _ _ => rfl)
end BandScalarSheaf.ScalarMap

namespace BandScalarSheaf.Semilinear
variable {X Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    {O : TopCat.Sheaf BandCat.{u} X}
    (L : Action.{u,u,u} O) (N : Action.{u,u,u} (BandScalarSheaf.onOpen hj O))
/-- All native linear maps correspond to semilinear maps over the open embedding. -/
def openEmbeddingEquiv :
    (L.onOpen hj ⟶ N) ≃ Semilinear (ScalarMap.openEmbedding hj O) L N :=
  ((openRestrictionAdjunction hj O).homEquiv L N).trans
    ((Iso.homCongr (Iso.refl L) (ScalarMap.openEmbeddingDirectImageIso hj O N).symm).trans
      homEquiv)
end BandScalarSheaf.Semilinear

namespace BandScalarSheaf.Semilinear
variable {X Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    {O : TopCat.Sheaf BandCat.{u} X}
    (L : Action.{u,u,u} O) (N : Action.{u,u,u} (BandScalarSheaf.onOpen hj O))
theorem openEmbeddingEquiv_apply (g : L.onOpen hj ⟶ N) (W : Opens X) (s : L.Sections W) :
    (openEmbeddingEquiv hj L N g).app W s =
      g.hom.app (op ((Opens.map j).obj W))
        (L.restrict (hj.isOpenMap.adjunction.counit.app W).le s) := rfl
theorem openEmbeddingEquiv_symm_apply
    (b : Semilinear (ScalarMap.openEmbedding hj O) L N) (V : Opens Y)
    (s : L.Sections (hj.functor.obj V)) :
    ((openEmbeddingEquiv hj L N).symm b).hom.app (op V) s =
      N.restrict (hj.isOpenMap.adjunction.unit.app V).le
        (b.app (hj.functor.obj V) s) := rfl
theorem openEmbeddingEquiv_postcomp {P : Action.{u,u,u} (BandScalarSheaf.onOpen hj O)}
    (g : L.onOpen hj ⟶ N) (h : N ⟶ P) :
    openEmbeddingEquiv hj L P (g ≫ h) = (openEmbeddingEquiv hj L N g).postcomp h := by
  apply ext
  intro W s
  rfl
end BandScalarSheaf.Semilinear

namespace BandLine.Line
open BandScalarSheaf
variable {X Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    {O : TopCat.Sheaf BandCat.{u} X} (L : Line O)
def pullbackOpenHom : L.pullback (ScalarMap.openEmbedding hj O) ⟶ L.onOpen hj :=
  L.pullbackLift _ (Semilinear.openEmbeddingEquiv hj L.action (L.onOpen hj).action (𝟙 _))
def pullbackOpenInv : L.onOpen hj ⟶ L.pullback (ScalarMap.openEmbedding hj O) :=
  (Semilinear.openEmbeddingEquiv hj L.action _).symm (L.pullUnit _)
theorem pullbackOpenHom_inv : L.pullbackOpenHom hj ≫ L.pullbackOpenInv hj = 𝟙 _ := by
  apply L.pullback_hom_ext (ScalarMap.openEmbedding hj O)
  intro W s
  change (L.pullbackOpenInv hj).hom.app _ ((L.pullbackOpenHom hj).hom.app _ _) = _
  rw [pullbackOpenHom, pullbackLift_section]
  have h := congrArg (fun b : Semilinear (ScalarMap.openEmbedding hj O) L.action
      (L.pullback (ScalarMap.openEmbedding hj O)).action => b.app W s)
    ((Semilinear.openEmbeddingEquiv hj L.action _).apply_symm_apply (L.pullUnit _))
  exact h
theorem pullbackOpenInv_hom : L.pullbackOpenInv hj ≫ L.pullbackOpenHom hj = 𝟙 _ := by
  apply (Semilinear.openEmbeddingEquiv hj L.action _).injective
  refine (Semilinear.openEmbeddingEquiv_postcomp hj L.action _
    (L.pullbackOpenInv hj) (L.pullbackOpenHom hj)).trans ?_
  refine (congrArg (fun b : Semilinear (ScalarMap.openEmbedding hj O) L.action
      (L.pullback (ScalarMap.openEmbedding hj O)).action => b.postcomp (L.pullbackOpenHom hj))
    ((Semilinear.openEmbeddingEquiv hj L.action _).apply_symm_apply (L.pullUnit _))).trans ?_
  exact (L.pullbackUniversal _ _).apply_symm_apply _
/-- Scalar-changing pullback along an open embedding recovers native restriction. -/
def pullbackOpenIso : L.pullback (ScalarMap.openEmbedding hj O) ≅ L.onOpen hj where
  hom := L.pullbackOpenHom hj
  inv := L.pullbackOpenInv hj
  hom_inv_id := L.pullbackOpenHom_inv hj
  inv_hom_id := L.pullbackOpenInv_hom hj
end BandLine.Line


namespace BandLine.Cocycle
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (d : Cocycle O U) (f : ScalarMap O R)
    (cover : ∀ y : Y, ∃ i, y ∈ U i)

/-- The intrinsic pullback agrees with pulling any independently supplied
cocycle presentation. Both inverse maps are derived from scalar-extension
universal properties. -/
def pullbackPresentation : (d.line cover).pullback f ≅
    (d.pullback f).line (fun x => cover (f.base x)) where
  hom := (d.line cover).pullbackLift f (d.pullSemilinear f)
  inv := (d.pullbackUniversal f cover).symm ((d.line cover).pullUnit f)
  hom_inv_id := by
    apply (d.line cover).pullback_hom_ext f
    intro W s
    change ((d.pullbackUniversal f cover).symm ((d.line cover).pullUnit f)).hom.app _
      (((d.line cover).pullbackLift f (d.pullSemilinear f)).hom.app _
        ((d.line cover).pullbackSection f W s)) = _
    rw [Line.pullbackLift_section]
    exact d.extend_pullSection f ((d.line cover).pullUnit f) cover W s
  inv_hom_id := by
    apply (d.pullbackUniversal f (N := (d.pullback f).action) cover).injective
    apply Semilinear.ext
    intro W s
    change ((d.line cover).pullbackLift f (d.pullSemilinear f)).hom.app _
      ((d.extend f ((d.line cover).pullUnit f) cover).hom.app _ (d.pullSection f W s)) = _
    exact (congrArg (((d.line cover).pullbackLift f (d.pullSemilinear f)).hom.app
      (op (f.pre W))) (d.extend_pullSection f ((d.line cover).pullUnit f) cover W s)).trans
      ((d.line cover).pullbackLift_section f (d.pullSemilinear f) W s)

theorem pullbackPresentation_section (W : Opens Y) (s : d.Carrier W) :
    (d.pullbackPresentation f cover).hom.hom.app (op (f.pre W))
      ((d.line cover).pullbackSection f W s) = d.pullSection f W s :=
  (d.line cover).pullbackLift_section f (d.pullSemilinear f) W s

variable (e : Cocycle O U)

/-- Scalar extension maps the product transition function multiplicatively. -/
def pullbackProductMap : ((d.product e).pullback f).action ⟶
    ((d.pullback f).product (e.pullback f)).action where
  hom := {
    app V := TypeCat.ofHom fun s => ⟨s.val, by
      intro i j W hW hi hj
      simpa only [pullback, pulledTransition, product, ScalarMap.imageUnit,
        map_mul, Units.val_mul] using s.property i j W hW hi hj⟩
    naturality V W h := by
      apply ConcreteCategory.hom_ext
      intro s
      apply carrier_ext
      intro i
      rfl }
  map_zero V := by apply carrier_ext; intro i; rfl
  map_smul V a s := by apply carrier_ext; intro i; rfl

def pullbackProductInv : ((d.pullback f).product (e.pullback f)).action ⟶
    ((d.product e).pullback f).action where
  hom := {
    app V := TypeCat.ofHom fun s => ⟨s.val, by
      intro i j W hW hi hj
      simpa only [pullback, pulledTransition, product, ScalarMap.imageUnit,
        map_mul, Units.val_mul] using s.property i j W hW hi hj⟩
    naturality V W h := by
      apply ConcreteCategory.hom_ext
      intro s
      apply carrier_ext
      intro i
      rfl }
  map_zero V := by apply carrier_ext; intro i; rfl
  map_smul V a s := by apply carrier_ext; intro i; rfl

def pullbackProductIso : ((d.product e).pullback f).line (fun x => cover (f.base x)) ≅
    ((d.pullback f).product (e.pullback f)).line (fun x => cover (f.base x)) where
  hom := d.pullbackProductMap f e
  inv := d.pullbackProductInv f e
  hom_inv_id := by apply Action.Hom.ext; intro V s; apply carrier_ext; intro i; rfl
  inv_hom_id := by apply Action.Hom.ext; intro V s; apply carrier_ext; intro i; rfl

theorem pullbackProductMap_pair (W : Opens Y) (s : d.Carrier W) (t : e.Carrier W) :
    (d.pullbackProductMap f e).hom.app (op (f.pre W))
      ((d.product e).pullSection f W (d.pair e W s t)) =
    (d.pullback f).pair (e.pullback f) (f.pre W) (d.pullSection f W s) (e.pullSection f W t) := by
  apply carrier_ext
  intro i
  exact (f.app (U := W ⊓ U i) (V := f.pre W ⊓ f.pre (U i)) le_rfl).map_mul _ _

theorem tensorPresentation_inv_pair {Z : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z}
    {κ : Type u} {V : κ → Opens Z} (a b : Cocycle S V)
    (hc : ∀ z : Z, ∃ k, z ∈ V k) (W : Opens Z) (s : a.Carrier W) (t : b.Carrier W) :
    (a.tensorPresentation b hc).inv.hom.app (op W) (a.pair b W s t) =
      (a.line hc).tensorPair (b.line hc) W s t :=
  a.lift_pair b _ hc W s t

end BandLine.Cocycle

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    (L M : Line O) (f : ScalarMap O R)

/-- Pullback of a chosen frame presentation, derived from intrinsic frame
recovery and the scalar-extension universal property. -/
def pullbackFramePresentation {ι : Type u} (U : ι → Opens Y)
    (frames : ∀ i, Frame L.action (U i)) (cover : ∀ y : Y, ∃ i, y ∈ U i) :
    L.pullback f ≅ ((L.frameCocycle U frames).pullback f).line
      (fun x => cover (f.base x)) :=
  L.pullbackIso f (L.frameRecovery U frames cover) ≪≫
    (L.frameCocycle U frames).pullbackPresentation f cover

theorem pullbackFramePresentation_section {ι : Type u} (U : ι → Opens Y)
    (frames : ∀ i, Frame L.action (U i)) (cover : ∀ y : Y, ∃ i, y ∈ U i)
    (W : Opens Y) (s : L.Sections W) :
    (L.pullbackFramePresentation f U frames cover).hom.hom.app (op (f.pre W))
      (L.pullbackSection f W s) =
    (L.frameCocycle U frames).pullSection f W (L.frameCoordinates U frames W s) := by
  change ((L.frameCocycle U frames).pullbackPresentation f cover).hom.hom.app _
    ((L.pullbackMap f (L.frameRecovery U frames cover).hom).hom.app _
      (L.pullbackSection f W s)) = _
  rw [L.pullbackMap_section]
  exact (L.frameCocycle U frames).pullbackPresentation_section f cover W _

theorem pullbackFramePresentation_inv_section {ι : Type u} (U : ι → Opens Y)
    (frames : ∀ i, Frame L.action (U i)) (cover : ∀ y : Y, ∃ i, y ∈ U i)
    (W : Opens Y) (s : L.Sections W) :
    (L.pullbackFramePresentation f U frames cover).inv.hom.app (op (f.pre W))
      ((L.frameCocycle U frames).pullSection f W (L.frameCoordinates U frames W s)) =
      L.pullbackSection f W s := by
  rw [← L.pullbackFramePresentation_section f U frames cover W s]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Action.Hom.hom
      (L.pullbackFramePresentation f U frames cover).hom_inv_id) (op (f.pre W))) _

/-- Tensor and geometric scalar extension commute. The comparison is built
from product transition functions and the two universal constructions. -/
def pullbackTensor : (L.tensor M).pullback f ≅ (L.pullback f).tensor (M.pullback f) :=
  ((L.tensorLeft M).product (L.tensorRight M)).pullbackPresentation f (L.tensor_cover M) ≪≫
  (L.tensorLeft M).pullbackProductIso f (L.tensor_cover M) (L.tensorRight M) ≪≫
  (((L.tensorLeft M).pullback f).tensorPresentation ((L.tensorRight M).pullback f)
    (fun x => L.tensor_cover M (f.base x))).symm ≪≫
  (Line.tensorIso _ _
    (L.pullbackFramePresentation f (L.tensorOpen M) (L.tensorLeftFrame M) (L.tensor_cover M)).symm
    (M.pullbackFramePresentation f (L.tensorOpen M) (L.tensorRightFrame M) (L.tensor_cover M)).symm)

theorem pullbackTensor_pair (W : Opens Y) (s : L.Sections W) (t : M.Sections W) :
    (L.pullbackTensor M f).hom.hom.app (op (f.pre W))
      ((L.tensor M).pullbackSection f W (L.tensorPair M W s t)) =
    (L.pullback f).tensorPair (M.pullback f) (f.pre W)
      (L.pullbackSection f W s) (M.pullbackSection f W t) := by
  let d := L.tensorLeft M
  let e := L.tensorRight M
  let hc := L.tensor_cover M
  let hp := fun x => hc (f.base x)
  let a := L.pullbackFramePresentation f (L.tensorOpen M) (L.tensorLeftFrame M) hc
  let b := M.pullbackFramePresentation f (L.tensorOpen M) (L.tensorRightFrame M) hc
  change (tensorMap _ _ a.inv b.inv).hom.app _
    (((d.pullback f).tensorPresentation (e.pullback f) hp).inv.hom.app _
      ((d.pullbackProductMap f e).hom.app _
        (((d.product e).pullbackPresentation f hc).hom.hom.app _
          (((d.product e).line hc).pullbackSection f W
            (d.pair e W (L.frameCoordinates _ _ W s) (M.frameCoordinates _ _ W t)))))) = _
  rw [(d.product e).pullbackPresentation_section, d.pullbackProductMap_pair,
    Cocycle.tensorPresentation_inv_pair]
  refine (tensorMap_pair ((d.pullback f).line hp) ((e.pullback f).line hp)
    a.inv b.inv (f.pre W) _ _).trans ?_
  exact congrArg₂ ((L.pullback f).tensorPair (M.pullback f) (f.pre W))
    (L.pullbackFramePresentation_inv_section f _ _ hc W s)
    (M.pullbackFramePresentation_inv_section f _ _ hc W t)

/-- Pure source tensors determine all maps after scalar extension. -/
theorem pullbackTensor_hom_ext {N : Action.{u,u,u} R}
    {a b : ((L.tensor M).pullback f).action ⟶ N}
    (h : ∀ W s t, a.hom.app (op (f.pre W))
      ((L.tensor M).pullbackSection f W (L.tensorPair M W s t)) =
      b.hom.app (op (f.pre W))
        ((L.tensor M).pullbackSection f W (L.tensorPair M W s t))) : a = b := by
  apply ((L.tensor M).pullbackUniversal f N).injective
  apply Semilinear.homEquiv.symm.injective
  apply L.tensor_hom_ext M
  exact h

/-- The tensor comparison is natural for all maps, including zero and
noninvertible scalar maps. -/
theorem pullbackTensor_naturality {L' M' : Line O} (a : L ⟶ L') (b : M ⟶ M') :
    (L.tensor M).pullbackMap f (L.tensorMap M a b) ≫ (L'.pullbackTensor M' f).hom =
      (L.pullbackTensor M f).hom ≫
        (L.pullback f).tensorMap (M.pullback f) (L.pullbackMap f a) (M.pullbackMap f b) := by
  apply L.pullbackTensor_hom_ext M f
  intro W s t
  change (L'.pullbackTensor M' f).hom.hom.app _
    (((L.tensor M).pullbackMap f (L.tensorMap M a b)).hom.app _
      ((L.tensor M).pullbackSection f W (L.tensorPair M W s t))) =
    ((L.pullback f).tensorMap (M.pullback f) (L.pullbackMap f a) (M.pullbackMap f b)).hom.app _
      ((L.pullbackTensor M f).hom.hom.app _
        ((L.tensor M).pullbackSection f W (L.tensorPair M W s t)))
  rw [pullbackMap_section, tensorMap_pair, pullbackTensor_pair, pullbackTensor_pair,
    tensorMap_pair, pullbackMap_section, pullbackMap_section]

theorem pullbackTensor_symmetry :
    (L.tensor M).pullbackMap f (L.tensorSymmetry M).hom ≫ (M.pullbackTensor L f).hom =
      (L.pullbackTensor M f).hom ≫ ((L.pullback f).tensorSymmetry (M.pullback f)).hom := by
  apply L.pullbackTensor_hom_ext M f
  intro W s t
  change (M.pullbackTensor L f).hom.hom.app _
    (((L.tensor M).pullbackMap f (L.tensorSymmetry M).hom).hom.app _
      ((L.tensor M).pullbackSection f W (L.tensorPair M W s t))) =
    ((L.pullback f).tensorSwap (M.pullback f)).hom.app _
      ((L.pullbackTensor M f).hom.hom.app _
        ((L.tensor M).pullbackSection f W (L.tensorPair M W s t)))
  simp only [tensorSymmetry]
  rw [pullbackMap_section, tensorSwap_pair, pullbackTensor_pair,
    pullbackTensor_pair, tensorSwap_pair]

theorem pullbackTensor_identity :
    (L.pullbackTensor M (ScalarMap.id O)).hom ≫
      (L.pullback (ScalarMap.id O)).tensorMap (M.pullback (ScalarMap.id O))
        L.pullbackId.hom M.pullbackId.hom = (L.tensor M).pullbackId.hom := by
  apply L.pullbackTensor_hom_ext M (ScalarMap.id O)
  intro W s t
  change ((L.pullback (ScalarMap.id O)).tensorMap (M.pullback (ScalarMap.id O))
    L.pullbackId.hom M.pullbackId.hom).hom.app _
    ((L.pullbackTensor M (ScalarMap.id O)).hom.hom.app _
      ((L.tensor M).pullbackSection (ScalarMap.id O) W (L.tensorPair M W s t))) = _
  rw [pullbackTensor_pair, tensorMap_pair]
  exact (congrArg₂ (L.tensorPair M W) (L.pullbackId_section W s)
    (M.pullbackId_section W t)).trans ((L.tensor M).pullbackId_section W _).symm

variable {Z : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z} (g : ScalarMap R S)

theorem pullbackTwiceTensor_hom_ext {N : Action.{u,u,u} S}
    {a b : (((L.tensor M).pullback f).pullback g).action ⟶ N}
    (h : ∀ W s t, a.hom.app (op (g.pre (f.pre W)))
      (((L.tensor M).pullback f).pullbackSection g (f.pre W)
        ((L.tensor M).pullbackSection f W (L.tensorPair M W s t))) =
      b.hom.app (op (g.pre (f.pre W)))
        (((L.tensor M).pullback f).pullbackSection g (f.pre W)
          ((L.tensor M).pullbackSection f W (L.tensorPair M W s t)))) : a = b := by
  apply (((L.tensor M).pullback f).pullbackUniversal g N).injective
  apply Semilinear.homEquiv.symm.injective
  apply L.pullbackTensor_hom_ext M f
  exact h

/-- Tensor comparison commutes with composition of geometric scalar maps. -/
theorem pullbackTensor_composition :
    ((L.tensor M).pullback f).pullbackMap g (L.pullbackTensor M f).hom ≫
      ((L.pullback f).pullbackTensor (M.pullback f) g).hom ≫
        ((L.pullback f).pullback g).tensorMap ((M.pullback f).pullback g)
          (L.pullbackComp f g).hom (M.pullbackComp f g).hom =
    ((L.tensor M).pullbackComp f g).hom ≫ (L.pullbackTensor M (f.comp g)).hom := by
  apply L.pullbackTwiceTensor_hom_ext M f g
  intro W s t
  change (((L.pullback f).pullback g).tensorMap ((M.pullback f).pullback g)
      (L.pullbackComp f g).hom (M.pullbackComp f g).hom).hom.app _
    (((L.pullback f).pullbackTensor (M.pullback f) g).hom.hom.app _
      ((((L.tensor M).pullback f).pullbackMap g (L.pullbackTensor M f).hom).hom.app _
        (((L.tensor M).pullback f).pullbackSection g (f.pre W)
          ((L.tensor M).pullbackSection f W (L.tensorPair M W s t))))) =
    (L.pullbackTensor M (f.comp g)).hom.hom.app _
      (((L.tensor M).pullbackCompMap f g).hom.app _
        (((L.tensor M).pullback f).pullbackSection g (f.pre W)
          ((L.tensor M).pullbackSection f W (L.tensorPair M W s t))))
  rw [pullbackMap_section, pullbackTensor_pair, pullbackTensor_pair, tensorMap_pair]
  refine (congrArg₂ ((L.pullback (f.comp g)).tensorPair (M.pullback (f.comp g)) ((f.comp g).pre W))
    (L.pullbackCompMap_section f g W s) (M.pullbackCompMap_section f g W t)).trans ?_
  exact ((congrArg ((L.pullbackTensor M (f.comp g)).hom.hom.app (op ((f.comp g).pre W)))
    ((L.tensor M).pullbackCompMap_section f g W (L.tensorPair M W s t))).trans
      (L.pullbackTensor_pair M (f.comp g) W s t)).symm

end BandLine.Line

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    (f : ScalarMap O R)

def pullbackFreeInv : Line.free R ⟶ (Line.free O).pullback f :=
  ((Line.free O).pullback f).action.fromSection
    ((Line.free O).pullbackSection f ⊤ (1 : O.1.obj (op ⊤)))

theorem pullbackFreeInv_section (W : Opens Y) (a : O.1.obj (op W)) :
    (pullbackFreeInv f).hom.app (op (f.pre W)) (f.app le_rfl a) =
      (Line.free O).pullbackSection f W a := by
  have hn := ((Line.free O).pullUnit f).naturality (show W ≤ ⊤ from le_top)
    (1 : O.1.obj (op ⊤))
  change ((Line.free O).pullback f).action.restrict le_top
      ((Line.free O).pullbackSection f ⊤ (1 : O.1.obj (op ⊤))) =
    (Line.free O).pullbackSection f W (O.1.map (homOfLE (show W ≤ ⊤ from le_top)).op 1) at hn
  rw [(O.1.map (homOfLE (show W ≤ ⊤ from le_top)).op).map_one] at hn
  change ((Line.free O).pullback f).action.smul (f.pre W) (f.app le_rfl a)
    (((Line.free O).pullback f).action.restrict le_top
      ((Line.free O).pullbackSection f ⊤ (1 : O.1.obj (op ⊤)))) = _
  rw [hn]
  have hs := ((Line.free O).pullUnit f).map_smul W a (1 : O.1.obj (op W))
  change (Line.free O).pullbackSection f W (a * 1) = _ at hs
  rw [mul_one] at hs
  exact hs.symm

/-- Scalar extension takes the free line to the target free line. Its inverse
is multiplication by the pulled unit section, not an assumed frame. -/
def pullbackFree : (Line.free O).pullback f ≅ Line.free R where
  hom := (Line.free O).pullbackLift f f.scalarSemilinear
  inv := pullbackFreeInv f
  hom_inv_id := by
    apply (Line.free O).pullback_hom_ext f
    intro W a
    change (pullbackFreeInv f).hom.app _
      (((Line.free O).pullbackLift f f.scalarSemilinear).hom.app _
        ((Line.free O).pullbackSection f W a)) = _
    rw [pullbackLift_section]
    exact pullbackFreeInv_section f W a
  inv_hom_id := by
    apply (regular R).sectionEquiv.injective
    change ((Line.free O).pullbackLift f f.scalarSemilinear).hom.app (op ⊤)
      ((pullbackFreeInv f).hom.app (op ⊤) (1 : R.1.obj (op ⊤))) = (1 : R.1.obj (op ⊤))
    refine (congrArg (((Line.free O).pullbackLift f f.scalarSemilinear).hom.app (op ⊤))
      (((Line.free O).pullback f).action.fromSection_one
        ((Line.free O).pullbackSection f ⊤ (1 : O.1.obj (op ⊤))))).trans ?_
    exact ((Line.free O).pullbackLift_section f f.scalarSemilinear ⊤ (1 : O.1.obj (op ⊤))).trans
      ((f.app (U := ⊤) le_rfl).map_one)

theorem pullbackFree_section (W : Opens Y) (a : O.1.obj (op W)) :
    (pullbackFree f).hom.hom.app (op (f.pre W)) ((Line.free O).pullbackSection f W a) =
      f.app le_rfl a :=
  (Line.free O).pullbackLift_section f f.scalarSemilinear W a

theorem pullbackTensor_leftUnit (L : Line O) :
    ((Line.free O).pullbackTensor L f).hom ≫
      ((Line.free O).pullback f).tensorMap (L.pullback f) (pullbackFree f).hom (𝟙 (L.pullback f)) ≫
        (L.pullback f).tensorLeftUnit.hom =
      ((Line.free O).tensor L).pullbackMap f L.tensorLeftUnit.hom := by
  apply (Line.free O).pullbackTensor_hom_ext L f
  intro W a s
  change (L.pullback f).tensorLeftUnit.hom.hom.app _
    ((((Line.free O).pullback f).tensorMap (L.pullback f) (pullbackFree f).hom (𝟙 _)).hom.app _
      (((Line.free O).pullbackTensor L f).hom.hom.app _
        (((Line.free O).tensor L).pullbackSection f W ((Line.free O).tensorPair L W a s)))) = _
  rw [pullbackTensor_pair, tensorMap_pair, pullbackFree_section, tensorLeftUnit_pair,
    pullbackMap_section, tensorLeftUnit_pair]
  exact ((L.pullUnit f).map_smul W a s).symm

theorem pullbackTensor_rightUnit (L : Line O) :
    (L.pullbackTensor (Line.free O) f).hom ≫
      (L.pullback f).tensorMap ((Line.free O).pullback f) (𝟙 (L.pullback f)) (pullbackFree f).hom ≫
        (L.pullback f).tensorRightUnit.hom =
      (L.tensor (Line.free O)).pullbackMap f L.tensorRightUnit.hom := by
  apply L.pullbackTensor_hom_ext (Line.free O) f
  intro W s a
  change (L.pullback f).tensorRightUnit.hom.hom.app _
    (((L.pullback f).tensorMap ((Line.free O).pullback f) (𝟙 _) (pullbackFree f).hom).hom.app _
      ((L.pullbackTensor (Line.free O) f).hom.hom.app _
        ((L.tensor (Line.free O)).pullbackSection f W (L.tensorPair (Line.free O) W s a)))) = _
  rw [pullbackTensor_pair, tensorMap_pair, pullbackFree_section, tensorRightUnit_pair,
    pullbackMap_section, tensorRightUnit_pair]
  exact ((L.pullUnit f).map_smul W a s).symm

theorem pullbackTensor_associativity (L M N : Line O) :
    ((L.tensor M).tensor N).pullbackMap f (tensorAssociator L M N).hom ≫
      (L.pullbackTensor (M.tensor N) f).hom ≫
        (L.pullback f).tensorMap ((M.tensor N).pullback f) (𝟙 _) (M.pullbackTensor N f).hom =
    ((L.tensor M).pullbackTensor N f).hom ≫
      ((L.tensor M).pullback f).tensorMap (N.pullback f) (L.pullbackTensor M f).hom (𝟙 _) ≫
        (tensorAssociator (L.pullback f) (M.pullback f) (N.pullback f)).hom := by
  apply (((L.tensor M).tensor N).pullbackUniversal f _).injective
  apply Semilinear.homEquiv.symm.injective
  apply tensor_left_hom_ext L M N
  intro W s t r
  change ((L.pullback f).tensorMap ((M.tensor N).pullback f) (𝟙 _) (M.pullbackTensor N f).hom).hom.app _
    ((L.pullbackTensor (M.tensor N) f).hom.hom.app _
      ((((L.tensor M).tensor N).pullbackMap f (tensorAssociator L M N).hom).hom.app _
        (((L.tensor M).tensor N).pullbackSection f W ((L.tensor M).tensorPair N W (L.tensorPair M W s t) r)))) =
    (tensorAssociator (L.pullback f) (M.pullback f) (N.pullback f)).hom.hom.app _
      ((((L.tensor M).pullback f).tensorMap (N.pullback f) (L.pullbackTensor M f).hom (𝟙 _)).hom.app _
        (((L.tensor M).pullbackTensor N f).hom.hom.app _
          (((L.tensor M).tensor N).pullbackSection f W ((L.tensor M).tensorPair N W (L.tensorPair M W s t) r))))
  rw [pullbackMap_section, tensorAssociator_pair, pullbackTensor_pair, tensorMap_pair,
    pullbackTensor_pair, pullbackTensor_pair, tensorMap_pair, pullbackTensor_pair,
    tensorAssociator_pair]
  rfl

theorem pullbackFree_identity : (pullbackFree (ScalarMap.id O)).hom = (Line.free O).pullbackId.hom := by
  apply (Line.free O).pullback_hom_ext (ScalarMap.id O)
  intro W a
  refine (pullbackFree_section (ScalarMap.id O) W a).trans ?_
  refine (show (ScalarMap.id O).app le_rfl a = a from ?_).trans
    ((Line.free O).pullbackId_section W a).symm
  rw [(ScalarMap.id O).app_self]
  rfl

theorem pullbackFree_composition {Z : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z}
    (g : ScalarMap R S) :
    ((Line.free O).pullback f).pullbackMap g (pullbackFree f).hom ≫ (pullbackFree g).hom =
      ((Line.free O).pullbackComp f g).hom ≫ (pullbackFree (f.comp g)).hom := by
  apply (Line.free O).pullback_twice_hom_ext f g
  intro W a
  change (pullbackFree g).hom.hom.app _
    ((((Line.free O).pullback f).pullbackMap g (pullbackFree f).hom).hom.app _
      (((Line.free O).pullback f).pullbackSection g (f.pre W)
        ((Line.free O).pullbackSection f W a))) =
    (pullbackFree (f.comp g)).hom.hom.app _
      (((Line.free O).pullbackCompMap f g).hom.app _
        (((Line.free O).pullback f).pullbackSection g (f.pre W)
          ((Line.free O).pullbackSection f W a)))
  rw [pullbackMap_section, pullbackFree_section, pullbackFree_section]
  exact (f.comp_app g W a).symm.trans
    ((congrArg ((pullbackFree (f.comp g)).hom.hom.app (op ((f.comp g).pre W)))
      ((Line.free O).pullbackCompMap_section f g W a)).trans
        (pullbackFree_section (f.comp g) W a)).symm

end BandLine.Line

namespace BandLine.Line
variable {X Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    {O : TopCat.Sheaf BandCat.{u} X} (L : Line O)
theorem pullbackOpenIso_section (W : Opens X) (s : L.Sections W) :
    (L.pullbackOpenIso hj).hom.hom.app (op ((Opens.map j).obj W))
      (L.pullbackSection (ScalarMap.openEmbedding hj O) W s) =
      L.action.restrict (hj.isOpenMap.adjunction.counit.app W).le s :=
  L.pullbackLift_section _ _ W s
theorem pullbackOpenIso_inv_section (V : Opens Y) (s : L.Sections (hj.functor.obj V)) :
    (L.pullbackOpenIso hj).inv.hom.app (op V) s =
      (L.pullback (ScalarMap.openEmbedding hj O)).action.restrict
        (hj.isOpenMap.adjunction.unit.app V).le
          (L.pullbackSection (ScalarMap.openEmbedding hj O) (hj.functor.obj V) s) := rfl
theorem pullbackOpenIso_naturality {M : Line O} (g : L ⟶ M) :
    L.pullbackMap (ScalarMap.openEmbedding hj O) g ≫ (M.pullbackOpenIso hj).hom =
      (L.pullbackOpenIso hj).hom ≫ g.onOpen hj := by
  apply L.pullback_hom_ext (ScalarMap.openEmbedding hj O)
  intro W s
  change (M.pullbackOpenIso hj).hom.hom.app _ ((L.pullbackMap _ g).hom.app _ _) =
    (g.onOpen hj).hom.app _ ((L.pullbackOpenIso hj).hom.hom.app _ _)
  refine (congrArg ((M.pullbackOpenIso hj).hom.hom.app (op ((Opens.map j).obj W)))
    (L.pullbackMap_section _ g W s)).trans ?_
  refine (M.pullbackOpenIso_section hj W (g.hom.app (op W) s)).trans ?_
  exact (g.naturality (hj.isOpenMap.adjunction.counit.app W).le s).symm.trans
    (congrArg ((g.onOpen hj).hom.app (op ((Opens.map j).obj W)))
      (L.pullbackOpenIso_section hj W s).symm)
end BandLine.Line

namespace BandScalarSheaf.ScalarMap
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R) (U : Opens Y)
/-- The actual continuous map from an inverse-image open to the source open. -/
def onOpenBase : TopCat.of (f.pre U) ⟶ TopCat.of U :=
  TopCat.ofHom ((ConcreteCategory.hom f.base).restrictPreimage U)
theorem onOpen_image_le (V : Opens (TopCat.of U)) :
    (f.pre U).isOpenEmbedding.functor.obj ((Opens.map (f.onOpenBase U)).obj V) ≤
      f.pre (U.isOpenEmbedding.functor.obj V) := by
  rintro x ⟨z, hz, rfl⟩
  exact ⟨⟨f.base z.val, z.property⟩, hz, rfl⟩
/-- Restrict a geometric scalar map on the native source and inverse-image opens. -/
def onOpen :
    ScalarMap (BandScalarSheaf.onOpen U.isOpenEmbedding O)
      (BandScalarSheaf.onOpen (f.pre U).isOpenEmbedding R) where
  base := f.onOpenBase U
  hom := {
    app V := f.app (f.onOpen_image_le U V.unop)
    naturality V W h := by
      change O.1.map (U.isOpenEmbedding.functor.map h.unop).op ≫ f.app _ =
        f.app _ ≫ R.1.map ((f.pre U).isOpenEmbedding.functor.map
          ((Opens.map (f.onOpenBase U)).map h.unop)).op
      exact (f.app_source (U.isOpenEmbedding.functor.map h.unop).le
        (f.onOpen_image_le U W.unop)).trans
        (f.app_target (f.onOpen_image_le U V.unop)
          ((f.pre U).isOpenEmbedding.functor.map
            ((Opens.map (f.onOpenBase U)).map h.unop)).le).symm }
end BandScalarSheaf.ScalarMap

namespace BandScalarSheaf.ScalarMap
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R) (U : Opens Y)
/-- The open restriction square commutes as geometric scalar maps. -/
theorem onOpen_square :
    (ScalarMap.openEmbedding U.isOpenEmbedding O).comp (f.onOpen U) =
      f.comp (ScalarMap.openEmbedding (f.pre U).isOpenEmbedding R) := by
  change ScalarMap.mk ((f.pre U).inclusion' ≫ f.base) _ =
    ScalarMap.mk ((f.pre U).inclusion' ≫ f.base) _
  congr 1
  apply NatTrans.ext
  funext W
  change O.1.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop).op ≫ f.app _ =
    f.hom.app W ≫ R.1.map ((f.pre U).isOpenEmbedding.isOpenMap.adjunction.counit.app (f.pre W.unop)).op
  exact f.app_source _ _
end BandScalarSheaf.ScalarMap

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X}
/-- Scalar-changing line pullback acts on every linear map. -/
def pullbackFunctor (f : ScalarMap O R) : Line O ⥤ Line R where
  obj L := L.pullback f
  map a := pullbackMap _ f a
  map_id L := L.pullbackMap_id f
  map_comp a b := pullbackMap_comp _ f a b
def onOpenFunctor {j : X ⟶ Y} (hj : Topology.IsOpenEmbedding j) :
    Line O ⥤ Line (BandScalarSheaf.onOpen hj O) where
  obj L := L.onOpen hj
  map a := a.onOpen hj
  map_id _L := Action.Hom.ext (fun _ _ => rfl)
  map_comp _a _b := Action.Hom.ext (fun _ _ => rfl)
def pullbackOpenNatIso {j : X ⟶ Y} (hj : Topology.IsOpenEmbedding j) :
    pullbackFunctor (ScalarMap.openEmbedding hj O) ≅ onOpenFunctor hj :=
  NatIso.ofComponents (fun L => L.pullbackOpenIso hj)
    (fun a => pullbackOpenIso_naturality hj _ a)
def pullbackCompNatIso {Z : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z}
    (f : ScalarMap O R) (g : ScalarMap R S) :
    pullbackFunctor f ⋙ pullbackFunctor g ≅ pullbackFunctor (f.comp g) :=
  NatIso.ofComponents (fun L => L.pullbackComp f g)
    (fun a => pullbackComp_naturality _ f g a)
section OpenSquare
variable {Z T : TopCat.{u}} {i : Z ⟶ Y} {j : T ⟶ X}
    (hi : Topology.IsOpenEmbedding i) (hj : Topology.IsOpenEmbedding j)
    (f : ScalarMap O R) (g : ScalarMap (BandScalarSheaf.onOpen hi O) (BandScalarSheaf.onOpen hj R))
    (h : (ScalarMap.openEmbedding hi O).comp g = f.comp (ScalarMap.openEmbedding hj R))
/-- Geometric line base change for a commuting scalar square with open vertical maps. -/
def openSquareBaseChangeNatIso :
    pullbackFunctor f ⋙ onOpenFunctor hj ≅ onOpenFunctor hi ⋙ pullbackFunctor g :=
  Functor.isoWhiskerLeft (pullbackFunctor f) (pullbackOpenNatIso hj).symm ≪≫
    pullbackCompNatIso f (ScalarMap.openEmbedding hj R) ≪≫
    eqToIso (congrArg pullbackFunctor h.symm) ≪≫
    (pullbackCompNatIso (ScalarMap.openEmbedding hi O) g).symm ≪≫
    Functor.isoWhiskerRight (pullbackOpenNatIso hi) (pullbackFunctor g)
def openSquareBaseChange (L : Line O) :
    (L.pullback f).onOpen hj ≅ (L.onOpen hi).pullback g :=
  (openSquareBaseChangeNatIso hi hj f g h).app L
end OpenSquare

/-- The actual open base-change square induces an all-map natural line comparison. -/
def pullbackOpenBaseChangeNatIso (f : ScalarMap O R) (U : Opens Y) :
    pullbackFunctor f ⋙ onOpenFunctor (f.pre U).isOpenEmbedding ≅
      onOpenFunctor U.isOpenEmbedding ⋙ pullbackFunctor (f.onOpen U) :=
  openSquareBaseChangeNatIso U.isOpenEmbedding (f.pre U).isOpenEmbedding f (f.onOpen U)
    (f.onOpen_square U)

def pullbackOpenBaseChange (L : Line O) (f : ScalarMap O R) (U : Opens Y) :
    (L.pullback f).onOpen (f.pre U).isOpenEmbedding ≅
      (L.onOpen U.isOpenEmbedding).pullback (f.onOpen U) :=
  openSquareBaseChange U.isOpenEmbedding (f.pre U).isOpenEmbedding f (f.onOpen U)
    (f.onOpen_square U) L
theorem pullbackOpenBaseChange_naturality (L : Line O) (f : ScalarMap O R) (U : Opens Y)
    {M : Line O} (a : L ⟶ M) :
    (L.pullbackMap f a).onOpen (f.pre U).isOpenEmbedding ≫
        (pullbackOpenBaseChange M f U).hom =
      (pullbackOpenBaseChange L f U).hom ≫
        (L.onOpen U.isOpenEmbedding).pullbackMap (f.onOpen U) (a.onOpen U.isOpenEmbedding) :=
  (pullbackOpenBaseChangeNatIso f U).hom.naturality a
end BandLine.Line

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (L : Line O)
theorem pullback_eqToIso_section {f g : ScalarMap O R} (h : f = g)
    (W : Opens Y) (s : L.Sections W) :
    (eqToIso (congrArg (fun k => L.pullback k) h)).hom.hom.app (op (f.pre W))
      (L.pullbackSection f W s) =
    (L.pullback g).action.restrict (le_of_eq (congrArg (fun k => k.pre W) h))
      (L.pullbackSection g W s) := by
  subst g
  exact ((L.pullback f).action.restrict_refl _ _).symm
end BandLine.Line

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (L : Line O) (f : ScalarMap O R) (U : Opens Y)
theorem pullbackOpenBaseChange_inv_eq :
    (L.pullbackOpenBaseChange f U).inv =
      (L.onOpen U.isOpenEmbedding).pullbackMap (f.onOpen U)
          (L.pullbackOpenIso U.isOpenEmbedding).inv ≫
        (L.pullbackComp (ScalarMap.openEmbedding U.isOpenEmbedding O) (f.onOpen U)).hom ≫
        (eqToIso (congrArg (fun k => L.pullback k) (f.onOpen_square U))).hom ≫
        (L.pullbackComp f (ScalarMap.openEmbedding (f.pre U).isOpenEmbedding R)).inv ≫
        ((L.pullback f).pullbackOpenIso (f.pre U).isOpenEmbedding).hom := by
  simp only [pullbackOpenBaseChange, openSquareBaseChange, Iso.app_inv, openSquareBaseChangeNatIso,
    Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Iso.symm_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.assoc, eqToIso.inv, eqToIso.hom, eqToHom_app]
  dsimp only [pullbackOpenNatIso, pullbackCompNatIso, NatIso.ofComponents_hom_app,
    NatIso.ofComponents_inv_app, pullbackFunctor]
  rfl
end BandLine.Line

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (L : Line O) (f : ScalarMap O R) (U : Opens Y)
/-- Pull a section on the ambient image open, then restrict to the native target image. -/
def pullUnitOnOpen :
    Semilinear (f.onOpen U) (L.onOpen U.isOpenEmbedding).action
      ((L.pullback f).onOpen (f.pre U).isOpenEmbedding).action where
  app V s := (L.pullback f).action.restrict (f.onOpen_image_le U V)
    (L.pullbackSection f (U.isOpenEmbedding.functor.obj V) s)
  naturality {V W} h s := by
    change (L.pullback f).action.restrict
      ((f.pre U).isOpenEmbedding.functor.map ((Opens.map (f.onOpenBase U)).map (homOfLE h))).le
      ((L.pullback f).action.restrict (f.onOpen_image_le U W)
        (L.pullbackSection f (U.isOpenEmbedding.functor.obj W) s)) =
      (L.pullback f).action.restrict (f.onOpen_image_le U V)
        (L.pullbackSection f (U.isOpenEmbedding.functor.obj V)
          (L.action.restrict (U.isOpenEmbedding.functor.map (homOfLE h)).le s))
    have hn := (L.pullUnit f).naturality (U.isOpenEmbedding.functor.map (homOfLE h)).le s
    change (L.pullback f).action.restrict _ (L.pullbackSection f _ s) =
      L.pullbackSection f _ (L.action.restrict _ s) at hn
    rw [← hn, Action.restrict_restrict, Action.restrict_restrict]
  map_zero V := by
    change (L.pullback f).action.restrict _ ((L.pullUnit f).app _ (L.action.zero _)) = _
    rw [(L.pullUnit f).map_zero]
    exact (L.pullback f).action.restrict_zero (homOfLE _)
  map_smul V a s := by
    change (L.pullback f).action.restrict _ ((L.pullUnit f).app _ (L.action.smul _ a s)) = _
    rw [(L.pullUnit f).map_smul]
    refine ((L.pullback f).action.restrict_smul (homOfLE (f.onOpen_image_le U V)) _ _).trans ?_
    apply congrArg (fun c => (L.pullback f).action.smul _ c
      ((L.pullback f).action.restrict (f.onOpen_image_le U V) (L.pullbackSection f _ s)))
    exact (f.app_target_apply le_rfl (f.onOpen_image_le U V) a).trans
      (congrArg (fun k => k a) ((f.onOpen U).app_self V)).symm
end BandLine.Line

namespace BandLine.Line
variable {X Y Z : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (L : Line O) (f : ScalarMap O R)
    {j : Z ⟶ X} (hj : Topology.IsOpenEmbedding j)
def pullbackOpenRecovery
    (q : ScalarMap O (BandScalarSheaf.onOpen hj R))
    (h : q = f.comp (ScalarMap.openEmbedding hj R)) :
    L.pullback q ⟶ (L.pullback f).onOpen hj :=
  (eqToIso (congrArg (fun k => L.pullback k) h)).hom ≫
    (L.pullbackComp f (ScalarMap.openEmbedding hj R)).inv ≫
    ((L.pullback f).pullbackOpenIso hj).hom
theorem pullbackOpen_recovery_section
    (q : ScalarMap O (BandScalarSheaf.onOpen hj R))
    (h : q = f.comp (ScalarMap.openEmbedding hj R)) (W : Opens Y) (s : L.Sections W) :
    (L.pullbackOpenRecovery f hj q h).hom.app (op (q.pre W))
      (L.pullbackSection q W s) =
    (L.pullback f).action.restrict
      (((hj.functor.map (eqToHom (congrArg (fun k => k.pre W) h))).le).trans
        (hj.isOpenMap.adjunction.counit.app (f.pre W)).le)
      (L.pullbackSection f W s) := by
  subst q
  change ((L.pullback f).pullbackOpenIso hj).hom.hom.app _
    ((L.pullbackComp f (ScalarMap.openEmbedding hj R)).inv.hom.app _
      (L.pullbackSection (f.comp (ScalarMap.openEmbedding hj R)) W s)) = _
  exact (congrArg (((L.pullback f).pullbackOpenIso hj).hom.hom.app _)
    (L.pullbackCompInv_section f (ScalarMap.openEmbedding hj R) W s)).trans
      ((L.pullback f).pullbackOpenIso_section hj (f.pre W) (L.pullbackSection f W s))
end BandLine.Line

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (L : Line O) (f : ScalarMap O R) (U : Opens Y)
end BandLine.Line

namespace BandLine.Line
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {i : Z ⟶ Y} {j : T ⟶ X}
    (hi : Topology.IsOpenEmbedding i) (hj : Topology.IsOpenEmbedding j)
    (f : ScalarMap O R) (g : ScalarMap (BandScalarSheaf.onOpen hi O) (BandScalarSheaf.onOpen hj R))
    (h : (ScalarMap.openEmbedding hi O).comp g = f.comp (ScalarMap.openEmbedding hj R))
theorem openSquareBaseChange_inv_eq (L : Line O) :
    (openSquareBaseChange hi hj f g h L).inv =
      (L.onOpen hi).pullbackMap g (L.pullbackOpenIso hi).inv ≫
        (L.pullbackComp (ScalarMap.openEmbedding hi O) g).hom ≫
        L.pullbackOpenRecovery f hj ((ScalarMap.openEmbedding hi O).comp g) h := by
  simp only [openSquareBaseChange, Iso.app_inv, openSquareBaseChangeNatIso,
    Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Iso.symm_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.assoc, eqToIso.inv, eqToHom_app]
  dsimp only [pullbackOpenNatIso, pullbackCompNatIso, NatIso.ofComponents_hom_app,
    NatIso.ofComponents_inv_app, pullbackFunctor]
  rfl
theorem pullbackComp_openEmbedding_section (L : Line O) (V : Opens Z)
    (s : L.Sections (hi.functor.obj V)) :
    (L.pullbackComp (ScalarMap.openEmbedding hi O) g).hom.hom.app (op (g.pre V))
      ((L.pullback (ScalarMap.openEmbedding hi O)).pullbackSection g V
        ((L.pullbackOpenIso hi).inv.hom.app (op V) s)) =
    (L.pullback ((ScalarMap.openEmbedding hi O).comp g)).action.restrict
      (g.pre_mono (hi.isOpenMap.adjunction.unit.app V).le)
      (L.pullbackSection ((ScalarMap.openEmbedding hi O).comp g) (hi.functor.obj V) s) := by
  let a := ScalarMap.openEmbedding hi O
  let k := (hi.isOpenMap.adjunction.unit.app V).le
  let W := hi.functor.obj V
  have hn := ((L.pullback a).pullUnit g).naturality k (L.pullbackSection a W s)
  have hc := (L.pullbackComp a g).hom.naturality (g.pre_mono k)
    ((L.pullback a).pullbackSection g (a.pre W) (L.pullbackSection a W s))
  refine (congrArg ((L.pullbackComp a g).hom.hom.app (op (g.pre V))) hn.symm).trans ?_
  refine hc.trans ?_
  exact congrArg ((L.pullback (a.comp g)).action.restrict (g.pre_mono k))
    (L.pullbackCompMap_section a g W s)
end BandLine.Line

namespace BandLine.Line
variable {X Y Z : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (L : Line O) (f : ScalarMap O R)
    {j : Z ⟶ X} (hj : Topology.IsOpenEmbedding j)
theorem pullbackOpen_recovery_restrict_section
    (q : ScalarMap O (BandScalarSheaf.onOpen hj R))
    (h : q = f.comp (ScalarMap.openEmbedding hj R)) (W : Opens Y) (s : L.Sections W)
    (V : Opens Z) (hv : V ≤ q.pre W) :
    ((L.pullback f).onOpen hj).action.restrict hv
      ((L.pullbackOpenRecovery f hj q h).hom.app (op (q.pre W)) (L.pullbackSection q W s)) =
    (L.pullback f).action.restrict
      ((hj.functor.map (homOfLE hv)).le.trans
        (((hj.functor.map (eqToHom (congrArg (fun k => k.pre W) h))).le).trans
          (hj.isOpenMap.adjunction.counit.app (f.pre W)).le))
      (L.pullbackSection f W s) := by
  refine (congrArg (((L.pullback f).onOpen hj).action.restrict hv)
    (L.pullbackOpen_recovery_section f hj q h W s)).trans ?_
  exact (L.pullback f).action.restrict_restrict
    (hj.functor.map (homOfLE hv)).le
    (((hj.functor.map (eqToHom (congrArg (fun k => k.pre W) h))).le).trans
      (hj.isOpenMap.adjunction.counit.app (f.pre W)).le) (L.pullbackSection f W s)
end BandLine.Line

namespace BandLine.Line
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {i : Z ⟶ Y} {j : T ⟶ X}
    (hi : Topology.IsOpenEmbedding i) (hj : Topology.IsOpenEmbedding j)
    (f : ScalarMap O R) (g : ScalarMap (BandScalarSheaf.onOpen hi O) (BandScalarSheaf.onOpen hj R))
    (h : (ScalarMap.openEmbedding hi O).comp g = f.comp (ScalarMap.openEmbedding hj R))
theorem openSquareBaseChange_inv_section (L : Line O) (V : Opens Z)
    (s : L.Sections (hi.functor.obj V)) :
    (openSquareBaseChange hi hj f g h L).inv.hom.app (op (g.pre V))
      ((L.onOpen hi).pullbackSection g V s) =
    (L.pullback f).action.restrict
      ((hj.functor.map (homOfLE (g.pre_mono (hi.isOpenMap.adjunction.unit.app V).le))).le.trans
        (((hj.functor.map (eqToHom (congrArg (fun k => k.pre (hi.functor.obj V)) h))).le).trans
          (hj.isOpenMap.adjunction.counit.app (f.pre (hi.functor.obj V))).le))
      (L.pullbackSection f (hi.functor.obj V) s) := by
  let a := ScalarMap.openEmbedding hi O
  let W := hi.functor.obj V
  let k := (hi.isOpenMap.adjunction.unit.app V).le
  let H := L.pullbackOpenRecovery f hj (a.comp g) h
  have hm := (L.onOpen hi).pullbackMap_section g (L.pullbackOpenIso hi).inv V s
  have hc := pullbackComp_openEmbedding_section hi hj g L V s
  have hn := H.naturality (g.pre_mono k) (L.pullbackSection (a.comp g) W s)
  have hr := L.pullbackOpen_recovery_restrict_section f hj
    (a.comp g) h W s (g.pre V) (g.pre_mono k)
  have hf := congrArg (fun b : (L.onOpen hi).pullback g ⟶ (L.pullback f).onOpen hj =>
      b.hom.app (op (g.pre V)) ((L.onOpen hi).pullbackSection g V s))
    (openSquareBaseChange_inv_eq hi hj f g h L)
  have hmapped := congrArg (H.hom.app (op (g.pre V)))
    ((congrArg ((L.pullbackComp a g).hom.hom.app (op (g.pre V))) hm).trans hc)
  exact hf.trans (hmapped.trans (hn.trans hr))
end BandLine.Line

namespace BandLine.Line
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {i : Z ⟶ Y} {j : T ⟶ X}
    (hi : Topology.IsOpenEmbedding i) (hj : Topology.IsOpenEmbedding j)
    (f : ScalarMap O R) (g : ScalarMap (BandScalarSheaf.onOpen hi O) (BandScalarSheaf.onOpen hj R))
    (h : (ScalarMap.openEmbedding hi O).comp g = f.comp (ScalarMap.openEmbedding hj R))
    (L : Line O)
/-- The inverse base-change map preserves every pulled section on every native open.
The restriction inclusion is derived from the scalar square and the two open adjunctions. -/
def OpenSquarePreservesSections
    (a : (L.onOpen hi).pullback g ⟶ (L.pullback f).onOpen hj) : Prop :=
  ∀ (V : Opens Z) (s : L.Sections (hi.functor.obj V)),
    a.hom.app (op (g.pre V)) ((L.onOpen hi).pullbackSection g V s) =
    (L.pullback f).action.restrict
      ((hj.functor.map (homOfLE (g.pre_mono (hi.isOpenMap.adjunction.unit.app V).le))).le.trans
        (((hj.functor.map (eqToHom (congrArg (fun k => k.pre (hi.functor.obj V)) h))).le).trans
          (hj.isOpenMap.adjunction.counit.app (f.pre (hi.functor.obj V))).le))
      (L.pullbackSection f (hi.functor.obj V) s)
theorem openSquareBaseChange_preservesSections :
    OpenSquarePreservesSections hi hj f g h L (openSquareBaseChange hi hj f g h L).inv :=
  openSquareBaseChange_inv_section hi hj f g h L
end BandLine.Line

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (L : Line O) (f : ScalarMap O R) (U : Opens Y)
theorem pullbackOpenBaseChange_preservesSections :
    OpenSquarePreservesSections U.isOpenEmbedding (f.pre U).isOpenEmbedding f (f.onOpen U)
      (f.onOpen_square U) L (L.pullbackOpenBaseChange f U).inv :=
  openSquareBaseChange_preservesSections U.isOpenEmbedding (f.pre U).isOpenEmbedding f
    (f.onOpen U) (f.onOpen_square U) L
end BandLine.Line

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (L : Line O) (f : ScalarMap O R) (U : Opens Y)
theorem pullbackOpenBaseChange_pullUnit :
    ((L.onOpen U.isOpenEmbedding).pullUnit (f.onOpen U)).postcomp
      (L.pullbackOpenBaseChange f U).inv = L.pullUnitOnOpen f U := by
  apply Semilinear.ext
  exact L.pullbackOpenBaseChange_preservesSections f U
end BandLine.Line

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (L : Line O) (f : ScalarMap O R) (U : Opens Y)
theorem pullbackOpenBaseChange_inv_section (V : Opens (TopCat.of U))
    (s : L.Sections (U.isOpenEmbedding.functor.obj V)) :
    (L.pullbackOpenBaseChange f U).inv.hom.app (op ((f.onOpen U).pre V))
      ((L.onOpen U.isOpenEmbedding).pullbackSection (f.onOpen U) V s) =
    (L.pullUnitOnOpen f U).app V s :=
  congrArg (fun b : Semilinear (f.onOpen U) (L.onOpen U.isOpenEmbedding).action
    ((L.pullback f).onOpen (f.pre U).isOpenEmbedding).action => b.app V s)
    (L.pullbackOpenBaseChange_pullUnit f U)
end BandLine.Line

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {f : ScalarMap O R}
    {A : Action.{u,u,u} O} {B C : Line R}
private theorem semilinear_postcomp_inv_hom (b : Semilinear f A C.action) (e : B ≅ C) :
    (b.postcomp e.inv).postcomp e.hom = b := by
  apply Semilinear.ext
  intro W s
  exact congrArg (fun a : C ⟶ C => a.hom.app (op (f.pre W)) (b.app W s)) e.inv_hom_id
end BandLine.Line
namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (L : Line O) (f : ScalarMap O R) (U : Opens Y)
theorem pullbackOpenBaseChange_pullUnit_hom :
    (L.pullUnitOnOpen f U).postcomp (L.pullbackOpenBaseChange f U).hom =
      (L.onOpen U.isOpenEmbedding).pullUnit (f.onOpen U) := by
  have h := congrArg (fun b : Semilinear (f.onOpen U) (L.onOpen U.isOpenEmbedding).action
      ((L.pullback f).onOpen (f.pre U).isOpenEmbedding).action =>
      b.postcomp (L.pullbackOpenBaseChange f U).hom) (L.pullbackOpenBaseChange_pullUnit f U)
  exact h.symm.trans (semilinear_postcomp_inv_hom
    ((L.onOpen U.isOpenEmbedding).pullUnit (f.onOpen U)) (L.pullbackOpenBaseChange f U))
theorem pullbackOpenBaseChange_section (V : Opens (TopCat.of U))
    (s : L.Sections (U.isOpenEmbedding.functor.obj V)) :
    (L.pullbackOpenBaseChange f U).hom.hom.app (op ((f.onOpen U).pre V))
      ((L.pullUnitOnOpen f U).app V s) =
    (L.onOpen U.isOpenEmbedding).pullbackSection (f.onOpen U) V s :=
  congrArg (fun b : Semilinear (f.onOpen U) (L.onOpen U.isOpenEmbedding).action
    ((L.onOpen U.isOpenEmbedding).pullback (f.onOpen U)).action => b.app V s)
    (L.pullbackOpenBaseChange_pullUnit_hom f U)
end BandLine.Line


namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ x : Y, ∃ i, x ∈ U i)
    (f : ScalarMap O R) (d : LineData O U)
include cover in
theorem pullback_cover : ∀ x : X, ∃ i, x ∈ f.pre (U i) := fun x => cover (f.base x)
def pullbackLocalLine (i : ι) : Line (BandScalarSheaf.onOpen (f.pre (U i)).isOpenEmbedding R) :=
  (d.obj.localLine d.property i).pullback (f.onOpen (U i))
def pullbackLocalIso (i : ι) :
    (((lineDescentFunctor cover).obj d).pullback f).onOpen (f.pre (U i)).isOpenEmbedding ≅
      pullbackLocalLine f d i :=
  ((lineDescentFunctor cover).obj d).pullbackOpenBaseChange f (U i) ≪≫
    (((lineDescentFunctor cover).obj d).onOpen (U i).isOpenEmbedding).pullbackIso (f.onOpen (U i))
      (d.obj.lineRecovery cover d.property i)
/-- Pull each given native local line along its actual restricted scalar map. -/
def pullbackData : NativeOpenActionData R (fun i => f.pre (U i)) :=
  (ofGlobal (((lineDescentFunctor cover).obj d).pullback f).action).transport
    (fun i => (pullbackLocalLine f d i).action)
    (fun i => Line.actionFunctor.mapIso (pullbackLocalIso cover f d i))
theorem pullbackData_regular : (pullbackData cover f d).IsLocallyRegular :=
  fun i => (pullbackLocalLine f d i).locally_free
def pullbackLineData : LineData R (fun i => f.pre (U i)) :=
  ⟨pullbackData cover f d, pullbackData_regular cover f d⟩
/-- Recover geometric pullback by descending the pulled native local lines. -/
def pullbackDescentIso : ((lineDescentFunctor cover).obj d).pullback f ≅
    (lineDescentFunctor (pullback_cover cover f)).obj (pullbackLineData cover f d) :=
  globalLineRecovery _ (pullback_cover cover f) ≪≫
    (ofGlobal (((lineDescentFunctor cover).obj d).pullback f).action).transportLineIso
      (fun i => (pullbackLocalLine f d i).action)
      (fun i => Line.actionFunctor.mapIso (pullbackLocalIso cover f d i))
      (pullback_cover cover f) (ofGlobal_regular _)
theorem pullbackDescentIso_local (i : ι) :
    (pullbackDescentIso cover f d).hom.onOpen (f.pre (U i)).isOpenEmbedding ≫
      ((pullbackData cover f d).lineRecovery (pullback_cover cover f) (pullbackData_regular cover f d) i).hom =
    (pullbackLocalIso cover f d i).hom :=
  transportGlobalIso_local (pullback_cover cover f) (((lineDescentFunctor cover).obj d).pullback f).action
    (fun i => (pullbackLocalLine f d i).action)
    (fun i => Line.actionFunctor.mapIso (pullbackLocalIso cover f d i)) i

theorem pullbackLocalIso_section (i : ι) (V : Opens (TopCat.of (U i)))
    (s : ((lineDescentFunctor cover).obj d).Sections ((U i).isOpenEmbedding.functor.obj V)) :
    (pullbackLocalIso cover f d i).hom.hom.app (op ((f.onOpen (U i)).pre V))
      ((((lineDescentFunctor cover).obj d).pullUnitOnOpen f (U i)).app V s) =
    (d.obj.localLine d.property i).pullbackSection (f.onOpen (U i)) V
      ((d.obj.lineRecovery cover d.property i).hom.hom.app (op V) s) := by
  change (((((lineDescentFunctor cover).obj d).onOpen (U i).isOpenEmbedding).pullbackMap
    (f.onOpen (U i)) (d.obj.lineRecovery cover d.property i).hom).hom.app (op ((f.onOpen (U i)).pre V)))
    ((((lineDescentFunctor cover).obj d).pullbackOpenBaseChange f (U i)).hom.hom.app
      (op ((f.onOpen (U i)).pre V)) _) = _
  rw [Line.pullbackOpenBaseChange_section]
  exact (((lineDescentFunctor cover).obj d).onOpen (U i).isOpenEmbedding).pullbackMap_section
    (f.onOpen (U i)) (d.obj.lineRecovery cover d.property i).hom V s
theorem pullbackLocalIso_naturality {e : LineData O U} (a : d ⟶ e) (i : ι) :
    (((lineDescentFunctor cover).obj d).pullbackMap f ((lineDescentFunctor cover).map a)).onOpen
      (f.pre (U i)).isOpenEmbedding ≫ (pullbackLocalIso cover f e i).hom =
    (pullbackLocalIso cover f d i).hom ≫
      (d.obj.localLine d.property i).pullbackMap (f.onOpen (U i)) (a.hom.localMap i) := by
  let L := (lineDescentFunctor cover).obj d
  let M := (lineDescentFunctor cover).obj e
  let g := f.onOpen (U i)
  let P := Line.pullbackFunctor g
  have hr : (((lineDescentFunctor cover).map a).onOpen (U i).isOpenEmbedding :
      L.onOpen (U i).isOpenEmbedding ⟶ M.onOpen (U i).isOpenEmbedding) ≫
      (e.obj.lineRecovery cover e.property i).hom =
      (d.obj.lineRecovery cover d.property i).hom ≫ a.hom.localMap i := lineRecovery_naturality cover a i
  have hp := congrArg (fun m : L.onOpen (U i).isOpenEmbedding ⟶ e.obj.localLine e.property i => P.map m) hr
  simp only [Functor.map_comp] at hp
  change ((L.pullbackMap f ((lineDescentFunctor cover).map a)).onOpen (f.pre (U i)).isOpenEmbedding ≫
    (M.pullbackOpenBaseChange f (U i)).hom ≫ P.map (e.obj.lineRecovery cover e.property i).hom :
    (L.pullback f).onOpen (f.pre (U i)).isOpenEmbedding ⟶ pullbackLocalLine f e i) =
    ((L.pullbackOpenBaseChange f (U i)).hom ≫ P.map (d.obj.lineRecovery cover d.property i).hom) ≫
      P.map (a.hom.localMap i)
  rw [← Category.assoc]
  have hc := L.pullbackOpenBaseChange_naturality f (U i) ((lineDescentFunctor cover).map a)
  refine (congrArg (fun m : (L.pullback f).onOpen (f.pre (U i)).isOpenEmbedding ⟶
    (M.onOpen (U i).isOpenEmbedding).pullback g => m ≫ P.map (e.obj.lineRecovery cover e.property i).hom) hc).trans ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun m : P.obj (L.onOpen (U i).isOpenEmbedding) ⟶ P.obj (e.obj.localLine e.property i) =>
      (L.pullbackOpenBaseChange f (U i)).hom ≫ m) hp).trans (Category.assoc _ _ _).symm)

def pullbackDataMap {e : LineData O U} (a : d ⟶ e) :
    pullbackData cover f d ⟶ pullbackData cover f e := by
  unfold pullbackData
  exact transportMap (fun i => (pullbackLocalLine f d i).action) (fun i => (pullbackLocalLine f e i).action)
    (fun i => Line.actionFunctor.mapIso (pullbackLocalIso cover f d i))
    (fun i => Line.actionFunctor.mapIso (pullbackLocalIso cover f e i))
    ((restrictionHomEquiv _ _ (pullback_cover cover f))
      (((lineDescentFunctor cover).obj d).pullbackMap f ((lineDescentFunctor cover).map a)))
theorem pullbackDataMap_local {e : LineData O U} (a : d ⟶ e) (i : ι) :
    (pullbackDataMap cover f d a).localMap i =
      (d.obj.localLine d.property i).pullbackMap (f.onOpen (U i)) (a.hom.localMap i) := by
  change (transportMap _ _ _ _ _).localMap i = _
  rw [transportMap_local, restrictionHomEquiv_local]
  change ((pullbackLocalIso cover f d i).inv ≫
    (((lineDescentFunctor cover).obj d).pullbackMap f ((lineDescentFunctor cover).map a)).onOpen
      (f.pre (U i)).isOpenEmbedding ≫ (pullbackLocalIso cover f e i).hom :
      pullbackLocalLine f d i ⟶ pullbackLocalLine f e i) = _
  rw [pullbackLocalIso_naturality, Iso.inv_hom_id_assoc]
theorem pullbackDataMap_id : pullbackDataMap cover f d (𝟙 d) = 𝟙 (pullbackData cover f d) := by
  apply Hom.ext
  intro i
  refine (pullbackDataMap_local cover f d (𝟙 d) i).trans ?_
  have hd : ((𝟙 d : d ⟶ d).hom.localMap i : d.obj.localLine d.property i ⟶ d.obj.localLine d.property i) = 𝟙 _ :=
    identity_local d.obj i
  exact (congrArg ((d.obj.localLine d.property i).pullbackMap (f.onOpen (U i))) hd).trans
    (((d.obj.localLine d.property i).pullbackMap_id (f.onOpen (U i))).trans
      (identity_local (pullbackData cover f d) i).symm)
theorem pullbackDataMap_comp {e c : LineData O U} (a : d ⟶ e) (b : e ⟶ c) :
    pullbackDataMap cover f d (a ≫ b) = pullbackDataMap cover f d a ≫ pullbackDataMap cover f e b := by
  apply Hom.ext
  intro i
  refine (pullbackDataMap_local cover f d (a ≫ b) i).trans ?_
  have hab : ((a ≫ b : d ⟶ c).hom.localMap i : d.obj.localLine d.property i ⟶ c.obj.localLine c.property i) =
      (a.hom.localMap i : d.obj.localLine d.property i ⟶ e.obj.localLine e.property i) ≫ b.hom.localMap i :=
    compose_local a.hom b.hom i
  refine (congrArg ((d.obj.localLine d.property i).pullbackMap (f.onOpen (U i))) hab).trans ?_
  refine ((d.obj.localLine d.property i).pullbackMap_comp (f.onOpen (U i))
    (M := e.obj.localLine e.property i) (N := c.obj.localLine c.property i)
    (a.hom.localMap i) (b.hom.localMap i)).trans ?_
  exact (congrArg₂ (fun (g : pullbackLocalLine f d i ⟶ pullbackLocalLine f e i)
      (h : pullbackLocalLine f e i ⟶ pullbackLocalLine f c i) => g ≫ h)
      (pullbackDataMap_local cover f d a i).symm (pullbackDataMap_local cover f e b i).symm).trans
    (compose_local (pullbackDataMap cover f d a) (pullbackDataMap cover f e b) i).symm
def pullbackLineDataMap {e : LineData O U} (a : d ⟶ e) :
    pullbackLineData cover f d ⟶ pullbackLineData cover f e := ObjectProperty.homMk (pullbackDataMap cover f d a)
theorem pullbackDescentIso_naturality {e : LineData O U} (a : d ⟶ e) :
    ((lineDescentFunctor cover).obj d).pullbackMap f ((lineDescentFunctor cover).map a) ≫
      (pullbackDescentIso cover f e).hom =
    (pullbackDescentIso cover f d).hom ≫
      (lineDescentFunctor (pullback_cover cover f)).map (pullbackLineDataMap cover f d a) :=
  transportGlobalIso_naturality (pullback_cover cover f)
    (fun i => (pullbackLocalLine f d i).action) (fun i => (pullbackLocalLine f e i).action)
    (fun i => Line.actionFunctor.mapIso (pullbackLocalIso cover f d i))
    (fun i => Line.actionFunctor.mapIso (pullbackLocalIso cover f e i))
    (((lineDescentFunctor cover).obj d).pullbackMap f ((lineDescentFunctor cover).map a))
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ x : Y, ∃ i, x ∈ U i) (f : ScalarMap O R)
def pullbackDataFunctor : LineData O U ⥤ LineData R (fun i => f.pre (U i)) where
  obj := pullbackLineData cover f
  map {d _} a := pullbackLineDataMap cover f d a
  map_id d := by
    apply ObjectProperty.hom_ext
    exact pullbackDataMap_id cover f d
  map_comp {d _ _} a b := by
    apply ObjectProperty.hom_ext
    exact pullbackDataMap_comp cover f d a b
/-- The native descent equivalences commute naturally with geometric pullback. -/
def pullbackDescentNatIso :
    lineDescentFunctor cover ⋙ Line.pullbackFunctor f ≅
      pullbackDataFunctor cover f ⋙ lineDescentFunctor (pullback_cover cover f) :=
  NatIso.ofComponents (pullbackDescentIso cover f) (fun a => pullbackDescentIso_naturality cover f _ a)
end BandScalarSheaf.NativeOpenActionData

namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
theorem pullbackId_naturality {L M : Line O} (a : L ⟶ M) :
    L.pullbackMap (ScalarMap.id O) a ≫ M.pullbackId.hom = L.pullbackId.hom ≫ a := by
  apply L.pullback_hom_ext (ScalarMap.id O)
  intro W s
  change M.pullbackId.hom.hom.app (op W)
    ((L.pullbackMap (ScalarMap.id O) a).hom.app (op W) (L.pullbackSection (ScalarMap.id O) W s)) =
      a.hom.app (op W) (L.pullbackId.hom.hom.app (op W) (L.pullbackSection (ScalarMap.id O) W s))
  exact (congrArg (M.pullbackId.hom.hom.app (op W)) (L.pullbackMap_section (ScalarMap.id O) a W s)).trans
    ((M.pullbackId_section W (a.hom.app (op W) s)).trans
      (congrArg (a.hom.app (op W)) (L.pullbackId_section W s)).symm)
def pullbackIdNatIso : pullbackFunctor (ScalarMap.id O) ≅ 𝟭 (Line O) :=
  NatIso.ofComponents (fun L => L.pullbackId) (fun a => pullbackId_naturality a)
end BandLine.Line

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i)
/-- The identity base map induces identity on native line data, up to the derived comparison. -/
def pullbackDataId : pullbackDataFunctor cover (ScalarMap.id O) ≅ 𝟭 (LineData O U) :=
  ((lineDescentFullyFaithful cover).whiskeringRight (LineData O U)).preimageIso
    ((pullbackDescentNatIso cover (ScalarMap.id O)).symm ≪≫
      Functor.isoWhiskerLeft (lineDescentFunctor cover) Line.pullbackIdNatIso)
theorem pullbackDataId_descent (d : LineData O U) :
    (lineDescentFunctor cover).map ((pullbackDataId cover).hom.app d) =
      (pullbackDescentIso cover (ScalarMap.id O) d).inv ≫
        ((lineDescentFunctor cover).obj d).pullbackId.hom :=
  congrArg (fun a : pullbackDataFunctor cover (ScalarMap.id O) ⋙ lineDescentFunctor cover ⟶
    lineDescentFunctor cover => a.app d)
    (((lineDescentFullyFaithful (O := O) cover).whiskeringRight (LineData O U)).map_preimage
      (X := pullbackDataFunctor cover (ScalarMap.id O)) (Y := 𝟭 (LineData O U))
      (((pullbackDescentNatIso cover (ScalarMap.id O)).symm ≪≫
        Functor.isoWhiskerLeft (lineDescentFunctor cover) Line.pullbackIdNatIso).hom))
theorem pullbackDataId_coherence (d : LineData O U) :
    (pullbackDescentIso cover (ScalarMap.id O) d).hom ≫
      (lineDescentFunctor cover).map ((pullbackDataId cover).hom.app d) =
    ((lineDescentFunctor cover).obj d).pullbackId.hom := by
  rw [pullbackDataId_descent, Iso.hom_inv_id_assoc]
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X Y Z : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ x : Y, ∃ i, x ∈ U i)
    (f : ScalarMap O R) (g : ScalarMap R S)
/-- Composite scalar pullback agrees with successive native local pullbacks. -/
def pullbackDataComp :
    pullbackDataFunctor cover f ⋙ pullbackDataFunctor (pullback_cover cover f) g ≅
      pullbackDataFunctor cover (f.comp g) :=
  ((lineDescentFullyFaithful (pullback_cover (pullback_cover cover f) g)).whiskeringRight
    (LineData O U)).preimageIso
    (Functor.isoWhiskerLeft (pullbackDataFunctor cover f)
        (pullbackDescentNatIso (pullback_cover cover f) g).symm ≪≫
      Functor.isoWhiskerRight (pullbackDescentNatIso cover f).symm (Line.pullbackFunctor g) ≪≫
      Functor.isoWhiskerLeft (lineDescentFunctor cover) (Line.pullbackCompNatIso f g) ≪≫
      pullbackDescentNatIso cover (f.comp g))
theorem pullbackDataComp_descent (d : LineData O U) :
    (lineDescentFunctor (pullback_cover (pullback_cover cover f) g)).map ((pullbackDataComp cover f g).hom.app d) =
    (pullbackDescentIso (pullback_cover cover f) g (pullbackLineData cover f d)).inv ≫
      (Line.pullbackFunctor g).map (pullbackDescentIso cover f d).inv ≫
      (((lineDescentFunctor cover).obj d).pullbackComp f g).hom ≫
      (pullbackDescentIso cover (f.comp g) d).hom := by
  exact congrArg (fun a : (pullbackDataFunctor cover f ⋙ pullbackDataFunctor (pullback_cover cover f) g) ⋙
      lineDescentFunctor (pullback_cover (pullback_cover cover f) g) ⟶
      pullbackDataFunctor cover (f.comp g) ⋙ lineDescentFunctor (pullback_cover (pullback_cover cover f) g) => a.app d)
    (((lineDescentFullyFaithful (O := S) (pullback_cover (pullback_cover cover f) g)).whiskeringRight
      (LineData O U)).map_preimage
      (X := pullbackDataFunctor cover f ⋙ pullbackDataFunctor (pullback_cover cover f) g)
      (Y := pullbackDataFunctor cover (f.comp g))
      (Functor.isoWhiskerLeft (pullbackDataFunctor cover f)
          (pullbackDescentNatIso (pullback_cover cover f) g).symm ≪≫
        Functor.isoWhiskerRight (pullbackDescentNatIso cover f).symm (Line.pullbackFunctor g) ≪≫
        Functor.isoWhiskerLeft (lineDescentFunctor cover) (Line.pullbackCompNatIso f g) ≪≫
        pullbackDescentNatIso cover (f.comp g)).hom)
theorem pullbackDataComp_coherence (d : LineData O U) :
    (Line.pullbackFunctor g).map (pullbackDescentIso cover f d).hom ≫
      (pullbackDescentIso (pullback_cover cover f) g (pullbackLineData cover f d)).hom ≫
      (lineDescentFunctor (pullback_cover (pullback_cover cover f) g)).map ((pullbackDataComp cover f g).hom.app d) =
    (((lineDescentFunctor cover).obj d).pullbackComp f g).hom ≫
      (pullbackDescentIso cover (f.comp g) d).hom := by
  rw [pullbackDataComp_descent, Iso.hom_inv_id_assoc]
  change ((Line.pullbackFunctor g).mapIso (pullbackDescentIso cover f d)).hom ≫
    ((Line.pullbackFunctor g).mapIso (pullbackDescentIso cover f d)).inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]
private theorem semilinear_postcomp_three {T V : TopCat.{u}} {Q : TopCat.Sheaf BandCat.{u} T}
    {P : TopCat.Sheaf BandCat.{u} V} {q : ScalarMap Q P} {L : Action.{u,u,u} Q}
    {A B C D E : Action.{u,u,u} P} (v : Semilinear q L A) (w : Semilinear q L E)
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : A ⟶ E) (e : E ⟶ D)
    (h : a ≫ b ≫ c = d ≫ e) (hw : v.postcomp d = w) :
    ((v.postcomp a).postcomp b).postcomp c = w.postcomp e := by
  have hv : ((v.postcomp a).postcomp b).postcomp c = (v.postcomp d).postcomp e :=
    congrArg (fun m : A ⟶ D => v.postcomp m) h
  exact hv.trans (congrArg (fun m => m.postcomp e) hw)
private theorem pullbackComp_unit (L : Line O) :
    ((L.pullUnit f).comp ((L.pullback f).pullUnit g)).postcomp (L.pullbackComp f g).hom =
      L.pullUnit (f.comp g) := by
  apply Semilinear.ext
  exact L.pullbackCompMap_section f g

private theorem pullbackDataComp_comparisonUnit (d : LineData O U) :
    ((((((lineDescentFunctor cover).obj d).pullUnit f).comp
      ((((lineDescentFunctor cover).obj d).pullback f).pullUnit g)).postcomp
        ((Line.pullbackFunctor g).map (pullbackDescentIso cover f d).hom)).postcomp
        (pullbackDescentIso (pullback_cover cover f) g (pullbackLineData cover f d)).hom).postcomp
        ((lineDescentFunctor (pullback_cover (pullback_cover cover f) g)).map ((pullbackDataComp cover f g).hom.app d)) =
    (((lineDescentFunctor cover).obj d).pullUnit (f.comp g)).postcomp
      (pullbackDescentIso cover (f.comp g) d).hom :=
  semilinear_postcomp_three _ _ _ _ _ _ _ (pullbackDataComp_coherence cover f g d)
    (pullbackComp_unit f g _)

/-- The actual semilinear section map into descended native pullback data. -/
def pullbackDataUnit (d : LineData O U) :
    Semilinear f ((lineDescentFunctor cover).obj d).action
      ((lineDescentFunctor (pullback_cover cover f)).obj (pullbackLineData cover f d)).action :=
  (((lineDescentFunctor cover).obj d).pullUnit f).postcomp (pullbackDescentIso cover f d).hom

def pullbackDataDoubleUnit (d : LineData O U) :
    Semilinear (f.comp g) ((lineDescentFunctor cover).obj d).action
      ((lineDescentFunctor (pullback_cover (pullback_cover cover f) g)).obj
        (pullbackLineData (pullback_cover cover f) g (pullbackLineData cover f d))).action :=
  (pullbackDataUnit cover f d).comp (pullbackDataUnit (pullback_cover cover f) g (pullbackLineData cover f d))

private theorem pullUnit_comp_postcomp (L : Line O) (N : Line R) {P : Action.{u,u,u} S}
    (k : L.pullback f ⟶ N) (q : (N.pullback g).action ⟶ P) :
    ((L.pullUnit f).postcomp k).comp ((N.pullUnit g).postcomp q) =
    (((L.pullUnit f).comp ((L.pullback f).pullUnit g)).postcomp ((L.pullback f).pullbackMap g k)).postcomp q := by
  apply Semilinear.ext
  intro W s
  exact congrArg (q.hom.app (op (g.pre (f.pre W))))
    ((L.pullback f).pullbackMap_section g k (f.pre W) (L.pullbackSection f W s)).symm

theorem pullbackDataComp_unit (d : LineData O U) :
    (pullbackDataDoubleUnit cover f g d).postcomp
      ((lineDescentFunctor (pullback_cover (pullback_cover cover f) g)).map ((pullbackDataComp cover f g).hom.app d)) =
    pullbackDataUnit cover (f.comp g) d := by
  have hu := pullUnit_comp_postcomp f g ((lineDescentFunctor cover).obj d)
    ((lineDescentFunctor (pullback_cover cover f)).obj (pullbackLineData cover f d))
    (pullbackDescentIso cover f d).hom
    (pullbackDescentIso (pullback_cover cover f) g (pullbackLineData cover f d)).hom
  exact (congrArg (fun b => b.postcomp
    ((lineDescentFunctor (pullback_cover (pullback_cover cover f) g)).map ((pullbackDataComp cover f g).hom.app d))) hu).trans
      (pullbackDataComp_comparisonUnit cover f g d)

theorem pullbackDataComp_section (d : LineData O U) (W : Opens Y)
    (s : ((lineDescentFunctor cover).obj d).Sections W) :
    ((pullbackDataDoubleUnit cover f g d).postcomp
      ((lineDescentFunctor (pullback_cover (pullback_cover cover f) g)).map
        ((pullbackDataComp cover f g).hom.app d))).app W s =
    (pullbackDataUnit cover (f.comp g) d).app W s :=
  congrArg (fun b : Semilinear (f.comp g) ((lineDescentFunctor cover).obj d).action
    ((lineDescentFunctor (pullback_cover cover (f.comp g))).obj (pullbackLineData cover (f.comp g) d)).action => b.app W s)
    (pullbackDataComp_unit cover f g d)
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i) (d : LineData O U)
theorem pullbackDataId_unit :
    (pullbackDataUnit cover (ScalarMap.id O) d).postcomp
      ((lineDescentFunctor cover).map ((pullbackDataId cover).hom.app d)) =
    Semilinear.id ((lineDescentFunctor cover).obj d).action := by
  have h := congrArg (fun a : ((lineDescentFunctor cover).obj d).pullback (ScalarMap.id O) ⟶
      (lineDescentFunctor cover).obj d => (((lineDescentFunctor cover).obj d).pullUnit (ScalarMap.id O)).postcomp a)
    (pullbackDataId_coherence cover d)
  refine h.trans ?_
  apply Semilinear.ext
  exact ((lineDescentFunctor cover).obj d).pullbackId_section

theorem pullbackDataId_section (W : Opens X) (s : ((lineDescentFunctor cover).obj d).Sections W) :
    ((pullbackDataUnit cover (ScalarMap.id O) d).postcomp
      ((lineDescentFunctor cover).map ((pullbackDataId cover).hom.app d))).app W s = s :=
  congrArg (fun b : Semilinear (ScalarMap.id O) ((lineDescentFunctor cover).obj d).action
    ((lineDescentFunctor cover).obj d).action => b.app W s) (pullbackDataId_unit cover d)
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.Semilinear
variable {X Y Z : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z}
    {f : ScalarMap O R} {g : ScalarMap R S}
    {L : Action.{u,u,u} O} {M : Action.{u,u,u} R} {N : Action.{u,u,u} S}
def DeterminesMaps (v : Semilinear f L M) : Prop :=
  ∀ {P : Action.{u,u,u} R} {a b : M ⟶ P},
    (∀ W s, a.hom.app (op (f.pre W)) (v.app W s) = b.hom.app (op (f.pre W)) (v.app W s)) → a = b
theorem comp_hom_ext (v : Semilinear f L M) (w : Semilinear g M N)
    (hv : ∀ {P : Action.{u,u,u} R} {a b : M ⟶ P},
      (∀ W s, a.hom.app (op (f.pre W)) (v.app W s) = b.hom.app (op (f.pre W)) (v.app W s)) → a = b)
    (hw : ∀ {P : Action.{u,u,u} S} {a b : N ⟶ P},
      (∀ W s, a.hom.app (op (g.pre W)) (w.app W s) = b.hom.app (op (g.pre W)) (w.app W s)) → a = b)
    {P : Action.{u,u,u} S} {a b : N ⟶ P}
    (h : ∀ W s, a.hom.app (op ((f.comp g).pre W)) ((v.comp w).app W s) =
      b.hom.app (op ((f.comp g).pre W)) ((v.comp w).app W s)) : a = b := by
  have hh : (Semilinear.homEquiv (f := g)).symm (w.postcomp a) =
      (Semilinear.homEquiv (f := g)).symm (w.postcomp b) := hv h
  apply hw
  intro W s
  exact congrArg (fun k => k.hom.app (op W) s) hh
theorem DeterminesMaps.comp {v : Semilinear f L M} {w : Semilinear g M N}
    (hv : v.DeterminesMaps) (hw : w.DeterminesMaps) : (v.comp w).DeterminesMaps :=
  fun he => comp_hom_ext v w hv hw he
theorem DeterminesMaps.postcomp_injective {v : Semilinear f L M} (hv : v.DeterminesMaps)
    (P : Action.{u,u,u} R) : Function.Injective (fun a : M ⟶ P => v.postcomp a) := by
  intro a b h
  apply hv
  intro W s
  exact congrArg (fun z : Semilinear f L P => z.app W s) h
end BandScalarSheaf.Semilinear

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ x : Y, ∃ i, x ∈ U i)
    (f : ScalarMap O R) (d : LineData O U)
/-- Native recovery preserves the scalar-extension universal property against every pointed action target. -/
def pullbackDataUniversal (N : Action.{u,u,u} R) :
    (((lineDescentFunctor (pullback_cover cover f)).obj (pullbackLineData cover f d)).action ⟶ N) ≃
      Semilinear f ((lineDescentFunctor cover).obj d).action N :=
  (Iso.homCongr (Line.actionFunctor.mapIso (pullbackDescentIso cover f d)).symm (Iso.refl N)).trans
    (((lineDescentFunctor cover).obj d).pullbackUniversal f N)
theorem pullbackDataUniversal_apply (N : Action.{u,u,u} R)
    (a : ((lineDescentFunctor (pullback_cover cover f)).obj (pullbackLineData cover f d)).action ⟶ N) :
    pullbackDataUniversal cover f d N a = (pullbackDataUnit cover f d).postcomp a := by
  change (((lineDescentFunctor cover).obj d).pullbackUniversal f N)
    ((pullbackDescentIso cover f d).hom ≫ a ≫ 𝟙 N) = _
  rw [Category.comp_id, Line.pullbackUniversal_apply]
  rfl
theorem pullbackData_hom_ext {N : Action.{u,u,u} R}
    {a b : ((lineDescentFunctor (pullback_cover cover f)).obj (pullbackLineData cover f d)).action ⟶ N}
    (h : ∀ W s, a.hom.app (op (f.pre W)) ((pullbackDataUnit cover f d).app W s) =
      b.hom.app (op (f.pre W)) ((pullbackDataUnit cover f d).app W s)) : a = b := by
  apply (pullbackDataUniversal cover f d N).injective
  rw [pullbackDataUniversal_apply, pullbackDataUniversal_apply]
  exact Semilinear.ext h
theorem pullbackDataUnit_determinesMaps : (pullbackDataUnit cover f d).DeterminesMaps :=
  fun he => pullbackData_hom_ext cover f d he
theorem determinesMaps_comp_pullback {T : TopCat.{u}} {P : TopCat.Sheaf BandCat.{u} T}
    {q : ScalarMap P O} {L : Action.{u,u,u} P}
    (b : Semilinear q L ((lineDescentFunctor cover).obj d).action) (hb : b.DeterminesMaps) :
    (b.comp (pullbackDataUnit cover f d)).DeterminesMaps :=
  hb.comp (pullbackDataUnit_determinesMaps cover f d)
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X Y Z : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ x : Y, ∃ i, x ∈ U i)
    (f : ScalarMap O R) (g : ScalarMap R S) (d : LineData O U)
theorem pullbackData_twice_hom_ext {N : Action.{u,u,u} S}
    {a b : ((lineDescentFunctor (pullback_cover (pullback_cover cover f) g)).obj
      (pullbackLineData (pullback_cover cover f) g (pullbackLineData cover f d))).action ⟶ N}
    (h : ∀ W s, a.hom.app (op ((f.comp g).pre W)) ((pullbackDataDoubleUnit cover f g d).app W s) =
      b.hom.app (op ((f.comp g).pre W)) ((pullbackDataDoubleUnit cover f g d).app W s)) : a = b :=
  Semilinear.comp_hom_ext (pullbackDataUnit cover f d)
    (pullbackDataUnit (pullback_cover cover f) g (pullbackLineData cover f d))
    (fun he => pullbackData_hom_ext cover f d he)
    (fun he => pullbackData_hom_ext (pullback_cover cover f) g (pullbackLineData cover f d) he) h

theorem pullbackDataDoubleUnit_determinesMaps : (pullbackDataDoubleUnit cover f g d).DeterminesMaps :=
  fun he => pullbackData_twice_hom_ext cover f g d he
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ x : Y, ∃ i, x ∈ U i)
    (f : ScalarMap O R) (g : ScalarMap R S) (h : ScalarMap S Q) (d : LineData O U)
def pullbackDataTripleUnit :
    Semilinear ((f.comp g).comp h) ((lineDescentFunctor cover).obj d).action
      ((lineDescentFunctor (pullback_cover (pullback_cover (pullback_cover cover f) g) h)).obj
        (pullbackLineData (pullback_cover (pullback_cover cover f) g) h
          (pullbackLineData (pullback_cover cover f) g (pullbackLineData cover f d)))).action :=
  (pullbackDataDoubleUnit cover f g d).comp
    (pullbackDataUnit (pullback_cover (pullback_cover cover f) g) h
      (pullbackLineData (pullback_cover cover f) g (pullbackLineData cover f d)))
theorem pullbackDataTripleUnit_eq : pullbackDataTripleUnit cover f g h d =
    (pullbackDataDoubleUnit cover f g d).comp
      (pullbackDataUnit (pullback_cover (pullback_cover cover f) g) h
        (pullbackLineData (pullback_cover cover f) g (pullbackLineData cover f d))) := rfl
theorem pullbackDataTripleUnit_determinesMaps : (pullbackDataTripleUnit cover f g h d).DeterminesMaps := by
  rw [pullbackDataTripleUnit_eq]
  exact determinesMaps_comp_pullback (pullback_cover (pullback_cover cover f) g) h
    (pullbackLineData (pullback_cover cover f) g (pullbackLineData cover f d))
    (pullbackDataDoubleUnit cover f g d) (pullbackDataDoubleUnit_determinesMaps cover f g d)

theorem pullbackData_three_hom_ext {N : Action.{u,u,u} Q}
    {a b : ((lineDescentFunctor (pullback_cover (pullback_cover (pullback_cover cover f) g) h)).obj
      (pullbackLineData (pullback_cover (pullback_cover cover f) g) h
        (pullbackLineData (pullback_cover cover f) g (pullbackLineData cover f d)))).action ⟶ N}
    (he : ∀ W s, a.hom.app (op (((f.comp g).comp h).pre W)) ((pullbackDataTripleUnit cover f g h d).app W s) =
      b.hom.app (op (((f.comp g).comp h).pre W)) ((pullbackDataTripleUnit cover f g h d).app W s)) : a = b := by
  exact pullbackDataTripleUnit_determinesMaps cover f g h d he
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.Semilinear
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T}
    {f : ScalarMap O R} {g : ScalarMap R S} {h : ScalarMap S Q}
    {L : Action.{u,u,u} O} {M M' M'' : Action.{u,u,u} R} {N N' : Action.{u,u,u} S} {P : Action.{u,u,u} Q}
theorem postcomp_assoc (v : Semilinear f L M) (a : M ⟶ M') (b : M' ⟶ M'') :
    (v.postcomp a).postcomp b = v.postcomp (a ≫ b) := rfl
theorem comp_postcomp (v : Semilinear f L M) (w : Semilinear g M N) (a : N ⟶ N') :
    (v.comp w).postcomp a = v.comp (w.postcomp a) := rfl
theorem postcomp_comp (v : Semilinear f L M) (a : M ⟶ M') (w : Semilinear g M' N) :
    (v.postcomp a).comp w = v.comp (w.precomp a) := rfl
theorem comp_assoc (v : Semilinear f L M) (w : Semilinear g M N) (z : Semilinear h N P) :
    (v.comp w).comp z = v.comp (w.comp z) := rfl
theorem postcomp_square {K : Action.{u,u,u} O} {C D : Action.{u,u,u} R}
    (v : Semilinear f L M) (w : Semilinear f K M') (a : L ⟶ K) (b : M ⟶ M')
    (i : M ⟶ C) (j : M' ⟶ D) (k : C ⟶ D)
    (hs : b ≫ j = i ≫ k) (hu : v.postcomp b = w.precomp a) :
    (v.postcomp i).postcomp k = (w.postcomp j).precomp a :=
  (congrArg (fun m : M ⟶ D => v.postcomp m) hs).symm.trans
    (congrArg (fun t => t.postcomp j) hu)
end BandScalarSheaf.Semilinear

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    (L : Line O) (f : ScalarMap O R)
theorem pullUnit_naturality {M : Line O} (a : L ⟶ M) :
    (L.pullUnit f).postcomp (L.pullbackMap f a) = (M.pullUnit f).precomp a := by
  apply Semilinear.ext
  exact L.pullbackMap_section f a
end BandLine.Line

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ x : Y, ∃ i, x ∈ U i)
    (f : ScalarMap O R) {d e : LineData O U}
theorem pullbackDataUnit_naturality (a : d ⟶ e) :
    (pullbackDataUnit cover f d).postcomp
      ((lineDescentFunctor (pullback_cover cover f)).map ((pullbackDataFunctor cover f).map a)) =
    (pullbackDataUnit cover f e).precomp ((lineDescentFunctor cover).map a) := by
  exact Semilinear.postcomp_square _ _ _ _ _ _ _
    (pullbackDescentIso_naturality cover f d a)
    (((lineDescentFunctor cover).obj d).pullUnit_naturality f ((lineDescentFunctor cover).map a))

end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.Semilinear
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T}
    {f : ScalarMap O R} {g : ScalarMap R S} {h : ScalarMap S Q}
    {L : Action.{u,u,u} O} {M : Action.{u,u,u} R} {N N' : Action.{u,u,u} S}
    {P P' P'' K : Action.{u,u,u} Q}
theorem triple_paths (u : Semilinear f L M) (v : Semilinear g M N) (w : Semilinear h N P)
    (uv : Semilinear (f.comp g) L N') (w' : Semilinear h N' P')
    (vw : Semilinear (g.comp h) M P'') (uvw : Semilinear ((f.comp g).comp h) L K)
    (a : N ⟶ N') (ah : P ⟶ P') (b : P' ⟶ K) (c : P ⟶ P'') (e : P'' ⟶ K)
    (ha : (u.comp v).postcomp a = uv) (hah : w.postcomp ah = w'.precomp a)
    (hb : (uv.comp w').postcomp b = uvw) (hc : (v.comp w).postcomp c = vw)
    (he : (u.comp vw).postcomp e = uvw) :
    ((u.comp v).comp w).postcomp (ah ≫ b) = ((u.comp v).comp w).postcomp (c ≫ e) := by
  calc
    _ = ((u.comp v).comp (w.postcomp ah)).postcomp b := by rw [← postcomp_assoc, comp_postcomp]
    _ = (((u.comp v).postcomp a).comp w').postcomp b := by rw [hah, postcomp_comp]
    _ = uvw := by rw [ha, hb]
    _ = ((u.comp v).comp w).postcomp (c ≫ e) := by
      rw [← postcomp_assoc, comp_assoc, comp_postcomp, hc, he]
end BandScalarSheaf.Semilinear

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ x : Y, ∃ i, x ∈ U i)
    (f : ScalarMap O R) (g : ScalarMap R S) (h : ScalarMap S Q) (d : LineData O U)
/-- The two comparison paths for three native scalar pullbacks coincide. -/
theorem pullbackData_associativity :
    (pullbackDataFunctor (pullback_cover cover (f.comp g)) h).map ((pullbackDataComp cover f g).hom.app d) ≫
      (pullbackDataComp cover (f.comp g) h).hom.app d =
    (pullbackDataComp (pullback_cover cover f) g h).hom.app (pullbackLineData cover f d) ≫
      (pullbackDataComp cover f (g.comp h)).hom.app d := by
  apply (lineDescentFullyFaithful (pullback_cover (pullback_cover (pullback_cover cover f) g) h)).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  apply Semilinear.DeterminesMaps.postcomp_injective
    (v := pullbackDataTripleUnit cover f g h d) (pullbackDataTripleUnit_determinesMaps cover f g h d)
  rw [pullbackDataTripleUnit_eq, pullbackDataDoubleUnit]
  have hu := Semilinear.triple_paths
    (pullbackDataUnit cover f d)
    (pullbackDataUnit (pullback_cover cover f) g (pullbackLineData cover f d))
    (pullbackDataUnit (pullback_cover (pullback_cover cover f) g) h
      (pullbackLineData (pullback_cover cover f) g (pullbackLineData cover f d)))
    (pullbackDataUnit cover (f.comp g) d)
    (pullbackDataUnit (pullback_cover cover (f.comp g)) h (pullbackLineData cover (f.comp g) d))
    (pullbackDataUnit (pullback_cover cover f) (g.comp h) (pullbackLineData cover f d))
    (pullbackDataUnit cover ((f.comp g).comp h) d)
    _ _ _ _ _
    (pullbackDataComp_unit cover f g d)
    (pullbackDataUnit_naturality (pullback_cover cover (f.comp g)) h ((pullbackDataComp cover f g).hom.app d))
    (pullbackDataComp_unit cover (f.comp g) h d)
    (pullbackDataComp_unit (pullback_cover cover f) g h (pullbackLineData cover f d))
    (pullbackDataComp_unit cover f (g.comp h) d)
  exact hu

end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.Semilinear
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {f : ScalarMap O R} {L M : Action.{u,u,u} O} {N P : Action.{u,u,u} R}
theorem id_comp (v : Semilinear f L N) : (Semilinear.id L).comp v = v := rfl
theorem comp_id (v : Semilinear f L N) : v.comp (Semilinear.id N) = v := rfl
theorem left_unit_paths (u : Semilinear (ScalarMap.id O) L M) (v : Semilinear f M N)
    (w : Semilinear f L P) (a : M ⟶ L) (b c : N ⟶ P)
    (ha : u.postcomp a = Semilinear.id L) (hb : v.postcomp b = w.precomp a)
    (hc : (u.comp v).postcomp c = w) : (u.comp v).postcomp b = (u.comp v).postcomp c := by
  rw [hc, comp_postcomp, hb, ← postcomp_comp, ha, id_comp]
theorem right_unit_paths (u : Semilinear f L N) (v : Semilinear (ScalarMap.id R) N P)
    (a b : P ⟶ N) (ha : v.postcomp a = Semilinear.id N) (hb : (u.comp v).postcomp b = u) :
    (u.comp v).postcomp a = (u.comp v).postcomp b := by
  rw [hb, comp_postcomp, ha, comp_id]
end BandScalarSheaf.Semilinear

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ x : Y, ∃ i, x ∈ U i)
    (f : ScalarMap O R) (d : LineData O U)
theorem pullbackData_left_identity :
    (pullbackDataFunctor cover f).map ((pullbackDataId cover).hom.app d) =
      (pullbackDataComp cover (ScalarMap.id O) f).hom.app d := by
  apply (lineDescentFullyFaithful (pullback_cover cover f)).map_injective
  apply Semilinear.DeterminesMaps.postcomp_injective
    (v := pullbackDataDoubleUnit cover (ScalarMap.id O) f d)
    (pullbackDataDoubleUnit_determinesMaps cover (ScalarMap.id O) f d)
  exact Semilinear.left_unit_paths _ _ _ _ _ _ (pullbackDataId_unit cover d)
    (pullbackDataUnit_naturality cover f ((pullbackDataId cover).hom.app d))
    (pullbackDataComp_unit cover (ScalarMap.id O) f d)
theorem pullbackData_right_identity :
    (pullbackDataId (pullback_cover cover f)).hom.app (pullbackLineData cover f d) =
      (pullbackDataComp cover f (ScalarMap.id R)).hom.app d := by
  apply (lineDescentFullyFaithful (pullback_cover cover f)).map_injective
  apply Semilinear.DeterminesMaps.postcomp_injective
    (v := pullbackDataDoubleUnit cover f (ScalarMap.id R) d)
    (pullbackDataDoubleUnit_determinesMaps cover f (ScalarMap.id R) d)
  exact Semilinear.right_unit_paths _ _ _ _
    (pullbackDataId_unit (pullback_cover cover f) (pullbackLineData cover f d))
    (pullbackDataComp_unit cover f (ScalarMap.id R) d)
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.ScalarMap
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) {U V : Opens X} (h : V ≤ U)
def inclusionBase : TopCat.of V ⟶ TopCat.of U := (Opens.toTopCat X).map (homOfLE h)
theorem inclusionBase_isOpenEmbedding : Topology.IsOpenEmbedding (inclusionBase h) :=
  Opens.isOpenEmbedding_of_le h
theorem inclusion_image_le (W : Opens (TopCat.of U)) :
    V.isOpenEmbedding.functor.obj ((Opens.map (inclusionBase h)).obj W) ≤ U.isOpenEmbedding.functor.obj W := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨(inclusionBase h) y, hy, rfl⟩
def inclusion : ScalarMap (BandScalarSheaf.onOpen U.isOpenEmbedding O) (BandScalarSheaf.onOpen V.isOpenEmbedding O) where
  base := inclusionBase h
  hom := {
    app W := O.1.map (homOfLE (inclusion_image_le h W.unop)).op
    naturality {A B} k := by
      change O.1.map _ ≫ O.1.map _ = O.1.map _ ≫ O.1.map _
      rw [← O.1.map_comp, ← O.1.map_comp]
      rfl }
theorem inclusion_square :
    (ScalarMap.openEmbedding U.isOpenEmbedding O).comp (inclusion O h) =
      ScalarMap.openEmbedding V.isOpenEmbedding O := by
  change ScalarMap.mk V.inclusion' _ = ScalarMap.mk V.inclusion' _
  congr 1
  apply NatTrans.ext
  funext W
  change O.1.map _ ≫ O.1.map _ = O.1.map _
  rw [← O.1.map_comp]
  rfl
theorem inclusion_id (U : Opens X) : inclusion O (le_refl U) = ScalarMap.id (BandScalarSheaf.onOpen U.isOpenEmbedding O) := by
  change ScalarMap.mk (𝟙 (TopCat.of U)) _ = ScalarMap.mk (𝟙 (TopCat.of U)) _
  congr 1
  apply NatTrans.ext
  funext W
  exact O.1.map_id (op (U.isOpenEmbedding.functor.obj W.unop))
theorem inclusion_comp {W : Opens X} (k : W ≤ V) :
    (inclusion O h).comp (inclusion O k) = inclusion O (k.trans h) := by
  change ScalarMap.mk (inclusionBase (k.trans h)) _ = ScalarMap.mk (inclusionBase (k.trans h)) _
  congr 1
  apply NatTrans.ext
  funext T
  change O.1.map _ ≫ O.1.map _ = O.1.map _
  rw [← O.1.map_comp]
  rfl
end BandScalarSheaf.ScalarMap

namespace BandLine.Line
open BandScalarSheaf
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U V : Opens X} (h : V ≤ U)
def restrictionInclusionNatIso :
    onOpenFunctor (O := O) V.isOpenEmbedding ≅
      onOpenFunctor U.isOpenEmbedding ⋙ pullbackFunctor (ScalarMap.inclusion O h) :=
  (Functor.isoWhiskerRight (pullbackIdNatIso (O := O)) (onOpenFunctor V.isOpenEmbedding)).symm ≪≫
    openSquareBaseChangeNatIso U.isOpenEmbedding V.isOpenEmbedding (ScalarMap.id O)
      (ScalarMap.inclusion O h) (ScalarMap.inclusion_square O h)
def restrictionInclusionIso (L : Line O) : L.onOpen V.isOpenEmbedding ≅
    (L.onOpen U.isOpenEmbedding).pullback (ScalarMap.inclusion O h) :=
  (restrictionInclusionNatIso h).app L
end BandLine.Line

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
variable {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i)
def lineRecoveryNatIso (cover : ∀ x : X, ∃ i, x ∈ U i) (i : ι) :
    lineDescentFunctor (O := O) cover ⋙ Line.onOpenFunctor (U i).isOpenEmbedding ≅ localLineFunctor i :=
  NatIso.ofComponents (fun d => d.obj.lineRecovery cover d.property i)
    (fun a => lineRecovery_naturality cover a i)
def refinementLocalNatIso (a : κ) :
    lineDescentFunctor cover ⋙ Line.onOpenFunctor (V a).isOpenEmbedding ≅
      localLineFunctor (r a) ⋙ Line.pullbackFunctor (ScalarMap.inclusion O (hV a)) :=
  Functor.isoWhiskerLeft (lineDescentFunctor cover) (Line.restrictionInclusionNatIso (hV a)) ≪≫
    Functor.isoWhiskerRight (lineRecoveryNatIso cover (r a)) (Line.pullbackFunctor (ScalarMap.inclusion O (hV a)))
def refinementLocalLine (d : LineData O U) (a : κ) : Line (BandScalarSheaf.onOpen (V a).isOpenEmbedding O) :=
  (d.obj.localLine d.property (r a)).pullback (ScalarMap.inclusion O (hV a))
def refinementLocalIso (d : LineData O U) (a : κ) :
    ((lineDescentFunctor cover).obj d).onOpen (V a).isOpenEmbedding ≅ refinementLocalLine V r hV d a :=
  (refinementLocalNatIso V r hV cover a).app d
def refinementData (d : LineData O U) : NativeOpenActionData O V :=
  (ofGlobal ((lineDescentFunctor cover).obj d).action).transport
    (fun a => (refinementLocalLine V r hV d a).action)
    (fun a => Line.actionFunctor.mapIso (refinementLocalIso V r hV cover d a))
theorem refinementData_regular (d : LineData O U) : (refinementData V r hV cover d).IsLocallyRegular :=
  fun a => (refinementLocalLine V r hV d a).locally_free
def refinementLineData (d : LineData O U) : LineData O V :=
  ⟨refinementData V r hV cover d, refinementData_regular V r hV cover d⟩
def refinementDescentIso (coverV : ∀ x : X, ∃ a, x ∈ V a) (d : LineData O U) :
    (lineDescentFunctor cover).obj d ≅ (lineDescentFunctor coverV).obj (refinementLineData V r hV cover d) :=
  globalLineRecovery _ coverV ≪≫
    (ofGlobal ((lineDescentFunctor cover).obj d).action).transportLineIso
      (fun a => (refinementLocalLine V r hV d a).action)
      (fun a => Line.actionFunctor.mapIso (refinementLocalIso V r hV cover d a)) coverV (ofGlobal_regular _)
theorem refinementDescentIso_local (coverV : ∀ x : X, ∃ a, x ∈ V a) (d : LineData O U) (a : κ) :
    (refinementDescentIso V r hV cover coverV d).hom.onOpen (V a).isOpenEmbedding ≫
      ((refinementData V r hV cover d).lineRecovery coverV (refinementData_regular V r hV cover d) a).hom =
    (refinementLocalIso V r hV cover d a).hom :=
  transportGlobalIso_local coverV ((lineDescentFunctor cover).obj d).action
    (fun a => (refinementLocalLine V r hV d a).action)
    (fun a => Line.actionFunctor.mapIso (refinementLocalIso V r hV cover d a)) a

theorem refinementLocalIso_naturality {d e : LineData O U} (a : d ⟶ e) (j : κ) :
    ((lineDescentFunctor cover).map a).onOpen (V j).isOpenEmbedding ≫ (refinementLocalIso V r hV cover e j).hom =
    (refinementLocalIso V r hV cover d j).hom ≫
      (d.obj.localLine d.property (r j)).pullbackMap (ScalarMap.inclusion O (hV j)) (a.hom.localMap (r j)) :=
  (refinementLocalNatIso V r hV cover j).hom.naturality a

def refinementDataMap (coverV : ∀ x : X, ∃ j, x ∈ V j) {d e : LineData O U} (a : d ⟶ e) :
    refinementData V r hV cover d ⟶ refinementData V r hV cover e := by
  unfold refinementData
  exact transportMap (fun j => (refinementLocalLine V r hV d j).action)
    (fun j => (refinementLocalLine V r hV e j).action)
    (fun j => Line.actionFunctor.mapIso (refinementLocalIso V r hV cover d j))
    (fun j => Line.actionFunctor.mapIso (refinementLocalIso V r hV cover e j))
    ((restrictionHomEquiv _ _ coverV) ((lineDescentFunctor cover).map a))
variable (coverV : ∀ x : X, ∃ j, x ∈ V j)
theorem refinementDataMap_local {d e : LineData O U} (a : d ⟶ e) (j : κ) :
    (refinementDataMap V r hV cover coverV a).localMap j =
      (d.obj.localLine d.property (r j)).pullbackMap (ScalarMap.inclusion O (hV j)) (a.hom.localMap (r j)) := by
  change (transportMap _ _ _ _ _).localMap j = _
  rw [transportMap_local, restrictionHomEquiv_local]
  change ((refinementLocalIso V r hV cover d j).inv ≫
    ((lineDescentFunctor cover).map a).onOpen (V j).isOpenEmbedding ≫
    (refinementLocalIso V r hV cover e j).hom :
      refinementLocalLine V r hV d j ⟶ refinementLocalLine V r hV e j) = _
  rw [refinementLocalIso_naturality, Iso.inv_hom_id_assoc]
theorem refinementDataMap_id (d : LineData O U) :
    refinementDataMap V r hV cover coverV (𝟙 d) = 𝟙 (refinementData V r hV cover d) := by
  apply Hom.ext
  intro j
  refine (refinementDataMap_local V r hV cover coverV (𝟙 d) j).trans ?_
  have hd : ((𝟙 d : d ⟶ d).hom.localMap (r j) : d.obj.localLine d.property (r j) ⟶
      d.obj.localLine d.property (r j)) = 𝟙 _ := identity_local d.obj (r j)
  exact (congrArg ((d.obj.localLine d.property (r j)).pullbackMap (ScalarMap.inclusion O (hV j))) hd).trans
    (((d.obj.localLine d.property (r j)).pullbackMap_id (ScalarMap.inclusion O (hV j))).trans
      (identity_local (refinementData V r hV cover d) j).symm)
theorem refinementDataMap_comp {d e c : LineData O U} (a : d ⟶ e) (b : e ⟶ c) :
    refinementDataMap V r hV cover coverV (a ≫ b) =
      refinementDataMap V r hV cover coverV a ≫ refinementDataMap V r hV cover coverV b := by
  apply Hom.ext
  intro j
  refine (refinementDataMap_local V r hV cover coverV (a ≫ b) j).trans ?_
  have hab : ((a ≫ b : d ⟶ c).hom.localMap (r j) : d.obj.localLine d.property (r j) ⟶
      c.obj.localLine c.property (r j)) =
      (a.hom.localMap (r j) : d.obj.localLine d.property (r j) ⟶ e.obj.localLine e.property (r j)) ≫
        b.hom.localMap (r j) := compose_local a.hom b.hom (r j)
  refine (congrArg ((d.obj.localLine d.property (r j)).pullbackMap (ScalarMap.inclusion O (hV j))) hab).trans ?_
  refine ((d.obj.localLine d.property (r j)).pullbackMap_comp (ScalarMap.inclusion O (hV j))
    (M := e.obj.localLine e.property (r j)) (N := c.obj.localLine c.property (r j))
    (a.hom.localMap (r j)) (b.hom.localMap (r j))).trans ?_
  exact (congrArg₂ (fun (f : refinementLocalLine V r hV d j ⟶ refinementLocalLine V r hV e j)
      (g : refinementLocalLine V r hV e j ⟶ refinementLocalLine V r hV c j) => f ≫ g)
      (refinementDataMap_local V r hV cover coverV a j).symm
      (refinementDataMap_local V r hV cover coverV b j).symm).trans
    (compose_local (refinementDataMap V r hV cover coverV a) (refinementDataMap V r hV cover coverV b) j).symm
def refinementFunctor : LineData O U ⥤ LineData O V where
  obj := refinementLineData V r hV cover
  map a := ObjectProperty.homMk (refinementDataMap V r hV cover coverV a)
  map_id d := by
    apply ObjectProperty.hom_ext
    exact refinementDataMap_id V r hV cover coverV d
  map_comp a b := by
    apply ObjectProperty.hom_ext
    exact refinementDataMap_comp V r hV cover coverV a b
theorem refinementDescentIso_naturality {d e : LineData O U} (a : d ⟶ e) :
    (lineDescentFunctor cover).map a ≫ (refinementDescentIso V r hV cover coverV e).hom =
    (refinementDescentIso V r hV cover coverV d).hom ≫
      (lineDescentFunctor coverV).map ((refinementFunctor V r hV cover coverV).map a) :=
  transportGlobalIso_naturality coverV (fun j => (refinementLocalLine V r hV d j).action)
    (fun j => (refinementLocalLine V r hV e j).action)
    (fun j => Line.actionFunctor.mapIso (refinementLocalIso V r hV cover d j))
    (fun j => Line.actionFunctor.mapIso (refinementLocalIso V r hV cover e j))
    ((lineDescentFunctor cover).map a)
def refinementDescentNatIso : lineDescentFunctor (O := O) cover ≅
    refinementFunctor V r hV cover coverV ⋙ lineDescentFunctor coverV :=
  NatIso.ofComponents (refinementDescentIso V r hV cover coverV)
    (fun a => refinementDescentIso_naturality V r hV cover coverV a)
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ a, x ∈ V a)
def refinementFullyFaithful : (refinementFunctor (O := O) V r hV cover coverV).FullyFaithful := by
  letI := (lineDescentFullyFaithful (O := O) coverV).faithful
  exact Functor.FullyFaithful.ofCompFaithful
    ((lineDescentFullyFaithful cover).ofIso (refinementDescentNatIso V r hV cover coverV))
theorem refinementMap_isIso_iff {d e : LineData O U} (a : d ⟶ e) :
    IsIso ((refinementFunctor V r hV cover coverV).map a) ↔ IsIso a := by
  constructor
  · intro h
    exact (refinementFullyFaithful V r hV cover coverV).isIso_of_isIso_map a
  · intro h
    infer_instance
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i)
def refinementId : refinementFunctor (O := O) U id (fun i => le_refl (U i)) cover cover ≅ 𝟭 (LineData O U) :=
  ((lineDescentFullyFaithful cover).whiskeringRight (LineData O U)).preimageIso
    (refinementDescentNatIso U id (fun i => le_refl (U i)) cover cover).symm
variable {κ τ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (coverV : ∀ x : X, ∃ a, x ∈ V a) (W : τ → Opens X) (s : τ → κ)
    (hW : ∀ b, W b ≤ V (s b)) (coverW : ∀ x : X, ∃ b, x ∈ W b)
def refinementComp : refinementFunctor (O := O) V r hV cover coverV ⋙
    refinementFunctor W s hW coverV coverW ≅
      refinementFunctor W (r ∘ s) (fun b => (hW b).trans (hV (s b))) cover coverW :=
  ((lineDescentFullyFaithful coverW).whiskeringRight (LineData O U)).preimageIso
    (Functor.isoWhiskerLeft (refinementFunctor V r hV cover coverV)
      (refinementDescentNatIso W s hW coverV coverW).symm ≪≫
    (refinementDescentNatIso V r hV cover coverV).symm ≪≫
    refinementDescentNatIso W (r ∘ s) (fun b => (hW b).trans (hV (s b))) cover coverW)
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i)
theorem refinementId_descent (d : LineData O U) :
    (lineDescentFunctor cover).map ((refinementId cover).hom.app d) =
      (refinementDescentIso U id (fun i => le_refl (U i)) cover cover d).inv :=
  congrArg (fun a : refinementFunctor U id (fun i => le_refl (U i)) cover cover ⋙
      lineDescentFunctor cover ⟶ lineDescentFunctor cover => a.app d)
    (((lineDescentFullyFaithful (O := O) cover).whiskeringRight (LineData O U)).map_preimage
      (X := refinementFunctor U id (fun i => le_refl (U i)) cover cover)
      (Y := 𝟭 (LineData O U))
      (refinementDescentNatIso U id (fun i => le_refl (U i)) cover cover).inv)
variable {κ τ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (coverV : ∀ x : X, ∃ a, x ∈ V a) (W : τ → Opens X) (s : τ → κ)
    (hW : ∀ b, W b ≤ V (s b)) (coverW : ∀ x : X, ∃ b, x ∈ W b)
theorem refinementComp_descent (d : LineData O U) :
    (lineDescentFunctor coverW).map ((refinementComp cover V r hV coverV W s hW coverW).hom.app d) =
    (refinementDescentIso W s hW coverV coverW (refinementLineData V r hV cover d)).inv ≫
      (refinementDescentIso V r hV cover coverV d).inv ≫
      (refinementDescentIso W (r ∘ s) (fun b => (hW b).trans (hV (s b))) cover coverW d).hom :=
  congrArg (fun a : (refinementFunctor V r hV cover coverV ⋙ refinementFunctor W s hW coverV coverW) ⋙
      lineDescentFunctor coverW ⟶
      refinementFunctor W (r ∘ s) (fun b => (hW b).trans (hV (s b))) cover coverW ⋙
      lineDescentFunctor coverW => a.app d)
    (((lineDescentFullyFaithful (O := O) coverW).whiskeringRight (LineData O U)).map_preimage
      (X := refinementFunctor V r hV cover coverV ⋙ refinementFunctor W s hW coverV coverW)
      (Y := refinementFunctor W (r ∘ s) (fun b => (hW b).trans (hV (s b))) cover coverW)
      (Functor.isoWhiskerLeft (refinementFunctor V r hV cover coverV)
          (refinementDescentNatIso W s hW coverV coverW).symm ≪≫
        (refinementDescentNatIso V r hV cover coverV).symm ≪≫
        refinementDescentNatIso W (r ∘ s) (fun b => (hW b).trans (hV (s b))) cover coverW).hom)
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ a, x ∈ V a)
theorem refinementMap_descent {d e : LineData O U} (a : d ⟶ e) :
    (lineDescentFunctor coverV).map ((refinementFunctor V r hV cover coverV).map a) =
    (refinementDescentIso V r hV cover coverV d).inv ≫
      (lineDescentFunctor cover).map a ≫ (refinementDescentIso V r hV cover coverV e).hom := by
  rw [refinementDescentIso_naturality, Iso.inv_hom_id_assoc]
theorem refinement_left_identity (d : LineData O U) :
    (refinementFunctor V r hV cover coverV).map ((refinementId cover).hom.app d) =
      (refinementComp cover U id (fun i => le_refl (U i)) cover V r hV coverV).hom.app d := by
  apply (lineDescentFullyFaithful coverV).map_injective
  rw [refinementMap_descent, refinementId_descent, refinementComp_descent]
  rfl
theorem refinement_right_identity (d : LineData O U) :
    (refinementId coverV).hom.app (refinementLineData V r hV cover d) =
      (refinementComp cover V r hV coverV V id (fun j => le_refl (V j)) coverV).hom.app d := by
  apply (lineDescentFullyFaithful coverV).map_injective
  rw [refinementId_descent, refinementComp_descent]
  change (refinementDescentIso V id (fun j => le_refl (V j)) coverV coverV
      (refinementLineData V r hV cover d)).inv =
    (refinementDescentIso V id (fun j => le_refl (V j)) coverV coverV
      (refinementLineData V r hV cover d)).inv ≫
    (refinementDescentIso V r hV cover coverV d).inv ≫
    (refinementDescentIso V r hV cover coverV d).hom
  rw [Iso.inv_hom_id, Category.comp_id]
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i)
    {κ τ σ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (coverV : ∀ x : X, ∃ a, x ∈ V a) (W : τ → Opens X) (s : τ → κ)
    (hW : ∀ b, W b ≤ V (s b)) (coverW : ∀ x : X, ∃ b, x ∈ W b)
    (T : σ → Opens X) (t : σ → τ) (hT : ∀ c, T c ≤ W (t c))
    (coverT : ∀ x : X, ∃ c, x ∈ T c)
theorem refinement_associativity (d : LineData O U) :
    (refinementFunctor T t hT coverW coverT).map
      ((refinementComp cover V r hV coverV W s hW coverW).hom.app d) ≫
      (refinementComp cover W (r ∘ s) (fun b => (hW b).trans (hV (s b))) coverW
        T t hT coverT).hom.app d =
    (refinementComp coverV W s hW coverW T t hT coverT).hom.app (refinementLineData V r hV cover d) ≫
      (refinementComp cover V r hV coverV T (s ∘ t) (fun c => (hT c).trans (hW (t c))) coverT).hom.app d := by
  apply (lineDescentFullyFaithful coverT).map_injective
  simp only [Functor.map_comp, refinementMap_descent, refinementComp_descent, Category.assoc]
  dsimp only [Functor.comp_obj, refinementFunctor]
  simp only [Iso.hom_inv_id_assoc]
  rfl
end BandScalarSheaf.NativeOpenActionData



namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ a, x ∈ V a)
def refinementTensorDescent (d e : LineData O U) :
    (lineDescentFunctor coverV).obj (refinementLineData V r hV cover (tensorLineData cover d e)) ≅
    (lineDescentFunctor coverV).obj (tensorLineData coverV
      (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)) :=
  (refinementDescentIso V r hV cover coverV (tensorLineData cover d e)).symm ≪≫
    (tensorDescentIso cover d e).symm ≪≫
    ((lineDescentFunctor cover).obj d).tensorIso ((lineDescentFunctor cover).obj e)
      (refinementDescentIso V r hV cover coverV d) (refinementDescentIso V r hV cover coverV e) ≪≫
    tensorDescentIso coverV (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)
def refinementTensor (d e : LineData O U) :
    refinementLineData V r hV cover (tensorLineData cover d e) ≅
      tensorLineData coverV (refinementLineData V r hV cover d) (refinementLineData V r hV cover e) :=
  (lineDescentFullyFaithful coverV).preimageIso (refinementTensorDescent V r hV cover coverV d e)
theorem refinementTensor_descent (d e : LineData O U) :
    (lineDescentFunctor coverV).map (refinementTensor V r hV cover coverV d e).hom =
      (refinementTensorDescent V r hV cover coverV d e).hom :=
  (lineDescentFullyFaithful coverV).map_preimage _
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i)
variable {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (coverV : ∀ x : X, ∃ a, x ∈ V a)
theorem refinementTensor_naturality {d e d' e' : LineData O U} (a : d ⟶ d') (b : e ⟶ e') :
    (refinementFunctor V r hV cover coverV).map (tensorLineDataMap cover a b) ≫
      (refinementTensor V r hV cover coverV d' e').hom =
    (refinementTensor V r hV cover coverV d e).hom ≫
      tensorLineDataMap coverV ((refinementFunctor V r hV cover coverV).map a)
        ((refinementFunctor V r hV cover coverV).map b) := by
  apply (lineDescentFullyFaithful coverV).map_injective
  simp only [Functor.map_comp, refinementTensor_descent, refinementMap_descent, tensorLineDataMap_descent]
  dsimp only [refinementTensorDescent, Iso.trans_hom, Iso.symm_hom, Line.tensorIso, refinementFunctor]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have ht := Line.tensorMap_conjugate ((lineDescentFunctor cover).map a)
    ((lineDescentFunctor cover).map b)
    (refinementDescentIso V r hV cover coverV d) (refinementDescentIso V r hV cover coverV e)
    (refinementDescentIso V r hV cover coverV d') (refinementDescentIso V r hV cover coverV e')
  simpa only [Category.assoc] using congrArg (fun k =>
    (refinementDescentIso V r hV cover coverV (tensorLineData cover d e)).inv ≫
      (tensorDescentIso cover d e).inv ≫ k ≫
      (tensorDescentIso coverV (refinementLineData V r hV cover d') (refinementLineData V r hV cover e')).hom) ht
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ a, x ∈ V a)
theorem refinementTensor_coherence (d e : LineData O U) :
    (tensorDescentIso cover d e).hom ≫
      (refinementDescentIso V r hV cover coverV (tensorLineData cover d e)).hom ≫
      (lineDescentFunctor coverV).map (refinementTensor V r hV cover coverV d e).hom =
    ((lineDescentFunctor cover).obj d).tensorMap ((lineDescentFunctor cover).obj e)
      (refinementDescentIso V r hV cover coverV d).hom (refinementDescentIso V r hV cover coverV e).hom ≫
      (tensorDescentIso coverV (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)).hom := by
  rw [refinementTensor_descent]
  dsimp only [refinementTensorDescent, Iso.trans_hom, Iso.symm_hom, Line.tensorIso]
  simp only [Iso.hom_inv_id_assoc]
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ a, x ∈ V a)
theorem refinementTensor_pair (d e : LineData O U) (W : Opens X)
    (x : ((lineDescentFunctor cover).obj d).Sections W)
    (y : ((lineDescentFunctor cover).obj e).Sections W) :
    ((tensorDescentIso cover d e).hom ≫
      (refinementDescentIso V r hV cover coverV (tensorLineData cover d e)).hom ≫
      (lineDescentFunctor coverV).map (refinementTensor V r hV cover coverV d e).hom).hom.app (op W)
      (((lineDescentFunctor cover).obj d).tensorPair ((lineDescentFunctor cover).obj e) W x y) =
    (tensorDescentIso coverV (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)).hom.hom.app (op W)
      (((lineDescentFunctor coverV).obj (refinementLineData V r hV cover d)).tensorPair
        ((lineDescentFunctor coverV).obj (refinementLineData V r hV cover e)) W
        ((refinementDescentIso V r hV cover coverV d).hom.hom.app (op W) x)
        ((refinementDescentIso V r hV cover coverV e).hom.hom.app (op W) y)) := by
  rw [refinementTensor_coherence]
  exact congrArg
    ((tensorDescentIso coverV (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)).hom.hom.app (op W))
    (((lineDescentFunctor cover).obj d).tensorMap_pair ((lineDescentFunctor cover).obj e)
      (refinementDescentIso V r hV cover coverV d).hom (refinementDescentIso V r hV cover coverV e).hom W x y)
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ a, x ∈ V a)
def refinementOriginalLineData (d : LineData O U) : LineData O V :=
  ⟨(d.obj.toAmbient.refine V r hV).toNative,
    (d.obj.toAmbient.refine V r hV).toNative_regular
      (d.obj.toAmbient.refine_regular V r hV (d.obj.ambientRegular d.property))⟩
def refinementOriginalDescent (d : LineData O U) :
    (lineDescentFunctor cover).obj d ≅
      (lineDescentFunctor coverV).obj (refinementOriginalLineData V r hV d) :=
  d.obj.toAmbient.refinementNativeLineIso V r hV cover coverV (d.obj.ambientRegular d.property)
def refinementOriginalIso (d : LineData O U) :
    refinementLineData V r hV cover d ≅ refinementOriginalLineData V r hV d :=
  (lineDescentFullyFaithful coverV).preimageIso
    ((refinementDescentIso V r hV cover coverV d).symm ≪≫ refinementOriginalDescent V r hV cover coverV d)
theorem refinementOriginalIso_descent (d : LineData O U) :
    (lineDescentFunctor coverV).map (refinementOriginalIso V r hV cover coverV d).hom =
      (refinementDescentIso V r hV cover coverV d).inv ≫
        (refinementOriginalDescent V r hV cover coverV d).hom :=
  (lineDescentFullyFaithful coverV).map_preimage _
def refinementOriginalLocal (d : LineData O U) (j : κ) :
    LocalHom ((refinementData V r hV cover d).toAmbient.localAction j)
      ((refinementOriginalLineData V r hV d).obj.toAmbient.localAction j) (V j) :=
  (((refinementOriginalIso V r hV cover coverV d).hom).hom.toAmbient).localMap j
theorem refinementOriginal_transition (d : LineData O U) (i j : κ) (W : Opens X)
    (hi : W ≤ V i) (hj : W ≤ V j)
    (s : ((refinementData V r hV cover d).toAmbient.localAction j).Sections W) :
    (refinementOriginalLocal V r hV cover coverV d i).app W hi
      (((refinementData V r hV cover d).transition i j).app W (le_inf hi hj) s) =
    ((d.obj.toAmbient.localAction (r i)).openUnitLocal O (V i)).app W hi
      ((d.obj.transition (r i) (r j)).app W (le_inf (hi.trans (hV i)) (hj.trans (hV j)))
        (((d.obj.toAmbient.localAction (r j)).openUnitLocalInverse O (V j)).app W hj
          ((refinementOriginalLocal V r hV cover coverV d j).app W hj s))) :=
  ((refinementOriginalIso V r hV cover coverV d).hom).hom.compatible i j W hi hj s
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ a, x ∈ V a)
theorem refinementOriginalIso_local (d : LineData O U) (i : κ) :
    (refinementOriginalIso V r hV cover coverV d).hom.hom.localMap i =
    ((refinementData V r hV cover d).recovery i).inv ≫
      ((refinementDescentIso V r hV cover coverV d).inv ≫
        (refinementOriginalDescent V r hV cover coverV d).hom).onOpen (V i).isOpenEmbedding ≫
      ((refinementOriginalLineData V r hV d).obj.recovery i).hom :=
  homEquiv_local _ i
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.ScalarMap
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R) {U V : Opens Y} (h : V ≤ U)
theorem onOpen_inclusion :
    (inclusion O h).comp (f.onOpen V) = (f.onOpen U).comp (inclusion R (f.pre_mono h)) := by
  change ScalarMap.mk (f.onOpenBase V ≫ inclusionBase h) _ =
    ScalarMap.mk (f.onOpenBase V ≫ inclusionBase h) _
  congr 1
  apply NatTrans.ext
  funext W
  change O.1.map _ ≫ f.app _ = f.app _ ≫ R.1.map _
  exact (f.app_source _ _).trans (f.app_target _ _).symm
end BandScalarSheaf.ScalarMap
namespace BandScalarSheaf.Semilinear
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {f : ScalarMap O R} {L M : Action.{u,u,u} O} {A B C D E : Action.{u,u,u} R}
theorem precomp_postcomp_square (u : Semilinear f L A) (v : Semilinear f M B)
    (a : L ⟶ M) (b : A ⟶ B) (i : A ⟶ C) (j : B ⟶ D) (k : D ⟶ E) (l : C ⟶ E)
    (hu : u.postcomp b = v.precomp a) (hs : b ≫ j ≫ k = i ≫ l) :
    ((v.postcomp j).precomp a).postcomp k = (u.postcomp i).postcomp l :=
  (congrArg (fun w => w.postcomp (j ≫ k)) hu).symm.trans
    (congrArg (fun m => u.postcomp m) hs)
end BandScalarSheaf.Semilinear

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
def refinementPullbackLocal (d : LineData O U) (j : κ) :
    ((d.obj.localLine d.property (r j)).pullback (ScalarMap.inclusion O (hV j))).pullback (f.onOpen (V j)) ≅
    ((d.obj.localLine d.property (r j)).pullback (f.onOpen (U (r j)))).pullback
      (ScalarMap.inclusion R (f.pre_mono (hV j))) :=
  (d.obj.localLine d.property (r j)).pullbackComp (ScalarMap.inclusion O (hV j)) (f.onOpen (V j)) ≪≫
    eqToIso (congrArg (fun q => (d.obj.localLine d.property (r j)).pullback q) (f.onOpen_inclusion (hV j))) ≪≫
    ((d.obj.localLine d.property (r j)).pullbackComp (f.onOpen (U (r j)))
      (ScalarMap.inclusion R (f.pre_mono (hV j)))).symm
def refinementPullbackDescent (d : LineData O U) :
    (lineDescentFunctor (pullback_cover coverV f)).obj
      (pullbackLineData coverV f (refinementLineData V r hV cover d)) ≅
    (lineDescentFunctor (pullback_cover coverV f)).obj
      (refinementLineData (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullbackLineData cover f d)) :=
  (pullbackDescentIso coverV f (refinementLineData V r hV cover d)).symm ≪≫
    (Line.pullbackFunctor f).mapIso (refinementDescentIso V r hV cover coverV d).symm ≪≫
    pullbackDescentIso cover f d ≪≫
    refinementDescentIso (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
      (pullback_cover cover f) (pullback_cover coverV f) (pullbackLineData cover f d)
def refinementPullback (d : LineData O U) :
    pullbackLineData coverV f (refinementLineData V r hV cover d) ≅
      refinementLineData (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullbackLineData cover f d) :=
  (lineDescentFullyFaithful (pullback_cover coverV f)).preimageIso
    (refinementPullbackDescent f V r hV cover coverV d)
theorem refinementPullback_descent (d : LineData O U) :
    (lineDescentFunctor (pullback_cover coverV f)).map (refinementPullback f V r hV cover coverV d).hom =
      (refinementPullbackDescent f V r hV cover coverV d).hom :=
  (lineDescentFullyFaithful (pullback_cover coverV f)).map_preimage _
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
def refinementPullbackNatIso :
    refinementFunctor V r hV cover coverV ⋙ pullbackDataFunctor coverV f ≅
      pullbackDataFunctor cover f ⋙ refinementFunctor (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f) :=
  ((lineDescentFullyFaithful (pullback_cover coverV f)).whiskeringRight (LineData O U)).preimageIso
    (Functor.isoWhiskerLeft (refinementFunctor V r hV cover coverV) (pullbackDescentNatIso coverV f).symm ≪≫
      Functor.isoWhiskerRight (refinementDescentNatIso V r hV cover coverV).symm (Line.pullbackFunctor f) ≪≫
      pullbackDescentNatIso cover f ≪≫
      Functor.isoWhiskerLeft (pullbackDataFunctor cover f)
        (refinementDescentNatIso (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
          (pullback_cover cover f) (pullback_cover coverV f)))
theorem refinementPullbackNatIso_app (d : LineData O U) :
    (refinementPullbackNatIso f V r hV cover coverV).app d = refinementPullback f V r hV cover coverV d := by
  apply Iso.ext
  rfl
theorem refinementPullback_naturality {d e : LineData O U} (a : d ⟶ e) :
    (pullbackDataFunctor coverV f).map ((refinementFunctor V r hV cover coverV).map a) ≫
      (refinementPullback f V r hV cover coverV e).hom =
    (refinementPullback f V r hV cover coverV d).hom ≫
      (refinementFunctor (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f)).map ((pullbackDataFunctor cover f).map a) :=
  (refinementPullbackNatIso f V r hV cover coverV).hom.naturality a
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
theorem refinementPullback_coherence (d : LineData O U) :
    (Line.pullbackFunctor f).map (refinementDescentIso V r hV cover coverV d).hom ≫
      (pullbackDescentIso coverV f (refinementLineData V r hV cover d)).hom ≫
      (lineDescentFunctor (pullback_cover coverV f)).map (refinementPullback f V r hV cover coverV d).hom =
    (pullbackDescentIso cover f d).hom ≫
      (refinementDescentIso (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f) (pullbackLineData cover f d)).hom := by
  rw [refinementPullback_descent]
  dsimp only [refinementPullbackDescent, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id, (Line.pullbackFunctor f).map_id, Category.id_comp]
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
theorem refinementPullback_unit (d : LineData O U) :
    ((pullbackDataUnit coverV f (refinementLineData V r hV cover d)).precomp
      (refinementDescentIso V r hV cover coverV d).hom).postcomp
      ((lineDescentFunctor (pullback_cover coverV f)).map (refinementPullback f V r hV cover coverV d).hom) =
    (pullbackDataUnit cover f d).postcomp
      (refinementDescentIso (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f) (pullbackLineData cover f d)).hom :=
  Semilinear.precomp_postcomp_square _ _ _ _ _ _ _ _
    (((lineDescentFunctor cover).obj d).pullUnit_naturality f
      (refinementDescentIso V r hV cover coverV d).hom)
    (refinementPullback_coherence f V r hV cover coverV d)
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
theorem refinementPullback_section (d : LineData O U) (W : Opens Y)
    (s : ((lineDescentFunctor cover).obj d).Sections W) :
    (((pullbackDataUnit coverV f (refinementLineData V r hV cover d)).precomp
      (refinementDescentIso V r hV cover coverV d).hom).postcomp
      ((lineDescentFunctor (pullback_cover coverV f)).map
        (refinementPullback f V r hV cover coverV d).hom)).app W s =
    ((pullbackDataUnit cover f d).postcomp
      (refinementDescentIso (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f) (pullbackLineData cover f d)).hom).app W s :=
  congrArg (fun q => q.app W s) (refinementPullback_unit f V r hV cover coverV d)
end BandScalarSheaf.NativeOpenActionData

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    (L : Line O) (f : ScalarMap O R)
theorem pullbackSection_frame {W : Opens Y} {s : L.Sections W} (hs : L.IsFrameSection s) :
    (L.pullback f).IsFrameSection (L.pullbackSection f W s) := by
  have hlocal (x : f.pre W) := L.pullbackSection_frame_local f hs x.val x.property
  choose V hV hx hv using hlocal
  apply (L.pullback f).isFrameSection_of_cover _ V hV
  · intro x hxW
    exact Opens.mem_iSup.mpr ⟨⟨x, hxW⟩, hx ⟨x, hxW⟩⟩
  · exact hv

theorem pre_frameLocus_le (s : L.Sections ⊤) :
    f.pre (L.frameLocus s) ≤ (L.pullback f).frameLocus (L.pullbackSection f ⊤ s) := by
  apply ((L.pullback f).le_frameLocus_iff _ _).mpr
  have hs := L.pullbackSection_frame f (L.frameLocus_isFrameSection s)
  have he := (L.pullUnit f).naturality (show L.frameLocus s ≤ ⊤ from le_top) s
  change (L.pullback f).action.restrict _ (L.pullbackSection f ⊤ s) =
    L.pullbackSection f (L.frameLocus s) (L.action.restrict le_top s) at he
  rw [he]
  exact hs
end BandLine.Line

namespace BandLine.Cocycle
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (d : Cocycle O U) (f : ScalarMap O R)
    (cover : ∀ y : Y, ∃ i, y ∈ U i)
def pullbackFrame (i : ι) : Frame ((d.line cover).pullback f).action (f.pre (U i)) :=
  ((d.pullback f).frame i).mapIso (Line.actionFunctor.mapIso (d.pullbackPresentation f cover).symm)
theorem pullbackFrame_section (i : ι) (W : Opens Y) (hi : W ≤ U i) (s : d.Carrier W) :
    ((d.pullbackFrame f cover i).equiv (f.pre W) (f.pre_mono hi)).symm
      ((d.line cover).pullbackSection f W s) = f.app le_rfl (d.coordinate i W hi s) := by
  change (d.pullback f).coordinate i (f.pre W) (f.pre_mono hi)
    ((d.pullbackPresentation f cover).hom.hom.app (op (f.pre W))
      ((d.line cover).pullbackSection f W s)) = _
  rw [d.pullbackPresentation_section, d.coordinate_pullSection]
theorem pullbackFrame_restrict_section (i : ι) (W : Opens Y) (hi : W ≤ U i)
    (s : d.Carrier W) (V : Opens X) (hV : V ≤ f.pre W) :
    ((d.pullbackFrame f cover i).equiv V (hV.trans (f.pre_mono hi))).symm
      (((d.line cover).pullback f).action.restrict hV
        ((d.line cover).pullbackSection f W s)) =
      f.app hV (d.coordinate i W hi s) := by
  rw [(d.pullbackFrame f cover i).symm_naturality hV (f.pre_mono hi), d.pullbackFrame_section]
  exact f.app_target_apply le_rfl hV _

theorem pullbackFrame_global_section (i : ι) (s : d.Carrier ⊤)
    (V : Opens X) (hV : V ≤ f.pre (U i)) :
    ((d.pullbackFrame f cover i).equiv V hV).symm
      (((d.line cover).pullback f).action.restrict (hV.trans (f.pre_mono le_top))
        ((d.line cover).pullbackSection f ⊤ s)) =
      f.app hV (d.coordinate i (U i) le_rfl (d.restrict le_top s)) := by
  rw [← ((d.line cover).pullback f).action.restrict_restrict hV (f.pre_mono le_top)]
  change ((d.pullbackFrame f cover i).equiv V hV).symm
    (((d.line cover).pullback f).action.restrict hV
      (((d.line cover).pullback f).action.restrict (f.pre_mono le_top)
        (((d.line cover).pullUnit f).app ⊤ s))) = _
  rw [((d.line cover).pullUnit f).naturality (show U i ≤ ⊤ from le_top)]
  exact d.pullbackFrame_restrict_section f cover i (U i) le_rfl _ V hV
end BandLine.Cocycle

namespace BandSpace
variable {X Y : Space.{u}} (g : X ⟶ Y) {V : Opens X.toMonoid} {U : Opens Y.toMonoid}
    (h : V ≤ (ScalarMap.ofSpaceMap g).pre U)
    (k : openRestrict X V ⟶ openRestrict Y U)
    (hk : openInclusion X V ≫ g = k ≫ openInclusion Y U)
include hk in
theorem openSections_map_square (a : Y.enrichment.obj U) :
    (openSectionsIso X V).hom ((ScalarMap.ofSpaceMap g).app h a) =
      k.toMap.app ⊤ ((openSectionsIso Y U).hom a) := by
  have he := congrArg (fun m => (toBand.map m).hom) hk
  simp only [Functor.map_comp] at he
  have e := AlgebraicGeometry.PresheafedSpace.congr_app he (op U)
  let W := V.isOpenEmbedding.functor.obj ⊤
  have hW : W ≤ V.isOpenEmbedding.functor.obj
      ((Opens.map ((toBand.map (openInclusion X V)).hom.base ≫
        (toBand.map g).hom.base)).obj U) := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, h x.property, rfl⟩
  have e' := congrArg (fun m => m ≫ X.enrichment.presheaf.map (homOfLE hW).op) e
  change ((g.toMap.app U ≫ X.enrichment.presheaf.map _) ≫ X.enrichment.presheaf.map _) =
    (((Y.enrichment.presheaf.map _ ≫ k.toMap.app _) ≫ X.enrichment.presheaf.map _) ≫
      X.enrichment.presheaf.map _) at e'
  simp only [Category.assoc, ← X.enrichment.presheaf.map_comp] at e'
  have ht : (⊤ : Opens U) ≤ (Opens.map U.inclusion').obj U := by
    intro x _; exact x.property
  have hn := k.toMap.toBand.hom.c.naturality (homOfLE ht).op
  change Y.enrichment.presheaf.map _ ≫ k.toMap.app ⊤ =
    k.toMap.app ((Opens.map U.inclusion').obj U) ≫ X.enrichment.presheaf.map _ at hn
  have en := congrArg (fun m => Y.enrichment.presheaf.map
    (homOfLE (show U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj U) ≤ U from by
      rintro _ ⟨x, hx, rfl⟩; exact hx)).op ≫ m) hn
  simp only [← Category.assoc, ← Y.enrichment.presheaf.map_comp] at en
  have ef : (ScalarMap.ofSpaceMap g).app h ≫ (openSectionsIso X V).hom =
      (openSectionsIso Y U).hom ≫ k.toMap.app ⊤ := by
    change (g.toMap.app U ≫ X.enrichment.presheaf.map _) ≫ X.enrichment.presheaf.map _ = _
    rw [Category.assoc, ← X.enrichment.presheaf.map_comp]
    convert e'.trans en.symm using 1 <;> congr 2
  exact congrArg (fun m => m a) ef
end BandSpace

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    (L : Line O) (f : ScalarMap O R) {ι : Type u} (U : ι → Opens Y)
    (frames : ∀ i, Frame L.action (U i)) (cover : ∀ y : Y, ∃ i, y ∈ U i)
def pullbackFrameOnCover (i : ι) : Frame (L.pullback f).action (f.pre (U i)) :=
  (((L.frameCocycle U frames).pullback f).frame i).mapIso
    (Line.actionFunctor.mapIso (L.pullbackFramePresentation f U frames cover).symm)

theorem pullbackFrameOnCover_section (i : ι) (W : Opens Y) (hi : W ≤ U i) (s : L.Sections W) :
    ((L.pullbackFrameOnCover f U frames cover i).equiv (f.pre W) (f.pre_mono hi)).symm
      (L.pullbackSection f W s) = f.app le_rfl (((frames i).equiv W hi).symm s) := by
  change ((L.frameCocycle U frames).pullback f).coordinate i (f.pre W) (f.pre_mono hi)
    ((L.pullbackFramePresentation f U frames cover).hom.hom.app (op (f.pre W))
      (L.pullbackSection f W s)) = _
  rw [pullbackFramePresentation_section, Cocycle.coordinate_pullSection, frameCoordinates_coordinate]
theorem pullbackFrameOnCover_restrict_section (i : ι) (W : Opens Y) (hi : W ≤ U i)
    (s : L.Sections W) (V : Opens X) (hV : V ≤ f.pre W) :
    ((L.pullbackFrameOnCover f U frames cover i).equiv V (hV.trans (f.pre_mono hi))).symm
      ((L.pullback f).action.restrict hV (L.pullbackSection f W s)) =
      f.app hV (((frames i).equiv W hi).symm s) := by
  rw [(L.pullbackFrameOnCover f U frames cover i).symm_naturality hV (f.pre_mono hi),
    pullbackFrameOnCover_section]
  exact f.app_target_apply le_rfl hV _

theorem pullbackFrameOnCover_global_section (i : ι) (s : L.Sections ⊤)
    (V : Opens X) (hV : V ≤ f.pre (U i)) :
    ((L.pullbackFrameOnCover f U frames cover i).equiv V hV).symm
      ((L.pullback f).action.restrict (hV.trans (f.pre_mono le_top))
        (L.pullbackSection f ⊤ s)) =
      f.app hV (((frames i).equiv (U i) le_rfl).symm (L.action.restrict le_top s)) := by
  rw [← (L.pullback f).action.restrict_restrict hV (f.pre_mono le_top)]
  change ((L.pullbackFrameOnCover f U frames cover i).equiv V hV).symm
    ((L.pullback f).action.restrict hV
      ((L.pullback f).action.restrict (f.pre_mono le_top) ((L.pullUnit f).app ⊤ s))) = _
  rw [(L.pullUnit f).naturality (show U i ≤ ⊤ from le_top)]
  exact L.pullbackFrameOnCover_restrict_section f U frames cover i (U i) le_rfl _ V hV
end BandLine.Line

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
def pullbackDualEvaluation (L : Line O) (f : ScalarMap O R) :
    (L.pullback f).tensor (L.dual.pullback f) ≅ Line.free R :=
  (L.pullbackTensor L.dual f).symm ≪≫ (L.tensor L.dual).pullbackIso f L.dualEvaluation ≪≫ pullbackFree f

def pullbackDual (L : Line O) (f : ScalarMap O R) :
    L.dual.pullback f ≅ (L.pullback f).dual :=
  inverseComparisonToDual (L.pullback f) (L.dual.pullback f) (L.pullbackDualEvaluation f)
end BandLine.Line

namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
theorem pullbackDual_evaluation (L : Line O) (f : ScalarMap O R) :
    (L.pullback f).tensorMap (L.dual.pullback f) (𝟙 _) (L.pullbackDual f).hom ≫
      (L.pullback f).dualEvaluation.hom = (L.pullbackDualEvaluation f).hom :=
  inverseComparisonToDual_evaluation _ _ _

theorem pullbackTensor_inv_pair (L M : Line O) (f : ScalarMap O R)
    (W : Opens Y) (s : L.Sections W) (t : M.Sections W) :
    (L.pullbackTensor M f).inv.hom.app (op (f.pre W))
      ((L.pullback f).tensorPair (M.pullback f) (f.pre W)
        (L.pullbackSection f W s) (M.pullbackSection f W t)) =
      (L.tensor M).pullbackSection f W (L.tensorPair M W s t) := by
  have he := congrArg ((L.pullbackTensor M f).inv.hom.app (op (f.pre W)))
    (L.pullbackTensor_pair M f W s t)
  have hi := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Action.Hom.hom (L.pullbackTensor M f).hom_inv_id) (op (f.pre W)))
    ((L.tensor M).pullbackSection f W (L.tensorPair M W s t))
  exact he.symm.trans hi

theorem pullbackDualEvaluation_pair (L : Line O) (f : ScalarMap O R)
    (W : Opens Y) (s : L.Sections W) (t : L.dual.Sections W) :
    (L.pullbackDualEvaluation f).hom.hom.app (op (f.pre W))
      ((L.pullback f).tensorPair (L.dual.pullback f) (f.pre W)
        (L.pullbackSection f W s) (L.dual.pullbackSection f W t)) =
      f.app le_rfl (L.dualEvaluation.hom.hom.app (op W) (L.tensorPair L.dual W s t)) := by
  change (pullbackFree f).hom.hom.app _
    (((L.tensor L.dual).pullbackMap f L.dualEvaluation.hom).hom.app _
      ((L.pullbackTensor L.dual f).inv.hom.app _ _)) = _
  rw [pullbackTensor_inv_pair, pullbackMap_section, pullbackFree_section]
theorem pullbackDual_section_evaluation (L : Line O) (f : ScalarMap O R)
    (W : Opens Y) (s : L.Sections W) (t : L.dual.Sections W) :
    (L.pullback f).dualEvaluation.hom.hom.app (op (f.pre W))
      ((L.pullback f).tensorPair (L.pullback f).dual (f.pre W)
        (L.pullbackSection f W s)
        ((L.pullbackDual f).hom.hom.app (op (f.pre W)) (L.dual.pullbackSection f W t))) =
      f.app le_rfl (L.dualEvaluation.hom.hom.app (op W) (L.tensorPair L.dual W s t)) := by
  have he := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Action.Hom.hom (pullbackDual_evaluation L f)) (op (f.pre W)))
    ((L.pullback f).tensorPair (L.dual.pullback f) (f.pre W)
      (L.pullbackSection f W s) (L.dual.pullbackSection f W t))
  change (L.pullback f).dualEvaluation.hom.hom.app _
    (((L.pullback f).tensorMap (L.dual.pullback f) (𝟙 _) (L.pullbackDual f).hom).hom.app _ _) = _ at he
  rw [tensorMap_pair, pullbackDualEvaluation_pair] at he
  exact he
theorem pullbackDual_naturality {L M : Line O} (f : ScalarMap O R) (a : L ⟶ M) :
    M.dual.pullbackMap f (dualMap a) ≫ (L.pullbackDual f).hom =
      (M.pullbackDual f).hom ≫ dualMap (L.pullbackMap f a) := by
  apply (L.pullback f).dual_hom_ext (M.dual.pullback f)
  apply (cancel_epi (L.pullbackTensor M.dual f).hom).mp
  apply L.pullbackTensor_hom_ext M.dual f
  intro W s t
  change (L.pullback f).dualEvaluation.hom.hom.app _
    (((L.pullback f).tensorMap (M.dual.pullback f) (𝟙 _)
      (M.dual.pullbackMap f (dualMap a) ≫ (L.pullbackDual f).hom)).hom.app _
      ((L.pullbackTensor M.dual f).hom.hom.app _ _)) =
    (L.pullback f).dualEvaluation.hom.hom.app _
    (((L.pullback f).tensorMap (M.dual.pullback f) (𝟙 _)
      ((M.pullbackDual f).hom ≫ dualMap (L.pullbackMap f a))).hom.app _
      ((L.pullbackTensor M.dual f).hom.hom.app _ _))
  rw [pullbackTensor_pair, tensorMap_pair, tensorMap_pair]
  change (L.pullback f).dualEvaluation.hom.hom.app _
    ((L.pullback f).tensorPair (L.pullback f).dual _ (L.pullbackSection f W s)
      ((L.pullbackDual f).hom.hom.app _
        ((M.dual.pullbackMap f (dualMap a)).hom.app _ (M.dual.pullbackSection f W t)))) =
    (L.pullback f).dualEvaluation.hom.hom.app _
    ((L.pullback f).tensorPair (L.pullback f).dual _ (L.pullbackSection f W s)
      ((dualMap (L.pullbackMap f a)).hom.app _
        ((M.pullbackDual f).hom.hom.app _ (M.dual.pullbackSection f W t))))
  rw [pullbackMap_section, pullbackDual_section_evaluation, dualEvaluation_map_pair (L.pullbackMap f a),
    pullbackMap_section, pullbackDual_section_evaluation]
  exact congrArg (f.app le_rfl) (dualEvaluation_map_pair a W s t)
theorem pullbackDual_identity (L : Line O) :
    (L.pullbackDual (ScalarMap.id O)).hom =
      L.dual.pullbackId.hom ≫ dualMap L.pullbackId.hom := by
  apply (L.pullback (ScalarMap.id O)).dual_hom_ext (L.dual.pullback (ScalarMap.id O))
  rw [pullbackDual_evaluation]
  apply (cancel_epi (L.pullbackTensor L.dual (ScalarMap.id O)).hom).mp
  change (L.pullbackTensor L.dual (ScalarMap.id O)).hom ≫
    ((L.pullbackTensor L.dual (ScalarMap.id O)).inv ≫
      (L.tensor L.dual).pullbackMap (ScalarMap.id O) L.dualEvaluation.hom ≫
        (pullbackFree (ScalarMap.id O)).hom) = _
  rw [← Category.assoc, (L.pullbackTensor L.dual (ScalarMap.id O)).hom_inv_id, Category.id_comp,
    pullbackFree_identity, pullbackId_naturality]
  have ht := (L.pullback (ScalarMap.id O)).tensorMap_comp (L.dual.pullback (ScalarMap.id O))
    (𝟙 _) L.dual.pullbackId.hom (𝟙 _) (dualMap L.pullbackId.hom)
  simp only [Category.id_comp] at ht
  rw [ht, Category.assoc, dualEvaluation_naturality L.pullbackId.hom]
  rw [← Category.assoc
    ((L.pullback (ScalarMap.id O)).tensorMap (L.dual.pullback (ScalarMap.id O)) (𝟙 _) L.dual.pullbackId.hom)
    ((L.pullback (ScalarMap.id O)).tensorMap L.dual L.pullbackId.hom (𝟙 _)) L.dualEvaluation.hom,
    ← tensorMap_comp]
  simp only [Category.id_comp, Category.comp_id]
  rw [← Category.assoc, pullbackTensor_identity]

theorem pullbackDual_twice_hom_ext (L : Line O) (f : ScalarMap O R)
    {Z : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z} (g : ScalarMap R S)
    {a b : (L.dual.pullback f).pullback g ⟶ ((L.pullback f).pullback g).dual}
    (h : ∀ W s t,
      ((L.pullback f).pullback g).dualEvaluation.hom.hom.app (op ((f.comp g).pre W))
        (((L.pullback f).pullback g).tensorPair _ _
          ((L.pullback f).pullbackSection g (f.pre W) (L.pullbackSection f W s))
          (a.hom.app _ ((L.dual.pullback f).pullbackSection g (f.pre W) (L.dual.pullbackSection f W t)))) =
      ((L.pullback f).pullback g).dualEvaluation.hom.hom.app (op ((f.comp g).pre W))
        (((L.pullback f).pullback g).tensorPair _ _
          ((L.pullback f).pullbackSection g (f.pre W) (L.pullbackSection f W s))
          (b.hom.app _ ((L.dual.pullback f).pullbackSection g (f.pre W) (L.dual.pullbackSection f W t))))) : a = b := by
  apply ((L.pullback f).pullback g).dual_hom_ext ((L.dual.pullback f).pullback g)
  apply (cancel_epi ((L.pullback f).pullbackTensor (L.dual.pullback f) g).hom).mp
  apply (cancel_epi (((L.tensor L.dual).pullback f).pullbackIso g (L.pullbackTensor L.dual f)).hom).mp
  apply L.pullbackTwiceTensor_hom_ext L.dual f g
  intro W s t
  change ((L.pullback f).pullback g).dualEvaluation.hom.hom.app _
    ((((L.pullback f).pullback g).tensorMap _ (𝟙 _) a).hom.app _
      (((L.pullback f).pullbackTensor (L.dual.pullback f) g).hom.hom.app _
        ((((L.tensor L.dual).pullback f).pullbackMap g (L.pullbackTensor L.dual f).hom).hom.app _ _))) =
    ((L.pullback f).pullback g).dualEvaluation.hom.hom.app _
    ((((L.pullback f).pullback g).tensorMap _ (𝟙 _) b).hom.app _
      (((L.pullback f).pullbackTensor (L.dual.pullback f) g).hom.hom.app _
        ((((L.tensor L.dual).pullback f).pullbackMap g (L.pullbackTensor L.dual f).hom).hom.app _ _)))
  rw [pullbackMap_section, pullbackTensor_pair, pullbackTensor_pair, tensorMap_pair, tensorMap_pair]
  exact h W s t
theorem pullbackDual_composition (L : Line O) (f : ScalarMap O R)
    {Z : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z} (g : ScalarMap R S) :
    (L.dual.pullbackComp f g).hom ≫ (L.pullbackDual (f.comp g)).hom ≫
      dualMap (L.pullbackComp f g).hom =
    (L.dual.pullback f).pullbackMap g (L.pullbackDual f).hom ≫
      ((L.pullback f).pullbackDual g).hom := by
  apply L.pullbackDual_twice_hom_ext f g
  intro W s t
  have hleft := dualEvaluation_map_pair (L.pullbackComp f g).hom (g.pre (f.pre W))
    ((L.pullback f).pullbackSection g (f.pre W) (L.pullbackSection f W s))
    ((L.pullbackDual (f.comp g)).hom.hom.app (op (g.pre (f.pre W)))
      ((L.dual.pullbackComp f g).hom.hom.app (op (g.pre (f.pre W)))
        ((L.dual.pullback f).pullbackSection g (f.pre W) (L.dual.pullbackSection f W t))))
  have hc := congrArg₂ (fun x y => (L.pullback (f.comp g)).dualEvaluation.hom.hom.app
      (op ((f.comp g).pre W)) ((L.pullback (f.comp g)).tensorPair _ _ x
        ((L.pullbackDual (f.comp g)).hom.hom.app (op ((f.comp g).pre W)) y)))
    (L.pullbackCompMap_section f g W s) (L.dual.pullbackCompMap_section f g W t)
  have hr := congrArg (fun y => ((L.pullback f).pullback g).dualEvaluation.hom.hom.app
      (op (g.pre (f.pre W))) (((L.pullback f).pullback g).tensorPair _ _
        ((L.pullback f).pullbackSection g (f.pre W) (L.pullbackSection f W s))
        (((L.pullback f).pullbackDual g).hom.hom.app (op (g.pre (f.pre W))) y)))
    ((L.dual.pullback f).pullbackMap_section g (L.pullbackDual f).hom (f.pre W)
      (L.dual.pullbackSection f W t))
  exact (hleft.trans (hc.trans (pullbackDual_section_evaluation L (f.comp g) W s t))).trans
    ((f.comp_app g W _).trans
      (hr.trans ((pullbackDual_section_evaluation (L.pullback f) g (f.pre W)
        (L.pullbackSection f W s)
        ((L.pullbackDual f).hom.hom.app (op (f.pre W)) (L.dual.pullbackSection f W t))).trans
          (congrArg (g.app le_rfl) (pullbackDual_section_evaluation L f W s t)))).symm)
end BandLine.Line
