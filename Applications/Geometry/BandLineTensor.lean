import Applications.Geometry.BandLineDescent

/-! # Tensor products of locally regular scalar lines

Tensor transition units are products of the two line transitions. Pairings
are separately pointed and scalar-equivariant natural maps into arbitrary
pointed scalar-action sheaves.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TopologicalSpace Opposite
open Applications.Matroid.Coefficients BandScalarSheaf
universe u v w

namespace BandScalarSheaf
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{v} X}

/-- The target of the balanced universal property need not be a line and has
no additive or null structure unless explicitly supplied separately. -/
structure Pairing (L M N : Action.{u,v,w} O) where
  app (U : Opens X) : L.Sections U → M.Sections U → N.Sections U
  naturality {U V : Opens X} (h : U ≤ V) (x) (y) :
    N.restrict h (app V x y) = app U (L.restrict h x) (M.restrict h y)
  zero_left (U) (y) : app U (L.zero U) y = N.zero U
  zero_right (U) (x) : app U x (M.zero U) = N.zero U
  smul_left (U) (a) (x) (y) : app U (L.smul U a x) y = N.smul U a (app U x y)
  smul_right (U) (a) (x) (y) : app U x (M.smul U a y) = N.smul U a (app U x y)

namespace Pairing
variable {L M N : Action.{u,v,w} O}

theorem balanced (b : Pairing L M N) (U : Opens X) (a) (x) (y) :
    b.app U (L.smul U a x) y = b.app U x (M.smul U a y) := by
  rw [b.smul_left, b.smul_right]

@[ext] theorem ext {b c : Pairing L M N} (h : ∀ U x y, b.app U x y = c.app U x y) : b = c := by
  have hh : b.app = c.app := by funext U x y; exact h U x y
  cases b
  cases c
  cases hh
  rfl

def precomp {L' M' : Action.{u,v,w} O} (b : Pairing L M N) (f : L' ⟶ L) (g : M' ⟶ M) :
    Pairing L' M' N where
  app U x y := b.app U (f.hom.app (op U) x) (g.hom.app (op U) y)
  naturality h x y := by rw [b.naturality, ← f.naturality, ← g.naturality]
  zero_left U y := by rw [f.map_zero, b.zero_left]
  zero_right U x := by rw [g.map_zero, b.zero_right]
  smul_left U a x y := by rw [f.map_smul, b.smul_left]
  smul_right U a x y := by rw [g.map_smul, b.smul_right]

def postcomp {N' : Action.{u,v,w} O} (b : Pairing L M N) (f : N ⟶ N') : Pairing L M N' where
  app U x y := f.hom.app (op U) (b.app U x y)
  naturality h x y := by rw [← f.naturality, b.naturality]
  zero_left U y := by rw [b.zero_left, f.map_zero]
  zero_right U x := by rw [b.zero_right, f.map_zero]
  smul_left U a x y := by rw [b.smul_left, f.map_smul]
  smul_right U a x y := by rw [b.smul_right, f.map_smul]

def flip (b : Pairing L M N) : Pairing M L N where
  app U y x := b.app U x y
  naturality h y x := b.naturality h x y
  zero_left U x := b.zero_right U x
  zero_right U y := b.zero_left U y
  smul_left U a y x := b.smul_right U a x y
  smul_right U a y x := b.smul_left U a x y

/-- Transporting the inputs along scalar isomorphisms preserves exactly the
pairings into an arbitrary action sheaf. -/
def precompEquiv {L' M' : Action.{u,v,w} O} (f : L' ≅ L) (g : M' ≅ M) :
    Pairing L M N ≃ Pairing L' M' N where
  toFun b := b.precomp f.hom g.hom
  invFun b := b.precomp f.inv g.inv
  left_inv b := by
    apply ext
    intro U x y
    have hf := congrArg (fun k : L ⟶ L => k.hom.app (op U) x) f.inv_hom_id
    have hg := congrArg (fun k : M ⟶ M => k.hom.app (op U) y) g.inv_hom_id
    change f.hom.hom.app (op U) (f.inv.hom.app (op U) x) = x at hf
    change g.hom.hom.app (op U) (g.inv.hom.app (op U) y) = y at hg
    change b.app U _ _ = b.app U x y
    rw [hf, hg]
  right_inv b := by
    apply ext
    intro U x y
    have hf := congrArg (fun k : L' ⟶ L' => k.hom.app (op U) x) f.hom_inv_id
    have hg := congrArg (fun k : M' ⟶ M' => k.hom.app (op U) y) g.hom_inv_id
    change f.inv.hom.app (op U) (f.hom.hom.app (op U) x) = x at hf
    change g.inv.hom.app (op U) (g.hom.hom.app (op U) y) = y at hg
    change b.app U _ _ = b.app U x y
    rw [hf, hg]

end Pairing

/-- Additional target structure for a null-preserving tensor theorem. A null
scalar multiset acting on any section is null, and nullity is local. No order,
addition, fusion, or module category is implicit in this definition. -/
structure NullCompatible (N : Action.{u,v,w} O) where
  Null {U : Opens X} : Multiset (N.Sections U) → Prop
  restrict {U V : Opens X} (h : V ≤ U) (s : Multiset (N.Sections U)) :
    Null s → Null (s.map (N.restrict h))
  locality {U : Opens X} (s : Multiset (N.Sections U)) :
    (∀ x ∈ U, ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧ Null (s.map (N.restrict h))) → Null s
  scalar_null (U : Opens X) (s : Multiset (O.1.obj (op U))) (x : N.Sections U) :
    IsNull s → Null (s.map (fun a => N.smul U a x))

end BandScalarSheaf

namespace BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}

namespace Line

/-- Exact frame-derived nullity is preserved by every scalar map into a
null-compatible action sheaf, without requiring the target to be a line. -/
theorem map_null_action {L : Line O} {N : Action.{u,u,u} O}
    (q : NullCompatible N) (f : L.action ⟶ N) {U : Opens X}
    {s : Multiset (L.Sections U)} (hs : L.Null s) : q.Null (s.map (f.hom.app (op U))) := by
  apply q.locality
  intro x hx
  obtain ⟨V, hV, hxV, e, he⟩ := hs x hx
  refine ⟨V, hV, hxV, ?_⟩
  have hn := q.scalar_null V ((s.map (L.action.restrict hV)).map (e.equiv V le_rfl).symm)
    (f.hom.app (op V) (e.equiv V le_rfl 1)) he
  convert hn using 1
  simp only [Multiset.map_map]
  congr 1
  funext a
  change N.restrict hV (f.hom.app (op U) a) =
    N.smul V ((e.equiv V le_rfl).symm (L.action.restrict hV a))
      (f.hom.app (op V) (e.equiv V le_rfl 1))
  rw [← f.naturality, ← f.map_smul, ← e.map_smul, mul_one, Equiv.apply_symm_apply]

/-- Intrinsic line nullity supplies the null-compatible target laws; these
are consequences of its scalar frames rather than new line axioms. -/
def nullCompatible (L : Line O) : NullCompatible L.action where
  Null := L.Null
  restrict h _ hs := L.null_restrict h hs
  locality s h x hx := by
    obtain ⟨V, hV, hxV, hn⟩ := h x hx
    obtain ⟨W, hW, hxW, e, he⟩ := hn x hxV
    refine ⟨W, hW.trans hV, hxW, e, ?_⟩
    simpa only [Multiset.map_map, Function.comp_def, Action.restrict_restrict] using he
  scalar_null U s x hs := by
    apply (L.null_iff_framewise _).mpr
    intro V h e
    have hn := (O.1.map (homOfLE h).op).map_null hs
    have hm := (RegularMap.mul ((e.equiv V le_rfl).symm (L.action.restrict h x))).map_null hn
    convert hm using 1
    simp only [Multiset.map_map]
    congr 1
    funext a
    change (e.equiv V le_rfl).symm (L.action.restrict h (L.action.smul U a x)) = _
    have hr := L.action.restrict_smul (homOfLE h) a x
    change L.action.restrict h (L.action.smul U a x) =
      L.action.smul V ((O.1.map (homOfLE h).op).toMonoidWithZeroHom a)
        (L.action.restrict h x) at hr
    rw [hr, e.symm_smul]
    rfl

end Line

namespace Cocycle
variable {ι : Type u} {U : ι → Opens X} (d e : Cocycle O U)

def product : Cocycle O U where
  transition i j V hi hj := d.transition i j V hi hj * e.transition i j V hi hj
  transition_restrict i j {V W} h hi hj := by
    rw [map_mul, d.transition_restrict, e.transition_restrict]
  identity i V h := by rw [d.identity, e.identity, mul_one]
  cocycle i j k V hi hj hk := by
    rw [mul_mul_mul_comm, d.cocycle, e.cocycle]

def inverse : Cocycle O U where
  transition i j V hi hj := (d.transition i j V hi hj)⁻¹
  transition_restrict i j {V W} h hi hj := by rw [map_inv, d.transition_restrict]
  identity i V h := by rw [d.identity, inv_one]
  cocycle i j k V hi hj hk := by rw [← mul_inv, d.cocycle]

def pair (W : Opens X) (s : d.Carrier W) (t : e.Carrier W) : (d.product e).Carrier W :=
  ⟨fun i => s.val i * t.val i, by
    intro i j V hW hi hj
    simp only [map_mul, s.property i j V hW hi hj, t.property i j V hW hi hj]
    change _ * _ = ((d.transition i j V hi hj : O.1.obj (op V)) *
      (e.transition i j V hi hj : O.1.obj (op V))) * _
    ac_rfl⟩

def pairing : Pairing d.action e.action (d.product e).action where
  app := d.pair e
  naturality h s t := by
    apply carrier_ext
    intro i
    exact map_mul _ _ _
  zero_left W t := by
    apply carrier_ext
    intro i
    exact zero_mul _
  zero_right W s := by
    apply carrier_ext
    intro i
    exact mul_zero _
  smul_left W a s t := by
    apply carrier_ext
    intro i
    exact mul_assoc _ _ _
  smul_right W a s t := by
    apply carrier_ext
    intro i
    change s.val i * (res _ a * t.val i) = res _ a * (s.val i * t.val i)
    ac_rfl

theorem coordinate_otherFrame (i j : ι) (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j)
    (a : Scalar (O := O) V) :
    d.coordinate i V hi (d.inFrame j V hj a) = (d.transition i j V hi hj : Scalar (O := O) V) * a := by
  change res _ (_ * res _ a) = _
  rw [map_mul, d.res_transition, res_res, res_refl]

theorem inFrame_change (i j : ι) (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j)
    (a : Scalar (O := O) V) :
    d.inFrame j V hj a = d.inFrame i V hi ((d.transition i j V hi hj : Scalar (O := O) V) * a) := by
  apply ((d.frame i).equiv V hi).symm.injective
  exact (d.coordinate_otherFrame i j V hi hj a).trans
    (d.coordinate_inFrame i V hi _).symm

theorem inFrame_smul (i : ι) (V : Opens X) (hi : V ≤ U i) (a b : Scalar (O := O) V) :
    d.inFrame i V hi (a * b) = d.action.smul V a (d.inFrame i V hi b) :=
  (d.frame i).map_smul V hi a b

theorem inFrame_eq_smul (i : ι) (V : Opens X) (hi : V ≤ U i) (a : Scalar (O := O) V) :
    d.inFrame i V hi a = d.action.smul V a (d.inFrame i V hi 1) := by
  simpa only [mul_one] using d.inFrame_smul i V hi a 1

theorem pair_inFrame (i : ι) (V : Opens X) (hi : V ≤ U i) (a b : Scalar (O := O) V) :
    d.pair e V (d.inFrame i V hi a) (e.inFrame i V hi b) =
      (d.product e).inFrame i V hi (a * b) := by
  apply carrier_ext
  intro j
  change (_ * res _ a) * (_ * res _ b) =
    ((d.transition j i (V ⊓ U j) _ _ : Scalar (O := O) (V ⊓ U j)) *
      (e.transition j i (V ⊓ U j) _ _ : Scalar (O := O) (V ⊓ U j))) * res _ (a * b)
  rw [map_mul]
  ac_rfl

theorem coordinate_restrict (i : ι) {V W : Opens X} (h : V ≤ W) (hi : W ≤ U i)
    (s : d.Carrier W) :
    d.coordinate i V (h.trans hi) (d.restrict h s) = res h (d.coordinate i W hi s) :=
  (d.frame i).symm_naturality h hi s

theorem coordinate_change (i j : ι) (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j)
    (s : d.Carrier V) :
    d.coordinate i V hi s = (d.transition i j V hi hj : Scalar (O := O) V) *
      d.coordinate j V hj s := s.property i j V le_rfl hi hj

theorem pair_coordinate (i : ι) (V : Opens X) (hi : V ≤ U i)
    (s : d.Carrier V) (t : e.Carrier V) :
    (d.product e).coordinate i V hi (d.pair e V s t) =
      d.coordinate i V hi s * e.coordinate i V hi t := map_mul _ _ _

theorem inFrame_restrict (i : ι) {V W : Opens X} (h : V ≤ W) (hi : W ≤ U i)
    (a : Scalar (O := O) W) :
    d.restrict h (d.inFrame i W hi a) = d.inFrame i V (h.trans hi) (res h a) :=
  (d.frame i).naturality h hi a

section Universal
variable {N : Action.{u,u,u} O} (b : Pairing d.action e.action N)

private def frameValue (i : ι) (V : Opens X) (hi : V ≤ U i) : N.Sections V :=
  b.app V (d.inFrame i V hi 1) (e.inFrame i V hi 1)

private theorem frameValue_restrict (i : ι) {V W : Opens X} (h : V ≤ W) (hi : W ≤ U i) :
    N.restrict h (frameValue d e b i W hi) = frameValue d e b i V (h.trans hi) := by
  rw [frameValue, b.naturality]
  change b.app V (d.restrict h _) (e.restrict h _) = _
  rw [d.inFrame_restrict, e.inFrame_restrict, map_one]
  rfl

private theorem frameValue_change (i j : ι) (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j) :
    frameValue d e b j V hj = N.smul V ((d.product e).transition i j V hi hj)
      (frameValue d e b i V hi) := by
  rw [frameValue, d.inFrame_change i j V hi hj, e.inFrame_change i j V hi hj,
    d.inFrame_smul, e.inFrame_smul, b.smul_left, b.smul_right, ← N.mul_smul]
  rfl

/-- A balanced map determines a local linear extension in each tensor frame. -/
def localLift (i : ι) : LocalHom (d.product e).action N (U i) where
  app V hi s := N.smul V ((d.product e).coordinate i V hi s) (frameValue d e b i V hi)
  naturality h hi s := by
    change N.smul _ ((d.product e).coordinate _ _ _ ((d.product e).restrict h s)) _ =
      N.sheaf.1.map _ (N.smul _ _ _)
    rw [(d.product e).coordinate_restrict i h hi, N.restrict_smul]
    congr 1
    exact (frameValue_restrict d e b i h hi).symm
  map_zero V hi := by
    have hz := ((d.product e).frame i).symm_zero V hi
    change (d.product e).coordinate i V hi ((d.product e).zero V) = 0 at hz
    change N.smul V ((d.product e).coordinate i V hi ((d.product e).zero V)) _ = _
    rw [hz, N.zero_smul]
  map_smul V hi a s := by
    have hh := ((d.product e).frame i).symm_smul V hi a s
    change (d.product e).coordinate i V hi ((d.product e).smul V a s) =
      a * (d.product e).coordinate i V hi s at hh
    change N.smul V ((d.product e).coordinate i V hi ((d.product e).smul V a s)) _ = _
    rw [hh, N.mul_smul]

theorem localLift_compatible : LocalHom.Compatible (localLift d e b) := by
  intro i j V hi hj s
  change N.smul V ((d.product e).coordinate i V hi s) (frameValue d e b i V hi) =
    N.smul V ((d.product e).coordinate j V hj s) (frameValue d e b j V hj)
  rw [(d.product e).coordinate_change i j V hi hj, frameValue_change d e b i j V hi hj,
    ← N.mul_smul, mul_comm]

/-- The extension is constructed by all-map scalar sheaf descent. -/
def lift (cover : ∀ x : X, ∃ i, x ∈ U i) : (d.product e).action ⟶ N :=
  LocalHom.glue (localLift d e b) (localLift_compatible d e b) cover

theorem lift_local (cover : ∀ x : X, ∃ i, x ∈ U i) (i : ι) (V : Opens X)
    (hi : V ≤ U i) (s : (d.product e).Carrier V) :
    (lift d e b cover).hom.app (op V) s =
      N.smul V ((d.product e).coordinate i V hi s) (frameValue d e b i V hi) :=
  LocalHom.glue_local (localLift d e b) (localLift_compatible d e b) cover i V hi s

private theorem frameValue_formula (i : ι) (V : Opens X) (hi : V ≤ U i)
    (s : d.Carrier V) (t : e.Carrier V) :
    b.app V s t = N.smul V (d.coordinate i V hi s * e.coordinate i V hi t)
      (frameValue d e b i V hi) := by
  calc
    _ = b.app V (d.inFrame i V hi (d.coordinate i V hi s))
        (e.inFrame i V hi (e.coordinate i V hi t)) := by
          rw [d.inFrame_coordinate, e.inFrame_coordinate]
    _ = _ := by
      rw [d.inFrame_eq_smul, e.inFrame_eq_smul, b.smul_left, b.smul_right, ← N.mul_smul]
      rfl

private theorem cover_inter (cover : ∀ x : X, ∃ i, x ∈ U i) (V : Opens X) :
    V ≤ ⨆ i, V ⊓ U i := by
  intro x hx
  obtain ⟨i, hi⟩ := cover x
  exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩

theorem lift_pair (cover : ∀ x : X, ∃ i, x ∈ U i) (V : Opens X)
    (s : d.Carrier V) (t : e.Carrier V) :
    (lift d e b cover).hom.app (op V) (d.pair e V s t) = b.app V s t := by
  apply N.sheaf.eq_of_locally_eq' (fun i => V ⊓ U i) V
    (fun _ => homOfLE inf_le_left) (cover_inter cover V)
  intro i
  change N.restrict inf_le_left ((lift d e b cover).hom.app (op V) (d.pair e V s t)) =
    N.restrict inf_le_left (b.app V s t)
  rw [← (lift d e b cover).naturality, b.naturality]
  have hp := (d.pairing e).naturality (show V ⊓ U i ≤ V from inf_le_left) s t
  change (d.product e).restrict inf_le_left (d.pair e V s t) =
    d.pair e (V ⊓ U i) (d.restrict inf_le_left s) (e.restrict inf_le_left t) at hp
  change (lift d e b cover).hom.app (op (V ⊓ U i))
    ((d.product e).restrict (show V ⊓ U i ≤ V from inf_le_left) (d.pair e V s t)) = _
  rw [hp, lift_local d e b cover i (V ⊓ U i) inf_le_right, d.pair_coordinate]
  exact (frameValue_formula d e b i _ inf_le_right _ _).symm

theorem lift_unique (cover : ∀ x : X, ∃ i, x ∈ U i) (f : (d.product e).action ⟶ N)
    (hf : ∀ V s t, f.hom.app (op V) (d.pair e V s t) = b.app V s t) :
    f = lift d e b cover := by
  apply Action.Hom.ext
  intro V s
  apply N.sheaf.eq_of_locally_eq' (fun i => V ⊓ U i) V
    (fun _ => homOfLE inf_le_left) (cover_inter cover V)
  intro i
  change N.restrict inf_le_left (f.hom.app (op V) s) =
    N.restrict inf_le_left ((lift d e b cover).hom.app (op V) s)
  rw [← f.naturality, ← (lift d e b cover).naturality]
  let s' := (d.product e).restrict (show V ⊓ U i ≤ V from inf_le_left) s
  let a := (d.product e).coordinate i (V ⊓ U i) inf_le_right s'
  have hp : d.pair e (V ⊓ U i) (d.inFrame i _ inf_le_right a)
      (e.inFrame i _ inf_le_right 1) = s' := by
    rw [d.pair_inFrame, mul_one]
    exact (d.product e).inFrame_coordinate i _ inf_le_right s'
  change f.hom.app (op (V ⊓ U i)) s' = (lift d e b cover).hom.app (op (V ⊓ U i)) s'
  rw [← hp, hf, lift_pair]

/-- The balanced-map universal property against every pointed scalar-action
sheaf in the common universe. No line or null predicate is required of N. -/
def universal (cover : ∀ x : X, ∃ i, x ∈ U i) :
    ((d.product e).action ⟶ N) ≃ Pairing d.action e.action N where
  toFun f := (d.pairing e).postcomp f
  invFun b := lift d e b cover
  left_inv f := (lift_unique d e ((d.pairing e).postcomp f) cover f (fun _ _ _ => rfl)).symm
  right_inv b := Pairing.ext (lift_pair d e b cover)

end Universal

section Trivial

def trivialLocal (i : ι) : LocalHom d.action (regular O) (U i) where
  app V hi := d.coordinate i V hi
  naturality h hi s := d.coordinate_restrict i h hi s
  map_zero V hi := (d.frame i).symm_zero V hi
  map_smul V hi a s := (d.frame i).symm_smul V hi a s

def trivialLocalInv (i : ι) : LocalHom (regular O) d.action (U i) where
  app V hi := d.inFrame i V hi
  naturality h hi a := (d.inFrame_restrict i h hi a).symm
  map_zero V hi := (d.frame i).map_zero V hi
  map_smul V hi a b := d.inFrame_smul i V hi a b

variable (ht : ∀ i j V hi hj, d.transition i j V hi hj = 1)

include ht in
theorem trivialLocal_compatible : LocalHom.Compatible d.trivialLocal := by
  intro i j V hi hj s
  change d.coordinate i V hi s = d.coordinate j V hj s
  rw [d.coordinate_change i j V hi hj, ht]
  exact one_mul _

include ht in
theorem trivialLocalInv_compatible : LocalHom.Compatible d.trivialLocalInv := by
  intro i j V hi hj a
  change d.inFrame i V hi a = d.inFrame j V hj a
  rw [d.inFrame_change i j V hi hj, ht]
  congr 1
  exact (@one_mul (O.1.obj (op V)) _ a).symm

variable (cover : ∀ x : X, ∃ i, x ∈ U i)

def trivialMap : d.action ⟶ regular O :=
  LocalHom.glue d.trivialLocal (d.trivialLocal_compatible ht) cover

def trivialInv : regular O ⟶ d.action :=
  LocalHom.glue d.trivialLocalInv (d.trivialLocalInv_compatible ht) cover

/-- A cocycle whose transitions are identity is trivialized by its local
coefficient maps, with both inverse laws proved by sheaf separation. -/
def trivialIso : d.line cover ≅ Line.free O where
  hom := d.trivialMap ht cover
  inv := d.trivialInv ht cover
  hom_inv_id := by
    apply Action.Hom.ext
    intro V s
    apply d.sheaf.eq_of_locally_eq' (fun i => V ⊓ U i) V
      (fun _ => homOfLE inf_le_left) (cover_inter cover V)
    intro i
    change d.action.restrict inf_le_left
      ((d.trivialInv ht cover).hom.app (op V) ((d.trivialMap ht cover).hom.app (op V) s)) =
      d.action.restrict inf_le_left s
    rw [← (d.trivialInv ht cover).naturality, ← (d.trivialMap ht cover).naturality]
    dsimp only [trivialMap, trivialInv]
    rw [LocalHom.glue_local d.trivialLocal (d.trivialLocal_compatible ht) cover i (V ⊓ U i) inf_le_right,
      LocalHom.glue_local d.trivialLocalInv (d.trivialLocalInv_compatible ht) cover i (V ⊓ U i) inf_le_right]
    exact d.inFrame_coordinate i _ inf_le_right _
  inv_hom_id := by
    apply Action.Hom.ext
    intro V a
    apply (regular O).sheaf.eq_of_locally_eq' (fun i => V ⊓ U i) V
      (fun _ => homOfLE inf_le_left) (cover_inter cover V)
    intro i
    change (regular O).restrict inf_le_left
      ((d.trivialMap ht cover).hom.app (op V) ((d.trivialInv ht cover).hom.app (op V) a)) =
      (regular O).restrict inf_le_left a
    rw [← (d.trivialMap ht cover).naturality, ← (d.trivialInv ht cover).naturality]
    dsimp only [trivialMap, trivialInv]
    rw [LocalHom.glue_local d.trivialLocalInv (d.trivialLocalInv_compatible ht) cover i (V ⊓ U i) inf_le_right,
      LocalHom.glue_local d.trivialLocal (d.trivialLocal_compatible ht) cover i (V ⊓ U i) inf_le_right]
    exact d.coordinate_inFrame i _ inf_le_right _

end Trivial

/-- Inverse unit transitions cancel before gluing; the resulting free-line
comparison is constructed by descent of the coefficient maps. -/
def inverseProductIso (cover : ∀ x : X, ∃ i, x ∈ U i) :
    (d.product d.inverse).line cover ≅ Line.free O :=
  (d.product d.inverse).trivialIso (fun i j V hi hj => by
    change d.transition i j V hi hj * (d.transition i j V hi hj)⁻¹ = 1
    exact mul_inv_cancel _) cover

theorem inverseProductIso_pair (cover : ∀ x : X, ∃ i, x ∈ U i)
    (i : ι) (V : Opens X) (hi : V ≤ U i) (a b : O.1.obj (op V)) :
    (d.inverseProductIso cover).hom.hom.app (op V)
      (d.pair d.inverse V (d.inFrame i V hi a) (d.inverse.inFrame i V hi b)) = a * b := by
  rw [d.pair_inFrame]
  dsimp only [inverseProductIso, trivialIso, trivialMap]
  rw [LocalHom.glue_local _ _ cover i V hi]
  exact (d.product d.inverse).coordinate_inFrame i V hi (a * b)

end Cocycle

namespace Line
variable (L M : Line O)

def tensorOpen (p : X × X) : Opens X := L.atlasOpen p.1 ⊓ M.atlasOpen p.2

def tensorLeftFrame (p : X × X) : Frame L.action (tensorOpen L M p) :=
  (L.atlasFrame p.1).restrict inf_le_left

def tensorRightFrame (p : X × X) : Frame M.action (tensorOpen L M p) :=
  (M.atlasFrame p.2).restrict inf_le_right

theorem tensor_cover (x : X) : ∃ p, x ∈ tensorOpen L M p :=
  ⟨(x,x), L.mem_atlasOpen x, M.mem_atlasOpen x⟩

def tensorLeft : Cocycle O (tensorOpen L M) :=
  L.frameCocycle (tensorOpen L M) (tensorLeftFrame L M)

def tensorRight : Cocycle O (tensorOpen L M) :=
  M.frameCocycle (tensorOpen L M) (tensorRightFrame L M)

/-- An intrinsic line constructed from product transition units. -/
def tensor : Line O := ((tensorLeft L M).product (tensorRight L M)).line (tensor_cover L M)

def tensorPair (U : Opens X) (x : L.Sections U) (y : M.Sections U) : (tensor L M).Sections U :=
  (tensorLeft L M).pair (tensorRight L M) U
    (L.frameCoordinates (tensorOpen L M) (tensorLeftFrame L M) U x)
    (M.frameCoordinates (tensorOpen L M) (tensorRightFrame L M) U y)

def tensorPairing : Pairing L.action M.action (tensor L M).action :=
  ((tensorLeft L M).pairing (tensorRight L M)).precomp
    (L.frameCoordinatesHom (tensorOpen L M) (tensorLeftFrame L M))
    (M.frameCoordinatesHom (tensorOpen L M) (tensorRightFrame L M))

/-- On a common frame open every tensor section is a pure tensor. The
surjectivity used here is derived from frame recovery for the original lines. -/
theorem tensor_local_pure (p : X × X) (V : Opens X) (h : V ≤ tensorOpen L M p)
    (s : (tensor L M).Sections V) :
    ∃ x : L.Sections V, ∃ y : M.Sections V, tensorPair L M V x y = s := by
  let a := ((tensorLeft L M).product (tensorRight L M)).coordinate p V h s
  obtain ⟨x, hx⟩ := (L.frameCoordinates_bijective (tensorOpen L M)
    (tensorLeftFrame L M) (tensor_cover L M) V).surjective
      ((tensorLeft L M).inFrame p V h a)
  obtain ⟨y, hy⟩ := (M.frameCoordinates_bijective (tensorOpen L M)
    (tensorRightFrame L M) (tensor_cover L M) V).surjective
      ((tensorRight L M).inFrame p V h 1)
  refine ⟨x, y, ?_⟩
  change (tensorLeft L M).pair (tensorRight L M) V
    (L.frameCoordinates (tensorOpen L M) (tensorLeftFrame L M) V x)
    (M.frameCoordinates (tensorOpen L M) (tensorRightFrame L M) V y) = s
  rw [hx, hy, Cocycle.pair_inFrame, mul_one]
  exact ((tensorLeft L M).product (tensorRight L M)).inFrame_coordinate p V h s

/-- The chosen common atlas gives only a presentation; the universal property
is stated on intrinsic source lines and arbitrary scalar-action targets. -/
def tensorUniversal (N : Action.{u,u,u} O) :
    ((tensor L M).action ⟶ N) ≃ Pairing L.action M.action N :=
  ((tensorLeft L M).universal (tensorRight L M) (tensor_cover L M)).trans
    (Pairing.precompEquiv
      (Action.isoOfBijective (L.frameCoordinatesHom (tensorOpen L M) (tensorLeftFrame L M))
        (L.frameCoordinates_bijective _ _ (tensor_cover L M)))
      (Action.isoOfBijective (M.frameCoordinatesHom (tensorOpen L M) (tensorRightFrame L M))
        (M.frameCoordinates_bijective _ _ (tensor_cover L M))))

theorem tensorUniversal_apply (N : Action.{u,u,u} O) (f : (tensor L M).action ⟶ N) :
    tensorUniversal L M N f = (tensorPairing L M).postcomp f := rfl

def tensorLift {N : Action.{u,u,u} O} (b : Pairing L.action M.action N) :
    (tensor L M).action ⟶ N := (tensorUniversal L M N).symm b

theorem tensorLift_pair {N : Action.{u,u,u} O} (b : Pairing L.action M.action N)
    (U : Opens X) (x : L.Sections U) (y : M.Sections U) :
    (tensorLift L M b).hom.app (op U) (tensorPair L M U x y) = b.app U x y := by
  exact congrArg (fun q : Pairing L.action M.action N => q.app U x y)
    ((tensorUniversal L M N).apply_symm_apply b)

theorem tensor_hom_ext {N : Action.{u,u,u} O} {f g : (tensor L M).action ⟶ N}
    (h : ∀ U x y, f.hom.app (op U) (tensorPair L M U x y) =
      g.hom.app (op U) (tensorPair L M U x y)) : f = g :=
  (tensorUniversal L M N).injective (Pairing.ext h)

/-- The interchange of tensor factors is derived from the universal property. -/
def tensorSwap : (tensor L M).action ⟶ (tensor M L).action :=
  tensorLift L M (tensorPairing M L).flip

theorem tensorSwap_pair (U : Opens X) (x : L.Sections U) (y : M.Sections U) :
    (tensorSwap L M).hom.app (op U) (tensorPair L M U x y) = tensorPair M L U y x :=
  tensorLift_pair L M _ U x y

def tensorSymmetry : tensor L M ≅ tensor M L where
  hom := tensorSwap L M
  inv := tensorSwap M L
  hom_inv_id := by
    apply tensor_hom_ext L M
    intro U x y
    change (tensorSwap M L).hom.app (op U)
      ((tensorSwap L M).hom.app (op U) (tensorPair L M U x y)) = tensorPair L M U x y
    rw [tensorSwap_pair, tensorSwap_pair]
  inv_hom_id := by
    apply tensor_hom_ext M L
    intro U x y
    change (tensorSwap L M).hom.app (op U)
      ((tensorSwap M L).hom.app (op U) (tensorPair M L U x y)) = tensorPair M L U x y
    rw [tensorSwap_pair, tensorSwap_pair]

def scalarPairing : Pairing (Line.free O).action L.action L.action where
  app U a x := L.action.smul U a x
  naturality h a x := L.action.restrict_smul (homOfLE h) a x
  zero_left U x := L.action.zero_smul U x
  zero_right U a := L.action.smul_zero U a
  smul_left U a b x := L.action.mul_smul U a b x
  smul_right U a b x := by
    change L.action.smul U b (L.action.smul U a x) = _
    rw [← L.action.mul_smul, mul_comm, L.action.mul_smul]

def tensorUnitMap : (tensor (Line.free O) L).action ⟶ L.action :=
  tensorLift (Line.free O) L (scalarPairing L)

def tensorUnitInv : L.action ⟶ (tensor (Line.free O) L).action where
  hom := {
    app U := TypeCat.ofHom fun x => tensorPair (Line.free O) L U.unop (1 : O.1.obj U) x
    naturality U V h := by
      apply ConcreteCategory.hom_ext
      intro x
      have hh := (tensorPairing (Line.free O) L).naturality h.unop.le (1 : O.1.obj U) x
      change _ = tensorPair (Line.free O) L V.unop _ _ at hh
      change _ = tensorPair (Line.free O) L V.unop
        ((O.1.map h).toMonoidWithZeroHom (1 : O.1.obj U)) (L.action.restrict h.unop.le x) at hh
      rw [map_one] at hh
      exact hh.symm }
  map_zero U := (tensorPairing (Line.free O) L).zero_right U (1 : O.1.obj (op U))
  map_smul U a x := (tensorPairing (Line.free O) L).smul_right U a (1 : O.1.obj (op U)) x

def tensorLeftUnit : tensor (Line.free O) L ≅ L where
  hom := tensorUnitMap L
  inv := tensorUnitInv L
  hom_inv_id := by
    apply tensor_hom_ext (Line.free O) L
    intro U a x
    change O.1.obj (op U) at a
    change tensorPair (Line.free O) L U (1 : O.1.obj (op U))
      ((tensorUnitMap L).hom.app (op U) (tensorPair (Line.free O) L U a x)) = _
    rw [tensorUnitMap, tensorLift_pair]
    change (tensorPairing (Line.free O) L).app U (1 : O.1.obj (op U)) (L.action.smul U a x) =
      (tensorPairing (Line.free O) L).app U a x
    rw [← (tensorPairing (Line.free O) L).balanced]
    change (tensorPairing (Line.free O) L).app U (a * 1) x = _
    rw [mul_one]
  inv_hom_id := by
    apply Action.Hom.ext
    intro U x
    change (tensorUnitMap L).hom.app (op U) (tensorPair (Line.free O) L U (1 : O.1.obj (op U)) x) = x
    rw [tensorUnitMap, tensorLift_pair]
    exact L.action.one_smul U x

def tensorMap {L' M' : Line O} (f : L ⟶ L') (g : M ⟶ M') : tensor L M ⟶ tensor L' M' :=
  tensorLift L M ((tensorPairing L' M').precomp f g)

theorem tensorMap_pair {L' M' : Line O} (f : L ⟶ L') (g : M ⟶ M')
    (U : Opens X) (x : L.Sections U) (y : M.Sections U) :
    (tensorMap L M f g).hom.app (op U) (tensorPair L M U x y) =
      tensorPair L' M' U (f.hom.app (op U) x) (g.hom.app (op U) y) :=
  tensorLift_pair L M _ U x y

theorem tensorMap_id : tensorMap L M (𝟙 L) (𝟙 M) = 𝟙 (tensor L M) := by
  apply tensor_hom_ext L M
  intro U x y
  exact tensorMap_pair L M (𝟙 L) (𝟙 M) U x y

theorem tensorMap_comp {L' M' L'' M'' : Line O}
    (f : L ⟶ L') (g : M ⟶ M') (f' : L' ⟶ L'') (g' : M' ⟶ M'') :
    tensorMap L M (f ≫ f') (g ≫ g') = tensorMap L M f g ≫ tensorMap L' M' f' g' := by
  apply tensor_hom_ext L M
  intro U x y
  change _ = (tensorMap L' M' f' g').hom.app (op U)
    ((tensorMap L M f g).hom.app (op U) (tensorPair L M U x y))
  rw [tensorMap_pair, tensorMap_pair, tensorMap_pair]
  rfl

/-- Null-compatible targets require no additional restriction on pairings:
scalar linearity of the extension already preserves exact line nullity. -/
def tensorNullUniversal {N : Action.{u,u,u} O} (q : NullCompatible N) :
    {f : (tensor L M).action ⟶ N // ∀ U (s : Multiset ((tensor L M).Sections U)),
      (tensor L M).Null s → q.Null (s.map (f.hom.app (op U)))} ≃ Pairing L.action M.action N where
  toFun f := tensorUniversal L M N f.val
  invFun b := ⟨tensorLift L M b, fun _ _ hs => map_null_action q _ hs⟩
  left_inv f := Subtype.ext ((tensorUniversal L M N).symm_apply_apply f.val)
  right_inv b := (tensorUniversal L M N).apply_symm_apply b

def tensorIso {L' M' : Line O} (f : L ≅ L') (g : M ≅ M') : tensor L M ≅ tensor L' M' where
  hom := tensorMap L M f.hom g.hom
  inv := tensorMap L' M' f.inv g.inv
  hom_inv_id := by rw [← tensorMap_comp, f.hom_inv_id, g.hom_inv_id, tensorMap_id]
  inv_hom_id := by rw [← tensorMap_comp, f.inv_hom_id, g.inv_hom_id, tensorMap_id]

/-- The dual line is glued from inverse frame transitions. -/
def dual : Line O := (L.frameCocycle L.atlasOpen L.atlasFrame).inverse.line L.atlas_cover

end Line

namespace Cocycle
variable {ι : Type u} {U : ι → Opens X} (d e : Cocycle O U)
    (cover : ∀ x : X, ∃ i, x ∈ U i)

/-- Tensor formation commutes with recovering lines from a common cocycle
presentation. Both directions are universal extensions of the same pairing. -/
def tensorPresentation : (d.line cover).tensor (e.line cover) ≅ (d.product e).line cover where
  hom := Line.tensorLift (d.line cover) (e.line cover) (d.pairing e)
  inv := d.lift e (Line.tensorPairing (d.line cover) (e.line cover)) cover
  hom_inv_id := by
    apply Line.tensor_hom_ext (d.line cover) (e.line cover)
    intro V s t
    change (d.lift e _ cover).hom.app (op V)
      ((Line.tensorLift (d.line cover) (e.line cover) (d.pairing e)).hom.app (op V)
        (Line.tensorPair (d.line cover) (e.line cover) V s t)) = _
    rw [Line.tensorLift_pair]
    exact d.lift_pair e _ cover V s t
  inv_hom_id := by
    apply (d.universal e (N := (d.product e).action) cover).injective
    apply Pairing.ext
    intro V s t
    change (Line.tensorLift (d.line cover) (e.line cover) (d.pairing e)).hom.app (op V)
      ((d.lift e _ cover).hom.app (op V) (d.pair e V s t)) = d.pair e V s t
    rw [d.lift_pair]
    exact Line.tensorLift_pair (d.line cover) (e.line cover) _ V s t

theorem tensorPresentation_pair (V : Opens X) (s : d.Carrier V) (t : e.Carrier V) :
    (d.tensorPresentation e cover).hom.hom.app (op V)
      (Line.tensorPair (d.line cover) (e.line cover) V s t) = d.pair e V s t :=
  Line.tensorLift_pair (d.line cover) (e.line cover) _ V s t

variable (f : Cocycle O U)

def assocMap : ((d.product e).product f).action ⟶ (d.product (e.product f)).action where
  hom := {
    app V := TypeCat.ofHom fun s => ⟨s.val, by
      intro i j W hW hi hj
      simpa only [product, Units.val_mul, mul_assoc] using s.property i j W hW hi hj⟩
    naturality V W h := by
      apply ConcreteCategory.hom_ext
      intro s
      apply carrier_ext
      intro i
      rfl }
  map_zero V := by apply carrier_ext; intro i; rfl
  map_smul V a s := by apply carrier_ext; intro i; rfl

def assocInv : (d.product (e.product f)).action ⟶ ((d.product e).product f).action where
  hom := {
    app V := TypeCat.ofHom fun s => ⟨s.val, by
      intro i j W hW hi hj
      simpa only [product, Units.val_mul, mul_assoc] using s.property i j W hW hi hj⟩
    naturality V W h := by
      apply ConcreteCategory.hom_ext
      intro s
      apply carrier_ext
      intro i
      rfl }
  map_zero V := by apply carrier_ext; intro i; rfl
  map_smul V a s := by apply carrier_ext; intro i; rfl

def assocIso : ((d.product e).product f).line cover ≅ (d.product (e.product f)).line cover where
  hom := d.assocMap e f
  inv := d.assocInv e f
  hom_inv_id := by apply Action.Hom.ext; intro V s; apply carrier_ext; intro i; rfl
  inv_hom_id := by apply Action.Hom.ext; intro V s; apply carrier_ext; intro i; rfl

theorem assocMap_pair (V : Opens X) (s : d.Carrier V) (t : e.Carrier V) (r : f.Carrier V) :
    (d.assocMap e f).hom.app (op V) ((d.product e).pair f V (d.pair e V s t) r) =
      d.pair (e.product f) V s (e.pair f V t r) := by
  apply carrier_ext
  intro i
  exact mul_assoc _ _ _

end Cocycle

namespace Line
variable (L : Line O)

/-- The tensor of a line with its dual is the free line. No global frame of
L is selected: the comparison uses the derived atlas recovery isomorphism. -/
def dualEvaluation : L.tensor L.dual ≅ Line.free O :=
  (L.tensorIso L.dual (L.frameRecovery L.atlasOpen L.atlasFrame L.atlas_cover)
    (Iso.refl L.dual)) ≪≫
  (L.frameCocycle L.atlasOpen L.atlasFrame).tensorPresentation
    (L.frameCocycle L.atlasOpen L.atlasFrame).inverse L.atlas_cover ≪≫
  (L.frameCocycle L.atlasOpen L.atlasFrame).inverseProductIso L.atlas_cover

section Associativity
variable (L M N : Line O) {ι : Type u} (U : ι → Opens X)
    (cover : ∀ x : X, ∃ i, x ∈ U i)
    (a : ∀ i, Frame L.action (U i)) (b : ∀ i, Frame M.action (U i))
    (c : ∀ i, Frame N.action (U i))

def tensorOfFrames : L.tensor M ≅ ((L.frameCocycle U a).product (M.frameCocycle U b)).line cover :=
  (L.tensorIso M (L.frameRecovery U a cover) (M.frameRecovery U b cover)) ≪≫
    (L.frameCocycle U a).tensorPresentation (M.frameCocycle U b) cover

theorem tensorOfFrames_pair (V : Opens X) (x : L.Sections V) (y : M.Sections V) :
    (tensorOfFrames L M U cover a b).hom.hom.app (op V) (L.tensorPair M V x y) =
      (L.frameCocycle U a).pair (M.frameCocycle U b) V
        (L.frameCoordinates U a V x) (M.frameCoordinates U b V y) := by
  change ((L.frameCocycle U a).tensorPresentation (M.frameCocycle U b) cover).hom.hom.app (op V)
    ((L.tensorMap M (L.frameRecovery U a cover).hom (M.frameRecovery U b cover).hom).hom.app (op V)
      (L.tensorPair M V x y)) = _
  rw [tensorMap_pair, Cocycle.tensorPresentation_pair]
  rfl

def assocLeftPresentation : (L.tensor M).tensor N ≅
    (((L.frameCocycle U a).product (M.frameCocycle U b)).product (N.frameCocycle U c)).line cover :=
  ((L.tensor M).tensorIso N (tensorOfFrames L M U cover a b) (N.frameRecovery U c cover)) ≪≫
    ((L.frameCocycle U a).product (M.frameCocycle U b)).tensorPresentation (N.frameCocycle U c) cover

def assocRightPresentation : L.tensor (M.tensor N) ≅
    ((L.frameCocycle U a).product ((M.frameCocycle U b).product (N.frameCocycle U c))).line cover :=
  (L.tensorIso (M.tensor N) (L.frameRecovery U a cover) (tensorOfFrames M N U cover b c)) ≪≫
    (L.frameCocycle U a).tensorPresentation ((M.frameCocycle U b).product (N.frameCocycle U c)) cover

def assocOfFrames : (L.tensor M).tensor N ≅ L.tensor (M.tensor N) :=
  assocLeftPresentation L M N U cover a b c ≪≫
    (L.frameCocycle U a).assocIso (M.frameCocycle U b) cover (N.frameCocycle U c) ≪≫
    (assocRightPresentation L M N U cover a b c).symm

theorem assocLeftPresentation_pair (V : Opens X) (x : L.Sections V) (y : M.Sections V)
    (z : N.Sections V) :
    (assocLeftPresentation L M N U cover a b c).hom.hom.app (op V)
      ((L.tensor M).tensorPair N V (L.tensorPair M V x y) z) =
    ((L.frameCocycle U a).product (M.frameCocycle U b)).pair (N.frameCocycle U c) V
      ((L.frameCocycle U a).pair (M.frameCocycle U b) V
        (L.frameCoordinates U a V x) (M.frameCoordinates U b V y))
      (N.frameCoordinates U c V z) := by
  change (((L.frameCocycle U a).product (M.frameCocycle U b)).tensorPresentation
    (N.frameCocycle U c) cover).hom.hom.app (op V)
    (((L.tensor M).tensorMap N (tensorOfFrames L M U cover a b).hom
      (N.frameRecovery U c cover).hom).hom.app (op V) _) = _
  rw [tensorMap_pair, Cocycle.tensorPresentation_pair, tensorOfFrames_pair]
  rfl

theorem assocRightPresentation_pair (V : Opens X) (x : L.Sections V) (y : M.Sections V)
    (z : N.Sections V) :
    (assocRightPresentation L M N U cover a b c).hom.hom.app (op V)
      (L.tensorPair (M.tensor N) V x (M.tensorPair N V y z)) =
    (L.frameCocycle U a).pair ((M.frameCocycle U b).product (N.frameCocycle U c)) V
      (L.frameCoordinates U a V x)
      ((M.frameCocycle U b).pair (N.frameCocycle U c) V
        (M.frameCoordinates U b V y) (N.frameCoordinates U c V z)) := by
  change ((L.frameCocycle U a).tensorPresentation
    ((M.frameCocycle U b).product (N.frameCocycle U c)) cover).hom.hom.app (op V)
    ((L.tensorMap (M.tensor N) (L.frameRecovery U a cover).hom
      (tensorOfFrames M N U cover b c).hom).hom.app (op V) _) = _
  rw [tensorMap_pair, Cocycle.tensorPresentation_pair, tensorOfFrames_pair]
  rfl

theorem iso_component_injective {A B : Line O} (e : A ≅ B) (V : Opens X) :
    Function.Injective (e.hom.hom.app (op V)) := by
  intro x y h
  have hh := congrArg (fun s => e.inv.hom.app (op V) s) h
  have hi (s : A.Sections V) := congrArg (fun f : A ⟶ A => f.hom.app (op V) s) e.hom_inv_id
  change ∀ s, e.inv.hom.app (op V) (e.hom.hom.app (op V) s) = s at hi
  simpa only [hi] using hh

theorem assocOfFrames_pair (V : Opens X) (x : L.Sections V) (y : M.Sections V)
    (z : N.Sections V) :
    (assocOfFrames L M N U cover a b c).hom.hom.app (op V)
      ((L.tensor M).tensorPair N V (L.tensorPair M V x y) z) =
        L.tensorPair (M.tensor N) V x (M.tensorPair N V y z) := by
  let r := assocRightPresentation L M N U cover a b c
  apply iso_component_injective r V
  have hi (s : (((L.frameCocycle U a).product
      ((M.frameCocycle U b).product (N.frameCocycle U c))).line cover).Sections V) :=
    congrArg (fun f => f.hom.app (op V) s) r.inv_hom_id
  change ∀ s, r.hom.hom.app (op V) (r.inv.hom.app (op V) s) = s at hi
  change r.hom.hom.app (op V) (r.inv.hom.app (op V)
    (((L.frameCocycle U a).assocMap (M.frameCocycle U b) (N.frameCocycle U c)).hom.app (op V)
      ((assocLeftPresentation L M N U cover a b c).hom.hom.app (op V) _))) = _
  rw [hi, assocLeftPresentation_pair]
  change _ = (assocRightPresentation L M N U cover a b c).hom.hom.app (op V) _
  rw [assocRightPresentation_pair]
  exact Cocycle.assocMap_pair _ _ _ V _ _ _

end Associativity

section CanonicalAssociativity
variable (L M N : Line O)

def tripleOpen (p : X × X × X) : Opens X :=
  (L.atlasOpen p.1 ⊓ M.atlasOpen p.2.1) ⊓ N.atlasOpen p.2.2

def tripleLeftFrame (p : X × X × X) : Frame L.action (tripleOpen L M N p) :=
  (L.atlasFrame p.1).restrict (inf_le_left.trans inf_le_left)

def tripleMiddleFrame (p : X × X × X) : Frame M.action (tripleOpen L M N p) :=
  (M.atlasFrame p.2.1).restrict (inf_le_left.trans inf_le_right)

def tripleRightFrame (p : X × X × X) : Frame N.action (tripleOpen L M N p) :=
  (N.atlasFrame p.2.2).restrict inf_le_right

theorem triple_cover (x : X) : ∃ p, x ∈ tripleOpen L M N p :=
  ⟨(x,x,x), ⟨L.mem_atlasOpen x, M.mem_atlasOpen x⟩, N.mem_atlasOpen x⟩

def tensorAssociator : (L.tensor M).tensor N ≅ L.tensor (M.tensor N) :=
  assocOfFrames L M N (tripleOpen L M N) (triple_cover L M N)
    (tripleLeftFrame L M N) (tripleMiddleFrame L M N) (tripleRightFrame L M N)

theorem tensorAssociator_pair (V : Opens X) (x : L.Sections V) (y : M.Sections V)
    (z : N.Sections V) :
    (tensorAssociator L M N).hom.hom.app (op V)
      ((L.tensor M).tensorPair N V (L.tensorPair M V x y) z) =
        L.tensorPair (M.tensor N) V x (M.tensorPair N V y z) :=
  assocOfFrames_pair L M N _ _ _ _ _ V x y z

theorem tensorPair_restrict {V W : Opens X} (h : V ≤ W) (x : L.Sections W) (y : M.Sections W) :
    (L.tensor M).action.restrict h (L.tensorPair M W x y) =
      L.tensorPair M V (L.action.restrict h x) (M.action.restrict h y) :=
  (L.tensorPairing M).naturality h x y

/-- Equality on pure triples determines a linear map on the iterated tensor;
the inner tensor is decomposed only after restriction to common frame opens. -/
theorem tensor_left_hom_ext {P : Action.{u,u,u} O}
    {f g : ((L.tensor M).tensor N).action ⟶ P}
    (h : ∀ V x y z, f.hom.app (op V)
      ((L.tensor M).tensorPair N V (L.tensorPair M V x y) z) =
      g.hom.app (op V) ((L.tensor M).tensorPair N V (L.tensorPair M V x y) z)) : f = g := by
  apply tensor_hom_ext (L.tensor M) N
  intro V s z
  apply P.sheaf.eq_of_locally_eq' (fun p => V ⊓ tensorOpen L M p) V
    (fun _ => homOfLE inf_le_left) (by
      intro x hx
      obtain ⟨p, hp⟩ := tensor_cover L M x
      exact Opens.mem_iSup.mpr ⟨p, hx, hp⟩)
  intro p
  change P.restrict inf_le_left (f.hom.app (op V) _) = P.restrict inf_le_left (g.hom.app (op V) _)
  rw [← f.naturality, ← g.naturality]
  change f.hom.app (op (V ⊓ tensorOpen L M p))
    (((L.tensor M).tensor N).action.restrict inf_le_left ((L.tensor M).tensorPair N V s z)) = _
  rw [tensorPair_restrict]
  obtain ⟨x, y, hp⟩ := tensor_local_pure L M p (V ⊓ tensorOpen L M p) inf_le_right
    ((L.tensor M).action.restrict inf_le_left s)
  rw [← hp]
  exact h _ x y _

def tensorRightUnit (L : Line O) : L.tensor (Line.free O) ≅ L :=
  L.tensorSymmetry (Line.free O) ≪≫ L.tensorLeftUnit

theorem tensorLeftUnit_pair (V : Opens X) (a : O.1.obj (op V)) (x : L.Sections V) :
    L.tensorLeftUnit.hom.hom.app (op V) ((Line.free O).tensorPair L V a x) =
      L.action.smul V a x := tensorLift_pair (Line.free O) L (scalarPairing L) V a x

theorem tensorRightUnit_pair (V : Opens X) (x : L.Sections V) (a : O.1.obj (op V)) :
    L.tensorRightUnit.hom.hom.app (op V) (L.tensorPair (Line.free O) V x a) =
      L.action.smul V a x := by
  change L.tensorLeftUnit.hom.hom.app (op V)
    ((L.tensorSwap (Line.free O)).hom.app (op V) _) = _
  rw [tensorSwap_pair, tensorLeftUnit_pair]

/-- The triangle is an equality of all scalar-linear maps, proved on local
pure triples using the balancing law. -/
theorem tensor_triangle :
    (tensorAssociator L (Line.free O) M).hom ≫
      tensorMap L ((Line.free O).tensor M) (𝟙 L) M.tensorLeftUnit.hom =
    tensorMap (L.tensor (Line.free O)) M L.tensorRightUnit.hom (𝟙 M) := by
  apply tensor_left_hom_ext L (Line.free O) M
  intro V x a y
  change (tensorMap L ((Line.free O).tensor M) (𝟙 L) M.tensorLeftUnit.hom).hom.app (op V)
    ((tensorAssociator L (Line.free O) M).hom.hom.app (op V)
      ((L.tensor (Line.free O)).tensorPair M V (L.tensorPair (Line.free O) V x a) y)) = _
  rw [tensorAssociator_pair, tensorMap_pair, tensorLeftUnit_pair, tensorMap_pair, tensorRightUnit_pair]
  exact ((L.tensorPairing M).balanced V a x y).symm

theorem tensor_four_hom_ext (P : Line O) {Q : Action.{u,u,u} O}
    {f g : (((L.tensor M).tensor N).tensor P).action ⟶ Q}
    (h : ∀ V x y z w, f.hom.app (op V)
      (((L.tensor M).tensor N).tensorPair P V ((L.tensor M).tensorPair N V (L.tensorPair M V x y) z) w) =
      g.hom.app (op V)
      (((L.tensor M).tensor N).tensorPair P V ((L.tensor M).tensorPair N V (L.tensorPair M V x y) z) w)) :
    f = g := by
  apply tensor_left_hom_ext (L.tensor M) N P
  intro V s z w
  apply Q.sheaf.eq_of_locally_eq' (fun p => V ⊓ tensorOpen L M p) V
    (fun _ => homOfLE inf_le_left) (by
      intro x hx
      obtain ⟨p, hp⟩ := tensor_cover L M x
      exact Opens.mem_iSup.mpr ⟨p, hx, hp⟩)
  intro p
  change Q.restrict inf_le_left (f.hom.app (op V) _) = Q.restrict inf_le_left (g.hom.app (op V) _)
  rw [← f.naturality, ← g.naturality]
  change f.hom.app (op (V ⊓ tensorOpen L M p))
    ((((L.tensor M).tensor N).tensor P).action.restrict inf_le_left
      (((L.tensor M).tensor N).tensorPair P V ((L.tensor M).tensorPair N V s z) w)) = _
  rw [tensorPair_restrict, tensorPair_restrict]
  obtain ⟨x, y, hp⟩ := tensor_local_pure L M p (V ⊓ tensorOpen L M p) inf_le_right
    ((L.tensor M).action.restrict inf_le_left s)
  rw [← hp]
  exact h _ x y _ _

/-- Both routes around the associativity pentagon agree on local pure
quadruples and hence on all sections of the iterated tensor sheaf. -/
theorem tensor_pentagon (P : Line O) :
    (tensorAssociator (L.tensor M) N P).hom ≫ (tensorAssociator L M (N.tensor P)).hom =
    tensorMap ((L.tensor M).tensor N) P (tensorAssociator L M N).hom (𝟙 P) ≫
      (tensorAssociator L (M.tensor N) P).hom ≫
      tensorMap L ((M.tensor N).tensor P) (𝟙 L) (tensorAssociator M N P).hom := by
  apply tensor_four_hom_ext L M N P
  intro V x y z w
  change (tensorAssociator L M (N.tensor P)).hom.hom.app (op V)
    ((tensorAssociator (L.tensor M) N P).hom.hom.app (op V) _) =
    (tensorMap L ((M.tensor N).tensor P) (𝟙 L) (tensorAssociator M N P).hom).hom.app (op V)
      ((tensorAssociator L (M.tensor N) P).hom.hom.app (op V)
        ((tensorMap ((L.tensor M).tensor N) P (tensorAssociator L M N).hom (𝟙 P)).hom.app (op V) _))
  rw [tensorAssociator_pair, tensorAssociator_pair, tensorMap_pair,
    tensorAssociator_pair, tensorAssociator_pair, tensorMap_pair, tensorAssociator_pair]
  rfl

theorem tensorAssociator_naturality {L' M' N' : Line O}
    (f : L ⟶ L') (g : M ⟶ M') (h : N ⟶ N') :
    tensorMap (L.tensor M) N (tensorMap L M f g) h ≫ (tensorAssociator L' M' N').hom =
    (tensorAssociator L M N).hom ≫ tensorMap L (M.tensor N) f (tensorMap M N g h) := by
  apply tensor_left_hom_ext L M N
  intro V x y z
  change (tensorAssociator L' M' N').hom.hom.app (op V)
    ((tensorMap (L.tensor M) N (tensorMap L M f g) h).hom.app (op V) _) =
    (tensorMap L (M.tensor N) f (tensorMap M N g h)).hom.app (op V)
      ((tensorAssociator L M N).hom.hom.app (op V) _)
  rw [tensorMap_pair, tensorMap_pair, tensorAssociator_pair,
    tensorAssociator_pair, tensorMap_pair, tensorMap_pair]

theorem tensorSymmetry_naturality {L' M' : Line O} (f : L ⟶ L') (g : M ⟶ M') :
    tensorMap L M f g ≫ (L'.tensorSymmetry M').hom =
    (L.tensorSymmetry M).hom ≫ tensorMap M L g f := by
  apply tensor_hom_ext L M
  intro V x y
  change (L'.tensorSwap M').hom.app (op V) ((tensorMap L M f g).hom.app (op V) _) =
    (tensorMap M L g f).hom.app (op V) ((L.tensorSwap M).hom.app (op V) _)
  rw [tensorMap_pair, tensorSwap_pair, tensorSwap_pair, tensorMap_pair]

theorem tensorLeftUnit_naturality (f : L ⟶ M) :
    tensorMap (Line.free O) L (𝟙 (Line.free O)) f ≫ M.tensorLeftUnit.hom =
      L.tensorLeftUnit.hom ≫ f := by
  apply tensor_hom_ext (Line.free O) L
  intro V a x
  change M.tensorLeftUnit.hom.hom.app (op V)
    ((tensorMap (Line.free O) L (𝟙 (Line.free O)) f).hom.app (op V) _) =
    f.hom.app (op V) (L.tensorLeftUnit.hom.hom.app (op V) _)
  rw [tensorMap_pair, tensorLeftUnit_pair, tensorLeftUnit_pair]
  exact (f.map_smul V a x).symm

/-- The symmetry and associator satisfy the hexagon, with the given order of
factors retained by the section-level formulas. -/
theorem tensor_hexagon :
    (tensorAssociator L M N).hom ≫ (L.tensorSymmetry (M.tensor N)).hom ≫
      (tensorAssociator M N L).hom =
    tensorMap (L.tensor M) N (L.tensorSymmetry M).hom (𝟙 N) ≫
      (tensorAssociator M L N).hom ≫
      tensorMap M (L.tensor N) (𝟙 M) (L.tensorSymmetry N).hom := by
  apply tensor_left_hom_ext L M N
  intro V x y z
  change (tensorAssociator M N L).hom.hom.app (op V)
    ((L.tensorSwap (M.tensor N)).hom.app (op V)
      ((tensorAssociator L M N).hom.hom.app (op V) _)) =
    (tensorMap M (L.tensor N) (𝟙 M) (L.tensorSymmetry N).hom).hom.app (op V)
      ((tensorAssociator M L N).hom.hom.app (op V)
        ((tensorMap (L.tensor M) N (L.tensorSymmetry M).hom (𝟙 N)).hom.app (op V) _))
  rw [tensorAssociator_pair, tensorSwap_pair, tensorAssociator_pair, tensorMap_pair]
  change _ = (tensorMap M (L.tensor N) (𝟙 M) (L.tensorSymmetry N).hom).hom.app (op V)
    ((tensorAssociator M L N).hom.hom.app (op V)
      ((M.tensor L).tensorPair N V ((L.tensorSwap M).hom.app (op V) _) z))
  rw [tensorSwap_pair, tensorAssociator_pair, tensorMap_pair]
  exact congrArg (fun t => M.tensorPair (N.tensor L) V y t) (tensorSwap_pair L N V x z).symm

end CanonicalAssociativity

end Line
end BandLine

namespace BandScalarSheaf.Pairing
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{v} X}
    {L M N : Action.{u,v,w} O}

def onOpen (b : Pairing L M N) {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) : Pairing (L.onOpen hj) (M.onOpen hj) (N.onOpen hj) where
  app V := b.app (hj.functor.obj V)
  naturality h := b.naturality (hj.functor.map (homOfLE h)).le
  zero_left V := b.zero_left (hj.functor.obj V)
  zero_right V := b.zero_right (hj.functor.obj V)
  smul_left V := b.smul_left (hj.functor.obj V)
  smul_right V := b.smul_right (hj.functor.obj V)

/-- Direct image of a balanced pairing restricts its scalars through the
actual open-restriction morphism, as for the three action sheaves. -/
def openDirectImage {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (O : TopCat.Sheaf BandCat.{u} X)
    {L M N : Action.{u,u,u} (BandScalarSheaf.onOpen hj O)} (b : Pairing L M N) :
    Pairing (L.openDirectImage hj O) (M.openDirectImage hj O) (N.openDirectImage hj O) where
  app W := b.app ((Opens.map j).obj W)
  naturality h := b.naturality ((Opens.map j).map (homOfLE h)).le
  zero_left W := b.zero_left ((Opens.map j).obj W)
  zero_right W := b.zero_right ((Opens.map j).obj W)
  smul_left W a := b.smul_left ((Opens.map j).obj W) ((openRestrictionHom hj O).app (op W) a)
  smul_right W a := b.smul_right ((Opens.map j).obj W) ((openRestrictionHom hj O).app (op W) a)

end BandScalarSheaf.Pairing

namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
    (L M : Line O) {Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)

/-- Extend a native balanced pairing through the scalar-action adjunction. -/
def onOpenTensorLift {N : Action.{u,u,u} (BandScalarSheaf.onOpen hj O)}
    (b : Pairing (L.action.onOpen hj) (M.action.onOpen hj) N) :
    (L.tensor M).action.onOpen hj ⟶ N :=
  ((openRestrictionAdjunction hj O).homEquiv (L.tensor M).action N).symm
    (L.tensorLift M ((b.openDirectImage hj O).precomp (L.action.openUnit hj) (M.action.openUnit hj)))

theorem onOpenTensorLift_pair {N : Action.{u,u,u} (BandScalarSheaf.onOpen hj O)}
    (b : Pairing (L.action.onOpen hj) (M.action.onOpen hj) N)
    (V : Opens Y) (x : (L.onOpen hj).Sections V) (y : (M.onOpen hj).Sections V) :
    (L.onOpenTensorLift M hj b).hom.app (op V) (L.tensorPair M (hj.functor.obj V) x y) = b.app V x y := by
  change N.restrict (hj.isOpenMap.adjunction.unit.app V).le
    ((L.tensorLift M ((b.openDirectImage hj O).precomp (L.action.openUnit hj) (M.action.openUnit hj))).hom.app
      (op (hj.functor.obj V)) (L.tensorPair M (hj.functor.obj V) x y)) = _
  rw [tensorLift_pair]
  change N.restrict (hj.isOpenMap.adjunction.unit.app V).le
    (b.app ((Opens.map j).obj (hj.functor.obj V))
      (L.action.restrict (hj.isOpenMap.adjunction.counit.app (hj.functor.obj V)).le x)
      (M.action.restrict (hj.isOpenMap.adjunction.counit.app (hj.functor.obj V)).le y)) = _
  refine (b.naturality (hj.isOpenMap.adjunction.unit.app V).le _ _).trans ?_
  change b.app V
    (L.action.restrict (hj.functor.map (hj.isOpenMap.adjunction.unit.app V)).le
      (L.action.restrict (hj.isOpenMap.adjunction.counit.app (hj.functor.obj V)).le x))
    (M.action.restrict (hj.functor.map (hj.isOpenMap.adjunction.unit.app V)).le
      (M.action.restrict (hj.isOpenMap.adjunction.counit.app (hj.functor.obj V)).le y)) = _
  simp only [Action.restrict_restrict, Action.restrict_refl]

/-- Native pure tensors detect every linear map from the restricted tensor. -/
theorem onOpenTensor_hom_ext {N : Action.{u,u,u} (BandScalarSheaf.onOpen hj O)}
    {f g : (L.tensor M).action.onOpen hj ⟶ N}
    (h : ∀ V x y, f.hom.app (op V) (L.tensorPair M (hj.functor.obj V) x y) =
      g.hom.app (op V) (L.tensorPair M (hj.functor.obj V) x y)) : f = g := by
  apply ((openRestrictionAdjunction hj O).homEquiv (L.tensor M).action N).injective
  apply L.tensor_hom_ext M
  intro W x y
  change f.hom.app (op ((Opens.map j).obj W))
    ((L.tensor M).action.restrict (hj.isOpenMap.adjunction.counit.app W).le
      ((L.tensorPairing M).app W x y)) =
      g.hom.app (op ((Opens.map j).obj W))
        ((L.tensor M).action.restrict (hj.isOpenMap.adjunction.counit.app W).le
          ((L.tensorPairing M).app W x y))
  have hp := (L.tensorPairing M).naturality (hj.isOpenMap.adjunction.counit.app W).le x y
  exact (congrArg (fun t => f.hom.app (op ((Opens.map j).obj W)) t) hp).trans
    ((h _ _ _).trans (congrArg (fun t => g.hom.app (op ((Opens.map j).obj W)) t) hp).symm)

/-- Restriction retains the balanced universal property against arbitrary
pointed scalar-action sheaves on the native site. -/
def onOpenTensorUniversal (N : Action.{u,u,u} (BandScalarSheaf.onOpen hj O)) :
    ((L.tensor M).action.onOpen hj ⟶ N) ≃ Pairing (L.action.onOpen hj) (M.action.onOpen hj) N where
  toFun f := ((L.tensorPairing M).onOpen hj).postcomp f
  invFun := L.onOpenTensorLift M hj
  left_inv f := by
    apply L.onOpenTensor_hom_ext M hj
    intro V x y
    exact L.onOpenTensorLift_pair M hj _ V x y
  right_inv b := by
    apply Pairing.ext
    intro V x y
    exact L.onOpenTensorLift_pair M hj b V x y

/-- Tensor products commute with native restriction, with both inverse maps
derived from their balanced universal properties. -/
def tensorOnOpenIso : (L.onOpen hj).tensor (M.onOpen hj) ≅ (L.tensor M).onOpen hj where
  hom := (L.onOpen hj).tensorLift (M.onOpen hj) ((L.tensorPairing M).onOpen hj)
  inv := L.onOpenTensorLift M hj ((L.onOpen hj).tensorPairing (M.onOpen hj))
  hom_inv_id := by
    apply (L.onOpen hj).tensor_hom_ext (M.onOpen hj)
    intro V x y
    change (L.onOpenTensorLift M hj ((L.onOpen hj).tensorPairing (M.onOpen hj))).hom.app (op V)
      (((L.onOpen hj).tensorLift (M.onOpen hj) ((L.tensorPairing M).onOpen hj)).hom.app (op V)
        ((L.onOpen hj).tensorPair (M.onOpen hj) V x y)) = _
    rw [tensorLift_pair]
    exact L.onOpenTensorLift_pair M hj _ V x y
  inv_hom_id := by
    apply L.onOpenTensor_hom_ext M hj
    intro V x y
    change ((L.onOpen hj).tensorLift (M.onOpen hj) _).hom.app (op V)
      ((L.onOpenTensorLift M hj _).hom.app (op V) (L.tensorPair M (hj.functor.obj V) x y)) = _
    rw [onOpenTensorLift_pair]
    exact (L.onOpen hj).tensorLift_pair (M.onOpen hj) _ V x y

theorem tensorOnOpenIso_pair (V : Opens Y) (x : (L.onOpen hj).Sections V) (y : (M.onOpen hj).Sections V) :
    (L.tensorOnOpenIso M hj).hom.hom.app (op V) ((L.onOpen hj).tensorPair (M.onOpen hj) V x y) =
      L.tensorPair M (hj.functor.obj V) x y :=
  (L.onOpen hj).tensorLift_pair (M.onOpen hj) ((L.tensorPairing M).onOpen hj) V x y

theorem tensorOnOpenIso_inv_pair (V : Opens Y) (x : (L.onOpen hj).Sections V) (y : (M.onOpen hj).Sections V) :
    (L.tensorOnOpenIso M hj).inv.hom.app (op V) (L.tensorPair M (hj.functor.obj V) x y) =
      (L.onOpen hj).tensorPair (M.onOpen hj) V x y :=
  L.onOpenTensorLift_pair M hj ((L.onOpen hj).tensorPairing (M.onOpen hj)) V x y

theorem tensorOnOpenIso_naturality {L' M' : Line O} (f : L ⟶ L') (g : M ⟶ M') :
    (L.onOpen hj).tensorMap (M.onOpen hj) (f.onOpen hj) (g.onOpen hj) ≫
      (L'.tensorOnOpenIso M' hj).hom =
    (L.tensorOnOpenIso M hj).hom ≫ (L.tensorMap M f g).onOpen hj := by
  apply (L.onOpen hj).tensor_hom_ext (M.onOpen hj)
  intro V x y
  change (L'.tensorOnOpenIso M' hj).hom.hom.app (op V)
    (((L.onOpen hj).tensorMap (M.onOpen hj) (f.onOpen hj) (g.onOpen hj)).hom.app (op V)
      ((L.onOpen hj).tensorPair (M.onOpen hj) V x y)) =
    ((L.tensorMap M f g).onOpen hj).hom.app (op V)
      ((L.tensorOnOpenIso M hj).hom.hom.app (op V) ((L.onOpen hj).tensorPair (M.onOpen hj) V x y))
  rw [tensorMap_pair, tensorOnOpenIso_pair, tensorOnOpenIso_pair]
  exact (L.tensorMap_pair M f g (hj.functor.obj V) x y).symm

end BandLine.Line


namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i) (d e : LineData O U)
def tensorLocalLine (i : ι) : Line (BandScalarSheaf.onOpen (U i).isOpenEmbedding O) :=
  (d.obj.localLine d.property i).tensor (e.obj.localLine e.property i)
def tensorLocalIso (i : ι) :
    (((lineDescentFunctor cover).obj d).tensor ((lineDescentFunctor cover).obj e)).onOpen
      (U i).isOpenEmbedding ≅ tensorLocalLine d e i :=
  (((lineDescentFunctor cover).obj d).tensorOnOpenIso
      ((lineDescentFunctor cover).obj e) (U i).isOpenEmbedding).symm ≪≫
    (((lineDescentFunctor cover).obj d).onOpen (U i).isOpenEmbedding).tensorIso
      (((lineDescentFunctor cover).obj e).onOpen (U i).isOpenEmbedding)
      (d.obj.lineRecovery cover d.property i) (e.obj.lineRecovery cover e.property i)
/-- Native local tensor objects with overlap maps derived from the original data. -/
def tensorData : NativeOpenActionData O U :=
  (ofGlobal (((lineDescentFunctor cover).obj d).tensor ((lineDescentFunctor cover).obj e)).action).transport
    (fun i => (tensorLocalLine d e i).action) (fun i => Line.actionFunctor.mapIso (tensorLocalIso cover d e i))
theorem tensorData_regular : (tensorData cover d e).IsLocallyRegular :=
  fun i => (tensorLocalLine d e i).locally_free
def tensorLineData : LineData O U := ⟨tensorData cover d e, tensorData_regular cover d e⟩
/-- Descending the local tensors recovers the tensor of the descended lines. -/
def tensorDescentIso :
    ((lineDescentFunctor cover).obj d).tensor ((lineDescentFunctor cover).obj e) ≅
      (lineDescentFunctor cover).obj (tensorLineData cover d e) :=
  globalLineRecovery _ cover ≪≫
    (ofGlobal (((lineDescentFunctor cover).obj d).tensor ((lineDescentFunctor cover).obj e)).action).transportLineIso
      (fun i => (tensorLocalLine d e i).action) (fun i => Line.actionFunctor.mapIso (tensorLocalIso cover d e i))
      cover (ofGlobal_regular _)
theorem tensorLocalIso_pair (i : ι) (V : Opens (TopCat.of (U i)))
    (x : ((lineDescentFunctor cover).obj d).Sections ((U i).isOpenEmbedding.functor.obj V))
    (y : ((lineDescentFunctor cover).obj e).Sections ((U i).isOpenEmbedding.functor.obj V)) :
    (tensorLocalIso cover d e i).hom.hom.app (op V)
      (((lineDescentFunctor cover).obj d).tensorPair ((lineDescentFunctor cover).obj e)
        ((U i).isOpenEmbedding.functor.obj V) x y) =
    (d.obj.localLine d.property i).tensorPair (e.obj.localLine e.property i) V
      ((d.obj.lineRecovery cover d.property i).hom.hom.app (op V) x)
      ((e.obj.lineRecovery cover e.property i).hom.hom.app (op V) y) := by
  change (((((lineDescentFunctor cover).obj d).onOpen (U i).isOpenEmbedding).tensorMap
    (((lineDescentFunctor cover).obj e).onOpen (U i).isOpenEmbedding)
    (d.obj.lineRecovery cover d.property i).hom (e.obj.lineRecovery cover e.property i).hom).hom.app (op V))
    (((((lineDescentFunctor cover).obj d).tensorOnOpenIso
      ((lineDescentFunctor cover).obj e) (U i).isOpenEmbedding).inv.hom.app (op V)) _) = _
  rw [Line.tensorOnOpenIso_inv_pair, Line.tensorMap_pair]
  rfl
theorem tensorDescentIso_local (i : ι) :
    (tensorDescentIso cover d e).hom.onOpen (U i).isOpenEmbedding ≫
      ((tensorData cover d e).lineRecovery cover (tensorData_regular cover d e) i).hom =
    (tensorLocalIso cover d e i).hom := by
  let L := ((lineDescentFunctor cover).obj d).tensor ((lineDescentFunctor cover).obj e)
  let b := ofGlobal (U := U) L.action
  let A := fun i => (tensorLocalLine d e i).action
  let k : ∀ i, b.localAction i ≅ A i := fun i => Line.actionFunctor.mapIso (tensorLocalIso cover d e i)
  change ((globalLineRecovery L cover).hom.onOpen (U i).isOpenEmbedding ≫
    (b.transportLineIso A k cover (ofGlobal_regular L)).hom.onOpen (U i).isOpenEmbedding ≫
    (((b.transport A k).lineRecovery cover (b.transport_regular A k (ofGlobal_regular L)) i).hom :
      ((b.transport A k).action.onOpen (U i).isOpenEmbedding) ⟶ A i) :
      (L.action.onOpen (U i).isOpenEmbedding) ⟶ A i) = _
  have ht : ((b.transportLineIso A k cover (ofGlobal_regular L)).hom.onOpen (U i).isOpenEmbedding ≫
      ((b.transport A k).lineRecovery cover (b.transport_regular A k (ofGlobal_regular L)) i).hom :
      b.action.onOpen (U i).isOpenEmbedding ⟶ A i) =
      (b.recovery i).hom ≫ (k i).hom := b.transportLineIso_local A k cover (ofGlobal_regular L) i
  rw [ht, ← Category.assoc]
  exact (congrArg (fun a : L.action.onOpen (U i).isOpenEmbedding ⟶ b.localAction i =>
    a ≫ (k i).hom) (globalRecovery_local L.action cover i)).trans (Category.id_comp _)

end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i) {d e d' e' : LineData O U}
theorem tensorLocalIso_naturality (a : d ⟶ d') (b : e ⟶ e') (i : ι) :
    (((lineDescentFunctor cover).obj d).tensorMap ((lineDescentFunctor cover).obj e)
      ((lineDescentFunctor cover).map a) ((lineDescentFunctor cover).map b)).onOpen (U i).isOpenEmbedding ≫
      (tensorLocalIso cover d' e' i).hom =
    (tensorLocalIso cover d e i).hom ≫
      (d.obj.localLine d.property i).tensorMap (e.obj.localLine e.property i)
        (a.hom.localMap i) (b.hom.localMap i) := by
  apply ((lineDescentFunctor cover).obj d).onOpenTensor_hom_ext
    ((lineDescentFunctor cover).obj e) (U i).isOpenEmbedding
  intro V x y
  change (tensorLocalIso cover d' e' i).hom.hom.app (op V)
    (((((lineDescentFunctor cover).obj d).tensorMap ((lineDescentFunctor cover).obj e)
      ((lineDescentFunctor cover).map a) ((lineDescentFunctor cover).map b)).hom.app
      (op ((U i).isOpenEmbedding.functor.obj V)))
      (((lineDescentFunctor cover).obj d).tensorPair ((lineDescentFunctor cover).obj e)
        ((U i).isOpenEmbedding.functor.obj V) x y)) =
    (((d.obj.localLine d.property i).tensorMap (e.obj.localLine e.property i)
        (a.hom.localMap i) (b.hom.localMap i)).hom.app (op V))
      ((tensorLocalIso cover d e i).hom.hom.app (op V)
        (((lineDescentFunctor cover).obj d).tensorPair ((lineDescentFunctor cover).obj e)
          ((U i).isOpenEmbedding.functor.obj V) x y))
  rw [Line.tensorMap_pair, tensorLocalIso_pair, tensorLocalIso_pair, Line.tensorMap_pair]
  have ha := congrArg (fun f : (((lineDescentFunctor cover).obj d).onOpen (U i).isOpenEmbedding).action ⟶
    (d'.obj.localLine d'.property i).action => f.hom.app (op V) x) (lineRecovery_naturality cover a i)
  have hb := congrArg (fun f : (((lineDescentFunctor cover).obj e).onOpen (U i).isOpenEmbedding).action ⟶
    (e'.obj.localLine e'.property i).action => f.hom.app (op V) y) (lineRecovery_naturality cover b i)
  exact congrArg₂ ((d'.obj.localLine d'.property i).tensorPair (e'.obj.localLine e'.property i) V) ha hb
/-- Tensor every pair of compatible maps, including zero and nonunit maps. -/
def tensorDataMap (a : d ⟶ d') (b : e ⟶ e') : tensorData cover d e ⟶ tensorData cover d' e' := by
  unfold tensorData
  exact transportMap (fun i => (tensorLocalLine d e i).action) (fun i => (tensorLocalLine d' e' i).action)
    (fun i => Line.actionFunctor.mapIso (tensorLocalIso cover d e i))
    (fun i => Line.actionFunctor.mapIso (tensorLocalIso cover d' e' i))
    ((restrictionHomEquiv _ _ cover)
      (((lineDescentFunctor cover).obj d).tensorMap ((lineDescentFunctor cover).obj e)
        ((lineDescentFunctor cover).map a) ((lineDescentFunctor cover).map b)))
theorem tensorDataMap_local (a : d ⟶ d') (b : e ⟶ e') (i : ι) :
    (tensorDataMap cover a b).localMap i =
      (d.obj.localLine d.property i).tensorMap (e.obj.localLine e.property i)
        (a.hom.localMap i) (b.hom.localMap i) := by
  change (transportMap _ _ _ _ _).localMap i = _
  rw [transportMap_local, restrictionHomEquiv_local]
  change ((tensorLocalIso cover d e i).inv ≫
    (((lineDescentFunctor cover).obj d).tensorMap ((lineDescentFunctor cover).obj e)
      ((lineDescentFunctor cover).map a) ((lineDescentFunctor cover).map b)).onOpen (U i).isOpenEmbedding ≫
    (tensorLocalIso cover d' e' i).hom :
      tensorLocalLine d e i ⟶ tensorLocalLine d' e' i) = _
  rw [tensorLocalIso_naturality, Iso.inv_hom_id_assoc]
theorem tensorDataMap_id (d e : LineData O U) :
    tensorDataMap cover (𝟙 d) (𝟙 e) = 𝟙 (tensorData cover d e) := by
  apply Hom.ext
  intro i
  refine (tensorDataMap_local cover (𝟙 d) (𝟙 e) i).trans ?_
  have hd : ((𝟙 d : d ⟶ d).hom.localMap i : d.obj.localLine d.property i ⟶ d.obj.localLine d.property i) = 𝟙 _ := identity_local d.obj i
  have he : ((𝟙 e : e ⟶ e).hom.localMap i : e.obj.localLine e.property i ⟶ e.obj.localLine e.property i) = 𝟙 _ := identity_local e.obj i
  exact (congrArg₂ ((d.obj.localLine d.property i).tensorMap (e.obj.localLine e.property i)) hd he).trans
    (((d.obj.localLine d.property i).tensorMap_id (e.obj.localLine e.property i)).trans
      (identity_local (tensorData cover d e) i).symm)

theorem tensorDataMap_comp {d'' e'' : LineData O U}
    (a : d ⟶ d') (b : e ⟶ e') (c : d' ⟶ d'') (z : e' ⟶ e'') :
    tensorDataMap cover (a ≫ c) (b ≫ z) = tensorDataMap cover a b ≫ tensorDataMap cover c z := by
  apply Hom.ext
  intro i
  refine (tensorDataMap_local cover (a ≫ c) (b ≫ z) i).trans ?_
  have ha : ((a ≫ c : d ⟶ d'').hom.localMap i : d.obj.localLine d.property i ⟶ d''.obj.localLine d''.property i) =
      (a.hom.localMap i : d.obj.localLine d.property i ⟶ d'.obj.localLine d'.property i) ≫ c.hom.localMap i :=
    compose_local a.hom c.hom i
  have hb : ((b ≫ z : e ⟶ e'').hom.localMap i : e.obj.localLine e.property i ⟶ e''.obj.localLine e''.property i) =
      (b.hom.localMap i : e.obj.localLine e.property i ⟶ e'.obj.localLine e'.property i) ≫ z.hom.localMap i :=
    compose_local b.hom z.hom i
  refine (congrArg₂ ((d.obj.localLine d.property i).tensorMap (e.obj.localLine e.property i)) ha hb).trans ?_
  refine ((d.obj.localLine d.property i).tensorMap_comp (e.obj.localLine e.property i)
    (L' := d'.obj.localLine d'.property i) (M' := e'.obj.localLine e'.property i)
    (L'' := d''.obj.localLine d''.property i) (M'' := e''.obj.localLine e''.property i)
    (a.hom.localMap i) (b.hom.localMap i) (c.hom.localMap i) (z.hom.localMap i)).trans ?_
  exact (congrArg₂ (fun (f : tensorLocalLine d e i ⟶ tensorLocalLine d' e' i)
      (g : tensorLocalLine d' e' i ⟶ tensorLocalLine d'' e'' i) => f ≫ g)
      (tensorDataMap_local cover a b i).symm (tensorDataMap_local cover c z i).symm).trans
    (compose_local (tensorDataMap cover a b) (tensorDataMap cover c z) i).symm
end BandScalarSheaf.NativeOpenActionData


namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i) {d e d' e' : LineData O U}
def tensorLineDataMap (a : d ⟶ d') (b : e ⟶ e') :
    tensorLineData cover d e ⟶ tensorLineData cover d' e' :=
  ObjectProperty.homMk (tensorDataMap cover a b)
theorem tensorDescentIso_naturality (a : d ⟶ d') (b : e ⟶ e') :
    ((lineDescentFunctor cover).obj d).tensorMap ((lineDescentFunctor cover).obj e)
      ((lineDescentFunctor cover).map a) ((lineDescentFunctor cover).map b) ≫
      (tensorDescentIso cover d' e').hom =
    (tensorDescentIso cover d e).hom ≫ (lineDescentFunctor cover).map (tensorLineDataMap cover a b) :=
  transportGlobalIso_naturality cover (fun i => (tensorLocalLine d e i).action)
    (fun i => (tensorLocalLine d' e' i).action)
    (fun i => Line.actionFunctor.mapIso (tensorLocalIso cover d e i))
    (fun i => Line.actionFunctor.mapIso (tensorLocalIso cover d' e' i))
    (((lineDescentFunctor cover).obj d).tensorMap ((lineDescentFunctor cover).obj e)
      ((lineDescentFunctor cover).map a) ((lineDescentFunctor cover).map b))
end BandScalarSheaf.NativeOpenActionData

namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
    {L M L' M' N P N' P' : Line O}
theorem tensorMap_conjugate (a : L ⟶ L') (b : M ⟶ M')
    (f : L ≅ N) (g : M ≅ P) (f' : L' ≅ N') (g' : M' ≅ P') :
    L.tensorMap M a b ≫ L'.tensorMap M' f'.hom g'.hom =
      L.tensorMap M f.hom g.hom ≫ N.tensorMap P (f.inv ≫ a ≫ f'.hom) (g.inv ≫ b ≫ g'.hom) := by
  rw [← tensorMap_comp, ← tensorMap_comp]
  simp only [Iso.hom_inv_id_assoc]
end BandLine.Line

namespace BandScalarSheaf.NativeOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i)
theorem tensorLineDataMap_descent {d e d' e' : LineData O U} (a : d ⟶ d') (b : e ⟶ e') :
    (lineDescentFunctor cover).map (tensorLineDataMap cover a b) =
    (tensorDescentIso cover d e).inv ≫
      ((lineDescentFunctor cover).obj d).tensorMap ((lineDescentFunctor cover).obj e)
        ((lineDescentFunctor cover).map a) ((lineDescentFunctor cover).map b) ≫
      (tensorDescentIso cover d' e').hom := by
  rw [tensorDescentIso_naturality, Iso.inv_hom_id_assoc]
end BandScalarSheaf.NativeOpenActionData

namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
    (L M : Line O) {ι : Type u} (U : ι → Opens X)
    (cover : ∀ x : X, ∃ i, x ∈ U i)
    (a : ∀ i, Frame L.action (U i)) (b : ∀ i, Frame M.action (U i))
def tensorFrameOnCover (i : ι) : Frame (L.tensor M).action (U i) :=
  (((L.frameCocycle U a).product (M.frameCocycle U b)).frame i).mapIso
    (Line.actionFunctor.mapIso (L.tensorOfFrames M U cover a b).symm)

theorem tensorFrameOnCover_pair (i : ι) (V : Opens X) (h : V ≤ U i)
    (x : L.Sections V) (y : M.Sections V) :
    ((L.tensorFrameOnCover M U cover a b i).equiv V h).symm (L.tensorPair M V x y) =
      ((a i).equiv V h).symm x * ((b i).equiv V h).symm y := by
  change ((L.frameCocycle U a).product (M.frameCocycle U b)).coordinate i V h
    ((L.tensorOfFrames M U cover a b).hom.hom.app (op V) (L.tensorPair M V x y)) = _
  rw [tensorOfFrames_pair, Cocycle.pair_coordinate, frameCoordinates_coordinate,
    frameCoordinates_coordinate]
end BandLine.Line

namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
    (L M : Line O) {ι : Type u} (U : ι → Opens X)
    (cover : ∀ x : X, ∃ i, x ∈ U i)
    (a : ∀ i, Frame L.action (U i)) (b : ∀ i, Frame M.action (U i))
theorem tensorFrameOnCover_one (i : ι) (V : Opens X) (h : V ≤ U i) :
    (L.tensorFrameOnCover M U cover a b i).equiv V h 1 =
      L.tensorPair M V ((a i).equiv V h 1) ((b i).equiv V h 1) := by
  apply ((L.tensorFrameOnCover M U cover a b i).equiv V h).symm.injective
  rw [Equiv.symm_apply_apply, tensorFrameOnCover_pair, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, mul_one]

theorem tensorFrameOnCover_transition (i j : ι) (V : Opens X)
    (hi : V ≤ U i) (hj : V ≤ U j) :
    Frame.transitionUnit ((L.tensorFrameOnCover M U cover a b i).restrict hi)
      ((L.tensorFrameOnCover M U cover a b j).restrict hj) V le_rfl =
      Frame.transitionUnit ((a i).restrict hi) ((a j).restrict hj) V le_rfl *
      Frame.transitionUnit ((b i).restrict hi) ((b j).restrict hj) V le_rfl := by
  apply Units.ext
  simp only [Units.val_mul, Frame.transitionUnit_val]
  change ((L.tensorFrameOnCover M U cover a b i).equiv V hi).symm
    ((L.tensorFrameOnCover M U cover a b j).equiv V hj 1) = _
  rw [tensorFrameOnCover_one, tensorFrameOnCover_pair]
  rfl
end BandLine.Line

namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (L : Line O)
def dualFrame (i : X) : Frame L.dual.action (L.atlasOpen i) :=
  (L.frameCocycle L.atlasOpen L.atlasFrame).inverse.frame i

theorem dualEvaluation_pair (i : X) (V : Opens X) (hi : V ≤ L.atlasOpen i)
    (s : L.Sections V) (t : L.dual.Sections V) :
    L.dualEvaluation.hom.hom.app (op V) (L.tensorPair L.dual V s t) =
      ((L.atlasFrame i).equiv V hi).symm s * ((L.dualFrame i).equiv V hi).symm t := by
  let d := L.frameCocycle L.atlasOpen L.atlasFrame
  change (d.inverseProductIso L.atlas_cover).hom.hom.app (op V)
    ((d.tensorPresentation d.inverse L.atlas_cover).hom.hom.app (op V)
      ((L.tensorMap L.dual (L.frameRecovery L.atlasOpen L.atlasFrame L.atlas_cover).hom
        (𝟙 L.dual)).hom.app (op V) (L.tensorPair L.dual V s t))) = _
  rw [tensorMap_pair]
  change (d.inverseProductIso L.atlas_cover).hom.hom.app (op V)
    ((d.tensorPresentation d.inverse L.atlas_cover).hom.hom.app (op V)
      ((d.line L.atlas_cover).tensorPair (d.inverse.line L.atlas_cover) V
        (L.frameCoordinates L.atlasOpen L.atlasFrame V s) t)) = _
  rw [Cocycle.tensorPresentation_pair]
  have he := d.inverseProductIso_pair L.atlas_cover i V hi
    (d.coordinate i V hi (L.frameCoordinates L.atlasOpen L.atlasFrame V s))
    (d.inverse.coordinate i V hi t)
  rw [d.inFrame_coordinate, d.inverse.inFrame_coordinate] at he
  dsimp only [d] at he
  rw [frameCoordinates_coordinate] at he
  exact he
theorem dualEvaluation_inv_one (i : X) (V : Opens X) (hi : V ≤ L.atlasOpen i) :
    L.dualEvaluation.inv.hom.app (op V) (1 : O.obj.obj (op V)) = L.tensorPair L.dual V
      ((L.atlasFrame i).equiv V hi 1) ((L.dualFrame i).equiv V hi 1) := by
  have he := L.dualEvaluation_pair i V hi ((L.atlasFrame i).equiv V hi 1) ((L.dualFrame i).equiv V hi 1)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, mul_one] at he
  have hc := congrArg (L.dualEvaluation.inv.hom.app (op V)) he
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Action.Hom.hom L.dualEvaluation.hom_inv_id) (op V))
    (L.tensorPair L.dual V ((L.atlasFrame i).equiv V hi 1) ((L.dualFrame i).equiv V hi 1))
  exact hc.symm.trans h

def dualCoevaluation : Line.free O ⟶ L.dual.tensor L :=
  L.dualEvaluation.inv ≫ (L.tensorSymmetry L.dual).hom

theorem dualCoevaluation_one (i : X) (V : Opens X) (hi : V ≤ L.atlasOpen i) :
    L.dualCoevaluation.hom.app (op V) (1 : O.obj.obj (op V)) = L.dual.tensorPair L V
      ((L.dualFrame i).equiv V hi 1) ((L.atlasFrame i).equiv V hi 1) := by
  change (L.tensorSwap L.dual).hom.app (op V) (L.dualEvaluation.inv.hom.app (op V) (1 : O.obj.obj (op V))) = _
  rw [dualEvaluation_inv_one L i V hi, tensorSwap_pair]
theorem dualCoevaluation_scalar (i : X) (V : Opens X) (hi : V ≤ L.atlasOpen i)
    (a : O.obj.obj (op V)) :
    L.dualCoevaluation.hom.app (op V) a = L.dual.tensorPair L V
      ((L.dualFrame i).equiv V hi 1) ((L.atlasFrame i).equiv V hi a) := by
  have he := L.dualCoevaluation.map_smul V a (1 : O.obj.obj (op V))
  change L.dualCoevaluation.hom.app (op V) (a * 1) = _ at he
  rw [mul_one, dualCoevaluation_one L i V hi] at he
  refine he.trans ?_
  refine ((L.dual.tensorPairing L).smul_right V a ((L.dualFrame i).equiv V hi 1)
    ((L.atlasFrame i).equiv V hi 1)).symm.trans ?_
  exact congrArg (L.dual.tensorPair L V ((L.dualFrame i).equiv V hi 1))
    (((L.atlasFrame i).map_smul V hi a 1).symm.trans (congrArg ((L.atlasFrame i).equiv V hi) (mul_one a)))

theorem tensorAssociator_inv_pair (M N : Line O) (V : Opens X)
    (x : L.Sections V) (y : M.Sections V) (z : N.Sections V) :
    (tensorAssociator L M N).inv.hom.app (op V)
      (L.tensorPair (M.tensor N) V x (M.tensorPair N V y z)) =
      (L.tensor M).tensorPair N V (L.tensorPair M V x y) z := by
  have he := congrArg ((tensorAssociator L M N).inv.hom.app (op V))
    (tensorAssociator_pair L M N V x y z)
  have hi := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Action.Hom.hom (tensorAssociator L M N).hom_inv_id) (op V))
    ((L.tensor M).tensorPair N V (L.tensorPair M V x y) z)
  exact he.symm.trans hi

def dualTriangleLeft : L.tensor (Line.free O) ⟶ L :=
  L.tensorMap (Line.free O) (𝟙 L) L.dualCoevaluation ≫
    (tensorAssociator L L.dual L).inv ≫
    (L.tensor L.dual).tensorMap L L.dualEvaluation.hom (𝟙 L) ≫ L.tensorLeftUnit.hom

theorem dualTriangleLeft_local (i : X) (V : Opens X) (hi : V ≤ L.atlasOpen i)
    (s : L.Sections V) (a : O.obj.obj (op V)) :
    L.dualTriangleLeft.hom.app (op V) (L.tensorPair (Line.free O) V s a) = L.action.smul V a s := by
  change L.tensorLeftUnit.hom.hom.app (op V)
    (((L.tensor L.dual).tensorMap L L.dualEvaluation.hom (𝟙 L)).hom.app (op V)
      ((tensorAssociator L L.dual L).inv.hom.app (op V)
        ((L.tensorMap (Line.free O) (𝟙 L) L.dualCoevaluation).hom.app (op V)
          (L.tensorPair (Line.free O) V s a)))) = _
  rw [tensorMap_pair, dualCoevaluation_scalar L i V hi]
  change L.tensorLeftUnit.hom.hom.app (op V)
    (((L.tensor L.dual).tensorMap L L.dualEvaluation.hom (𝟙 L)).hom.app (op V)
      ((tensorAssociator L L.dual L).inv.hom.app (op V)
        (L.tensorPair (L.dual.tensor L) V s
          (L.dual.tensorPair L V ((L.dualFrame i).equiv V hi 1) ((L.atlasFrame i).equiv V hi a))))) = _
  rw [tensorAssociator_inv_pair, tensorMap_pair, tensorLeftUnit_pair, dualEvaluation_pair L i V hi,
    Equiv.symm_apply_apply, mul_one]
  apply ((L.atlasFrame i).equiv V hi).symm.injective
  change ((L.atlasFrame i).equiv V hi).symm
    (L.action.smul V (((L.atlasFrame i).equiv V hi).symm s) ((L.atlasFrame i).equiv V hi a)) = _
  rw [Frame.symm_smul, Equiv.symm_apply_apply, Frame.symm_smul, mul_comm]
theorem dual_triangle_left : L.dualTriangleLeft = L.tensorRightUnit.hom := by
  apply L.tensor_hom_ext (Line.free O)
  intro V s a
  apply L.action.sheaf.eq_of_locally_eq' (fun i => V ⊓ L.atlasOpen i) V
    (fun _ => homOfLE inf_le_left) (by
      intro x hx
      exact Opens.mem_iSup.mpr ⟨x, hx, L.mem_atlasOpen x⟩)
  intro i
  change L.action.restrict inf_le_left (L.dualTriangleLeft.hom.app (op V) _) =
    L.action.restrict inf_le_left (L.tensorRightUnit.hom.hom.app (op V) _)
  rw [← L.dualTriangleLeft.naturality, ← L.tensorRightUnit.hom.naturality, tensorPair_restrict,
    dualTriangleLeft_local L i _ inf_le_right, tensorRightUnit_pair]

def dualTriangleRight : (Line.free O).tensor L.dual ⟶ L.dual :=
  (Line.free O).tensorMap L.dual L.dualCoevaluation (𝟙 L.dual) ≫
    (tensorAssociator L.dual L L.dual).hom ≫
    L.dual.tensorMap (L.tensor L.dual) (𝟙 L.dual) L.dualEvaluation.hom ≫ L.dual.tensorRightUnit.hom

theorem dualTriangleRight_local (i : X) (V : Opens X) (hi : V ≤ L.atlasOpen i)
    (a : O.obj.obj (op V)) (t : L.dual.Sections V) :
    L.dualTriangleRight.hom.app (op V) ((Line.free O).tensorPair L.dual V a t) =
      L.dual.action.smul V a t := by
  change L.dual.tensorRightUnit.hom.hom.app (op V)
    ((L.dual.tensorMap (L.tensor L.dual) (𝟙 L.dual) L.dualEvaluation.hom).hom.app (op V)
      ((tensorAssociator L.dual L L.dual).hom.hom.app (op V)
        (((Line.free O).tensorMap L.dual L.dualCoevaluation (𝟙 L.dual)).hom.app (op V)
          ((Line.free O).tensorPair L.dual V a t)))) = _
  rw [tensorMap_pair, dualCoevaluation_scalar L i V hi, tensorAssociator_pair, tensorMap_pair,
    tensorRightUnit_pair, dualEvaluation_pair L i V hi, Equiv.symm_apply_apply]
  change L.dual.action.smul V (a * ((L.dualFrame i).equiv V hi).symm t)
    ((L.dualFrame i).equiv V hi 1) = _
  apply ((L.dualFrame i).equiv V hi).symm.injective
  rw [Frame.symm_smul, Equiv.symm_apply_apply, mul_one, Frame.symm_smul]

theorem dual_triangle_right : L.dualTriangleRight = L.dual.tensorLeftUnit.hom := by
  apply (Line.free O).tensor_hom_ext L.dual
  intro V a t
  apply L.dual.action.sheaf.eq_of_locally_eq' (fun i => V ⊓ L.atlasOpen i) V
    (fun _ => homOfLE inf_le_left) (by
      intro x hx
      exact Opens.mem_iSup.mpr ⟨x, hx, L.mem_atlasOpen x⟩)
  intro i
  change L.dual.action.restrict inf_le_left (L.dualTriangleRight.hom.app (op V) _) =
    L.dual.action.restrict inf_le_left (L.dual.tensorLeftUnit.hom.hom.app (op V) _)
  rw [← L.dualTriangleRight.naturality, ← L.dual.tensorLeftUnit.hom.naturality, tensorPair_restrict,
    dualTriangleRight_local L i _ inf_le_right, tensorLeftUnit_pair]
end BandLine.Line

namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
theorem tensorLeftUnit_inv_section (L : Line O) (V : Opens X) (s : L.Sections V) :
    L.tensorLeftUnit.inv.hom.app (op V) s =
      (Line.free O).tensorPair L V (1 : O.obj.obj (op V)) s := by
  have he := L.tensorLeftUnit_pair V (1 : O.obj.obj (op V)) s
  rw [L.action.one_smul] at he
  have hc := congrArg (L.tensorLeftUnit.inv.hom.app (op V)) he
  have hi := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Action.Hom.hom L.tensorLeftUnit.hom_inv_id) (op V))
    ((Line.free O).tensorPair L V (1 : O.obj.obj (op V)) s)
  exact hc.symm.trans hi

def dualMap {L M : Line O} (f : L ⟶ M) : M.dual ⟶ L.dual :=
  M.dual.tensorLeftUnit.inv ≫
    (Line.free O).tensorMap M.dual L.dualCoevaluation (𝟙 M.dual) ≫
    (tensorAssociator L.dual L M.dual).hom ≫
    L.dual.tensorMap (L.tensor M.dual) (𝟙 L.dual)
      (L.tensorMap M.dual f (𝟙 M.dual) ≫ M.dualEvaluation.hom) ≫
    L.dual.tensorRightUnit.hom

theorem dualMap_coefficient {L M : Line O} (f : L ⟶ M) (i j : X) (V : Opens X)
    (hi : V ≤ L.atlasOpen i) (hj : V ≤ M.atlasOpen j) (t : M.dual.Sections V) :
    ((L.dualFrame i).equiv V hi).symm ((dualMap f).hom.app (op V) t) =
      ((M.atlasFrame j).equiv V hj).symm (f.hom.app (op V) ((L.atlasFrame i).equiv V hi 1)) *
      ((M.dualFrame j).equiv V hj).symm t := by
  change ((L.dualFrame i).equiv V hi).symm
    (L.dual.tensorRightUnit.hom.hom.app (op V)
      ((L.dual.tensorMap (L.tensor M.dual) (𝟙 L.dual)
        (L.tensorMap M.dual f (𝟙 M.dual) ≫ M.dualEvaluation.hom)).hom.app (op V)
        ((tensorAssociator L.dual L M.dual).hom.hom.app (op V)
          (((Line.free O).tensorMap M.dual L.dualCoevaluation (𝟙 M.dual)).hom.app (op V)
            (M.dual.tensorLeftUnit.inv.hom.app (op V) t))))) = _
  rw [tensorLeftUnit_inv_section, tensorMap_pair, dualCoevaluation_one L i V hi,
    tensorAssociator_pair, tensorMap_pair, tensorRightUnit_pair]
  change ((L.dualFrame i).equiv V hi).symm
    (L.dual.action.smul V
      (M.dualEvaluation.hom.hom.app (op V)
        ((L.tensorMap M.dual f (𝟙 M.dual)).hom.app (op V)
          (L.tensorPair M.dual V ((L.atlasFrame i).equiv V hi 1) t)))
      ((L.dualFrame i).equiv V hi 1)) = _
  rw [tensorMap_pair, dualEvaluation_pair M j V hj, Frame.symm_smul, Equiv.symm_apply_apply, mul_one]
  rfl
theorem dualMap_id (L : Line O) : dualMap (𝟙 L) = 𝟙 L.dual := by
  apply Action.Hom.ext
  intro V t
  apply L.dual.action.sheaf.eq_of_locally_eq' (fun i => V ⊓ L.atlasOpen i) V
    (fun _ => homOfLE inf_le_left) (by
      intro x hx
      exact Opens.mem_iSup.mpr ⟨x, hx, L.mem_atlasOpen x⟩)
  intro i
  change L.dual.action.restrict inf_le_left ((dualMap (𝟙 L)).hom.app (op V) t) =
    L.dual.action.restrict inf_le_left t
  rw [← (dualMap (𝟙 L)).naturality]
  apply ((L.dualFrame i).equiv (V ⊓ L.atlasOpen i) inf_le_right).symm.injective
  rw [dualMap_coefficient (𝟙 L) i i _ inf_le_right inf_le_right]
  change ((L.atlasFrame i).equiv _ inf_le_right).symm
    ((L.atlasFrame i).equiv _ inf_le_right 1) * _ = _
  rw [Equiv.symm_apply_apply, one_mul]

theorem map_coefficient {L M : Line O} (f : L ⟶ M) {V : Opens X}
    (e : Frame L.action V) (d : Frame M.action V) (s : L.Sections V) :
    (d.equiv V le_rfl).symm (f.hom.app (op V) s) =
      (e.equiv V le_rfl).symm s * (d.equiv V le_rfl).symm (f.hom.app (op V) (e.equiv V le_rfl 1)) := by
  have h := RegularMap.apply_eq (f.inFrames e d) ((e.equiv V le_rfl).symm s)
  change (d.equiv V le_rfl).symm (f.hom.app (op V)
    (e.equiv V le_rfl ((e.equiv V le_rfl).symm s))) = _ at h
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem dualMap_comp {L M N : Line O} (f : L ⟶ M) (g : M ⟶ N) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f := by
  apply Action.Hom.ext
  intro V t
  let W := fun i : X => V ⊓ (L.atlasOpen i ⊓ M.atlasOpen i ⊓ N.atlasOpen i)
  have cover : V ≤ ⨆ i, W i := by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨x, hx, ⟨L.mem_atlasOpen x, M.mem_atlasOpen x⟩, N.mem_atlasOpen x⟩
  apply L.dual.action.sheaf.eq_of_locally_eq' W V (fun _ => homOfLE inf_le_left) cover
  intro i
  have hi : W i ≤ L.atlasOpen i := inf_le_right.trans (inf_le_left.trans inf_le_left)
  have hj : W i ≤ M.atlasOpen i := inf_le_right.trans (inf_le_left.trans inf_le_right)
  have hk : W i ≤ N.atlasOpen i := inf_le_right.trans inf_le_right
  change L.dual.action.restrict inf_le_left ((dualMap (f ≫ g)).hom.app (op V) t) =
    L.dual.action.restrict inf_le_left ((dualMap f).hom.app (op V) ((dualMap g).hom.app (op V) t))
  rw [← (dualMap (f ≫ g)).naturality, ← (dualMap f).naturality, ← (dualMap g).naturality]
  apply ((L.dualFrame i).equiv (W i) hi).symm.injective
  rw [dualMap_coefficient (f ≫ g) i i _ hi hk, dualMap_coefficient f i i _ hi hj,
    dualMap_coefficient g i i _ hj hk]
  have he := map_coefficient g ((M.atlasFrame i).restrict hj) ((N.atlasFrame i).restrict hk)
    (f.hom.app (op (W i)) ((L.atlasFrame i).equiv (W i) hi 1))
  change ((N.atlasFrame i).equiv (W i) hk).symm
    (g.hom.app (op (W i)) (f.hom.app (op (W i)) ((L.atlasFrame i).equiv (W i) hi 1))) = _ at he
  change ((N.atlasFrame i).equiv (W i) hk).symm
    (g.hom.app (op (W i)) (f.hom.app (op (W i)) ((L.atlasFrame i).equiv (W i) hi 1))) * _ = _
  rw [he]
  exact mul_assoc _ _ _
def dualFunctor : (Line O)ᵒᵖ ⥤ Line O where
  obj L := L.unop.dual
  map f := dualMap f.unop
  map_id L := dualMap_id L.unop
  map_comp f g := dualMap_comp g.unop f.unop

theorem dualMap_scalar (L : Line O) (a : O.obj.obj (op ⊤)) :
    dualMap (L.scalar a) = L.dual.scalar a := by
  apply Action.Hom.ext
  intro V t
  apply L.dual.action.sheaf.eq_of_locally_eq' (fun i => V ⊓ L.atlasOpen i) V
    (fun _ => homOfLE inf_le_left) (by
      intro x hx
      exact Opens.mem_iSup.mpr ⟨x, hx, L.mem_atlasOpen x⟩)
  intro i
  change L.dual.action.restrict inf_le_left ((dualMap (L.scalar a)).hom.app (op V) t) =
    L.dual.action.restrict inf_le_left ((L.dual.scalar a).hom.app (op V) t)
  rw [← (dualMap (L.scalar a)).naturality, ← (L.dual.scalar a).naturality]
  apply ((L.dualFrame i).equiv (V ⊓ L.atlasOpen i) inf_le_right).symm.injective
  rw [dualMap_coefficient (L.scalar a) i i _ inf_le_right inf_le_right]
  change ((L.atlasFrame i).equiv _ inf_le_right).symm
    (L.action.smul _ (O.obj.map (homOfLE le_top).op a) ((L.atlasFrame i).equiv _ inf_le_right 1)) * _ =
    ((L.dualFrame i).equiv _ inf_le_right).symm
      (L.dual.action.smul _ (O.obj.map (homOfLE le_top).op a) _)
  rw [Frame.symm_smul, Equiv.symm_apply_apply, mul_one, Frame.symm_smul]

theorem dualMap_zero (L M : Line O) :
    dualMap (Action.Hom.zero L.action M.action) = Action.Hom.zero M.dual.action L.dual.action := by
  apply Action.Hom.ext
  intro V t
  let W := fun i : X => V ⊓ (L.atlasOpen i ⊓ M.atlasOpen i)
  apply L.dual.action.sheaf.eq_of_locally_eq' W V (fun _ => homOfLE inf_le_left) (by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨x, hx, L.mem_atlasOpen x, M.mem_atlasOpen x⟩)
  intro i
  have hi : W i ≤ L.atlasOpen i := inf_le_right.trans inf_le_left
  have hj : W i ≤ M.atlasOpen i := inf_le_right.trans inf_le_right
  change L.dual.action.restrict inf_le_left ((dualMap (Action.Hom.zero L.action M.action)).hom.app (op V) t) =
    L.dual.action.restrict inf_le_left ((Action.Hom.zero M.dual.action L.dual.action).hom.app (op V) t)
  rw [← (dualMap (Action.Hom.zero L.action M.action)).naturality,
    ← (Action.Hom.zero M.dual.action L.dual.action).naturality]
  apply ((L.dualFrame i).equiv (W i) hi).symm.injective
  rw [dualMap_coefficient (Action.Hom.zero L.action M.action) i i _ hi hj]
  change ((M.atlasFrame i).equiv (W i) hj).symm (M.action.zero (W i)) * _ =
    ((L.dualFrame i).equiv (W i) hi).symm (L.dual.action.zero (W i))
  rw [Frame.symm_zero, zero_mul, Frame.symm_zero]
theorem dualEvaluation_naturality {L M : Line O} (f : L ⟶ M) :
    L.tensorMap M.dual (𝟙 L) (dualMap f) ≫ L.dualEvaluation.hom =
      L.tensorMap M.dual f (𝟙 M.dual) ≫ M.dualEvaluation.hom := by
  apply L.tensor_hom_ext M.dual
  intro V s t
  let W := fun i : X => V ⊓ (L.atlasOpen i ⊓ M.atlasOpen i)
  apply (Line.free O).action.sheaf.eq_of_locally_eq' W V (fun _ => homOfLE inf_le_left) (by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨x, hx, L.mem_atlasOpen x, M.mem_atlasOpen x⟩)
  intro i
  have hi : W i ≤ L.atlasOpen i := inf_le_right.trans inf_le_left
  have hj : W i ≤ M.atlasOpen i := inf_le_right.trans inf_le_right
  change (Line.free O).action.restrict inf_le_left
    ((L.tensorMap M.dual (𝟙 L) (dualMap f) ≫ L.dualEvaluation.hom).hom.app (op V) _) =
    (Line.free O).action.restrict inf_le_left
    ((L.tensorMap M.dual f (𝟙 M.dual) ≫ M.dualEvaluation.hom).hom.app (op V) _)
  rw [← (L.tensorMap M.dual (𝟙 L) (dualMap f) ≫ L.dualEvaluation.hom).naturality,
    ← (L.tensorMap M.dual f (𝟙 M.dual) ≫ M.dualEvaluation.hom).naturality, tensorPair_restrict]
  change L.dualEvaluation.hom.hom.app (op (W i))
    ((L.tensorMap M.dual (𝟙 L) (dualMap f)).hom.app (op (W i)) _) =
    M.dualEvaluation.hom.hom.app (op (W i))
      ((L.tensorMap M.dual f (𝟙 M.dual)).hom.app (op (W i)) _)
  rw [tensorMap_pair, tensorMap_pair, dualEvaluation_pair L i _ hi, dualEvaluation_pair M i _ hj,
    dualMap_coefficient f i i _ hi hj]
  change ((L.atlasFrame i).equiv (W i) hi).symm (L.action.restrict inf_le_left s) *
    (((M.atlasFrame i).equiv (W i) hj).symm (f.hom.app (op (W i)) ((L.atlasFrame i).equiv (W i) hi 1)) *
      ((M.dualFrame i).equiv (W i) hj).symm (M.dual.action.restrict inf_le_left t)) =
    ((M.atlasFrame i).equiv (W i) hj).symm (f.hom.app (op (W i)) (L.action.restrict inf_le_left s)) * _
  have he := map_coefficient f ((L.atlasFrame i).restrict hi) ((M.atlasFrame i).restrict hj)
    (L.action.restrict (show W i ≤ V from inf_le_left) s)
  change ((M.atlasFrame i).equiv (W i) hj).symm (f.hom.app (op (W i)) (L.action.restrict inf_le_left s)) = _ at he
  rw [he]
  exact (mul_assoc _ _ _).symm
end BandLine.Line

namespace BandLine.Line
variable {Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
def inverseComparisonToDual (L B : Line O) (e : L.tensor B ≅ Line.free O) : B ≅ L.dual :=
  B.tensorLeftUnit.symm ≪≫
    ((Line.free O).tensorIso B ((L.tensorSymmetry L.dual).symm ≪≫ L.dualEvaluation).symm (Iso.refl B)) ≪≫
    tensorAssociator L.dual L B ≪≫
    L.dual.tensorIso (L.tensor B) (Iso.refl L.dual) e ≪≫ L.dual.tensorRightUnit

theorem inverseComparisonToDual_coefficient (L B : Line O) (e : L.tensor B ≅ Line.free O)
    (i : Y) (V : Opens Y) (hi : V ≤ L.atlasOpen i) (t : B.Sections V) :
    ((L.dualFrame i).equiv V hi).symm
      ((inverseComparisonToDual L B e).hom.hom.app (op V) t) =
    e.hom.hom.app (op V) (L.tensorPair B V ((L.atlasFrame i).equiv V hi 1) t) := by
  change ((L.dualFrame i).equiv V hi).symm
    (L.dual.tensorRightUnit.hom.hom.app (op V)
      ((L.dual.tensorMap (L.tensor B) (𝟙 L.dual) e.hom).hom.app (op V)
        ((tensorAssociator L.dual L B).hom.hom.app (op V)
          (((Line.free O).tensorMap B L.dualCoevaluation (𝟙 B)).hom.app (op V)
            (B.tensorLeftUnit.inv.hom.app (op V) t))))) = _
  rw [tensorLeftUnit_inv_section, tensorMap_pair, dualCoevaluation_one L i V hi,
    tensorAssociator_pair, tensorMap_pair, tensorRightUnit_pair]
  change ((L.dualFrame i).equiv V hi).symm
    (L.dual.action.smul V
      (e.hom.hom.app (op V) (L.tensorPair B V ((L.atlasFrame i).equiv V hi 1) t))
      ((L.dualFrame i).equiv V hi 1)) = _
  rw [Frame.symm_smul, Equiv.symm_apply_apply, mul_one]
theorem inverseComparisonToDual_evaluation_local (L B : Line O) (e : L.tensor B ≅ Line.free O)
    (i : Y) (V : Opens Y) (hi : V ≤ L.atlasOpen i) (s : L.Sections V) (t : B.Sections V) :
    (L.tensorMap B (𝟙 L) (inverseComparisonToDual L B e).hom ≫ L.dualEvaluation.hom).hom.app (op V)
      (L.tensorPair B V s t) = e.hom.hom.app (op V) (L.tensorPair B V s t) := by
  change L.dualEvaluation.hom.hom.app (op V)
    ((L.tensorMap B (𝟙 L) (inverseComparisonToDual L B e).hom).hom.app (op V) _) = _
  rw [tensorMap_pair, dualEvaluation_pair L i V hi, inverseComparisonToDual_coefficient]
  change ((L.atlasFrame i).equiv V hi).symm s * _ = _
  have hs : s = L.action.smul V (((L.atlasFrame i).equiv V hi).symm s)
      ((L.atlasFrame i).equiv V hi 1) := by
    rw [← Frame.map_smul, mul_one, Equiv.apply_symm_apply]
  have ht := (L.tensorPairing B).smul_left V
    (((L.atlasFrame i).equiv V hi).symm s) ((L.atlasFrame i).equiv V hi 1) t
  exact (e.hom.map_smul V _ _).symm.trans
    ((congrArg (e.hom.hom.app (op V)) ht.symm).trans
      (congrArg (fun z => e.hom.hom.app (op V) (L.tensorPair B V z t)) hs.symm))

theorem inverseComparisonToDual_evaluation (L B : Line O) (e : L.tensor B ≅ Line.free O) :
    L.tensorMap B (𝟙 L) (inverseComparisonToDual L B e).hom ≫ L.dualEvaluation.hom = e.hom := by
  apply L.tensor_hom_ext B
  intro V s t
  apply (Line.free O).action.sheaf.eq_of_locally_eq' (fun i => V ⊓ L.atlasOpen i) V
    (fun _ => homOfLE inf_le_left) (by
      intro x hx
      exact Opens.mem_iSup.mpr ⟨x, hx, L.mem_atlasOpen x⟩)
  intro i
  change (Line.free O).action.restrict inf_le_left
    ((L.tensorMap B (𝟙 L) (inverseComparisonToDual L B e).hom ≫ L.dualEvaluation.hom).hom.app (op V) _) =
    (Line.free O).action.restrict inf_le_left (e.hom.hom.app (op V) _)
  rw [← (L.tensorMap B (𝟙 L) (inverseComparisonToDual L B e).hom ≫ L.dualEvaluation.hom).naturality,
    ← e.hom.naturality, tensorPair_restrict, inverseComparisonToDual_evaluation_local L B e i _ inf_le_right]
theorem dual_hom_ext (L B : Line O) {a b : B ⟶ L.dual}
    (h : L.tensorMap B (𝟙 L) a ≫ L.dualEvaluation.hom =
      L.tensorMap B (𝟙 L) b ≫ L.dualEvaluation.hom) : a = b := by
  apply Action.Hom.ext
  intro V t
  apply L.dual.action.sheaf.eq_of_locally_eq' (fun i => V ⊓ L.atlasOpen i) V
    (fun _ => homOfLE inf_le_left) (by
      intro x hx
      exact Opens.mem_iSup.mpr ⟨x, hx, L.mem_atlasOpen x⟩)
  intro i
  change L.dual.action.restrict inf_le_left (a.hom.app (op V) t) =
    L.dual.action.restrict inf_le_left (b.hom.app (op V) t)
  rw [← a.naturality, ← b.naturality]
  apply ((L.dualFrame i).equiv (V ⊓ L.atlasOpen i) inf_le_right).symm.injective
  have he := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Action.Hom.hom h) (op (V ⊓ L.atlasOpen i)))
    (L.tensorPair B (V ⊓ L.atlasOpen i)
      ((L.atlasFrame i).equiv _ inf_le_right 1) (B.action.restrict inf_le_left t))
  change L.dualEvaluation.hom.hom.app _ ((L.tensorMap B (𝟙 L) a).hom.app _ _) =
    L.dualEvaluation.hom.hom.app _ ((L.tensorMap B (𝟙 L) b).hom.app _ _) at he
  rw [tensorMap_pair, tensorMap_pair, dualEvaluation_pair L i _ inf_le_right,
    dualEvaluation_pair L i _ inf_le_right] at he
  change ((L.atlasFrame i).equiv _ inf_le_right).symm
    ((L.atlasFrame i).equiv _ inf_le_right 1) * _ =
    ((L.atlasFrame i).equiv _ inf_le_right).symm ((L.atlasFrame i).equiv _ inf_le_right 1) * _ at he
  simpa only [Equiv.symm_apply_apply, one_mul] using he
end BandLine.Line

namespace BandLine.Line
variable {X : TopCat.{u}} {R : TopCat.Sheaf BandCat.{u} X}
theorem dualEvaluation_map_pair {L M : Line R} (a : L ⟶ M)
    (V : Opens X) (s : L.Sections V) (t : M.dual.Sections V) :
    L.dualEvaluation.hom.hom.app (op V)
      (L.tensorPair L.dual V s ((dualMap a).hom.app (op V) t)) =
    M.dualEvaluation.hom.hom.app (op V)
      (M.tensorPair M.dual V (a.hom.app (op V) s) t) := by
  have he := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Action.Hom.hom (dualEvaluation_naturality a)) (op V))
    (L.tensorPair M.dual V s t)
  change L.dualEvaluation.hom.hom.app _ ((L.tensorMap M.dual (𝟙 _) (dualMap a)).hom.app _ _) =
    M.dualEvaluation.hom.hom.app _ ((L.tensorMap M.dual a (𝟙 _)).hom.app _ _) at he
  rw [tensorMap_pair, tensorMap_pair] at he
  exact he

end BandLine.Line
