import Applications.Geometry.BandScalarSheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Locally regular band lines and their exact nullity

Only local frames are primitive. Finite nullity is witnessed on neighborhoods
and recovered exactly in every frame; no fusion closure is taken.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TopologicalSpace Opposite
open Applications.Matroid.Coefficients BandScalarSheaf
universe u v

namespace BandLine
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X)

/-- A line over a band sheaf, with no distinguished global frame. -/
structure Line where
  action : Action.{u,u,u} O
  locally_free (x : X) : ∃ U : Opens X, x ∈ U ∧ Nonempty (Frame action U)

variable {O}
namespace Line

abbrev Sections (L : Line O) (U : Opens X) := L.action.Sections U
abbrev Hom (L M : Line O) := Action.Hom L.action M.action

instance : Category (Line O) where
  Hom := Hom
  id L := Action.Hom.id L.action
  comp f g := Action.Hom.comp g f
  id_comp _ := Action.Hom.ext fun _ _ => rfl
  comp_id _ := Action.Hom.ext fun _ _ => rfl
  assoc _ _ _ := Action.Hom.ext fun _ _ => rfl

/-- Forget local regularity while retaining every pointed scalar-linear map. -/
def actionFunctor : Line O ⥤ Action.{u,u,u} O where
  obj L := L.action
  map a := a
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The free line exists over every scalar sheaf, including the empty base. -/
def free (O : TopCat.Sheaf BandCat.{u} X) : Line O where
  action := regular O
  locally_free _x := ⟨⊤, trivial, ⟨regularFrame O ⊤⟩⟩

/-- Pointwise neighborhood witnesses define finite nullity. -/
def Null (L : Line O) {U : Opens X} (s : Multiset (L.Sections U)) : Prop :=
  ∀ x ∈ U, ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧
    ∃ e : Frame L.action V,
      IsNull ((s.map (L.action.restrict h)).map (e.equiv V le_rfl).symm)

/-- Nullity of scalar sections is local on any ordinary open cover. -/
theorem scalar_null_of_cover {ι : Type u} (V : ι → Opens X) (U : Opens X)
    (h : ∀ i, V i ≤ U) (cover : ∀ x ∈ U, ∃ i, x ∈ V i)
    (s : Multiset (O.1.obj (op U)))
    (hs : ∀ i, IsNull (s.map (fun a => O.1.map (homOfLE (h i)).op a))) : IsNull s := by
  have he : (⨆ i, V i) = U := le_antisymm (iSup_le h) (by
    intro x hx
    obtain ⟨i, hi⟩ := cover x hx
    exact Opens.mem_iSup.mpr ⟨i, hi⟩)
  subst U
  exact (BandSpace.ofSheaf O).locality V s hs

theorem null_iff_frame (L : Line O) {U : Opens X} (e : Frame L.action U)
    (s : Multiset (L.Sections U)) :
    L.Null s ↔ IsNull (s.map (e.equiv U le_rfl).symm) := by
  constructor
  · intro hs
    choose V h hxV f hf using fun x : U => hs x x.property
    apply scalar_null_of_cover V U h (fun x hx => ⟨⟨x,hx⟩, hxV ⟨x,hx⟩⟩)
    intro x
    have hn := ((e.restrict (h x)).null_iff (f x) (V x) le_rfl
      (s.map (L.action.restrict (h x)))).mpr (hf x)
    convert hn using 1
    simp only [Multiset.map_map]
    congr 1
    funext a
    exact (e.symm_naturality (h x) le_rfl a).symm
  · intro hs x hx
    refine ⟨U, le_rfl, hx, e, ?_⟩
    simpa only [Multiset.map_map, Function.comp_def, Action.restrict_refl] using hs

theorem null_restrict (L : Line O) {U V : Opens X} (h : V ≤ U)
    {s : Multiset (L.Sections U)} (hs : L.Null s) :
    L.Null (s.map (L.action.restrict h)) := by
  intro x hx
  obtain ⟨W, k, hxW, e, he⟩ := hs x (h hx)
  let T := V ⊓ W
  refine ⟨T, inf_le_left, ⟨hx, hxW⟩, e.restrict inf_le_right, ?_⟩
  have hn := (O.1.map (homOfLE (show T ≤ W from inf_le_right)).op).map_null he
  convert hn using 1
  simp only [Multiset.map_map]
  congr 1
  funext a
  change (e.equiv T _).symm
    (L.action.restrict inf_le_left (L.action.restrict h a)) =
      O.1.map (homOfLE (show T ≤ W from inf_le_right)).op
        ((e.equiv W le_rfl).symm (L.action.restrict k a))
  rw [← e.symm_naturality inf_le_right le_rfl, Action.restrict_restrict,
    Action.restrict_restrict]

theorem null_of_cover (L : Line O) {ι : Type u} (V : ι → Opens X) (U : Opens X)
    (h : ∀ i, V i ≤ U) (cover : ∀ x ∈ U, ∃ i, x ∈ V i)
    (s : Multiset (L.Sections U))
    (hs : ∀ i, L.Null (s.map (L.action.restrict (h i)))) : L.Null s := by
  intro x hx
  obtain ⟨i, hi⟩ := cover x hx
  obtain ⟨W, k, hxW, e, he⟩ := hs i x hi
  refine ⟨W, k.trans (h i), hxW, e, ?_⟩
  simpa only [Multiset.map_map, Function.comp_def, Action.restrict_restrict] using he

/-- Every point of an open has a frame neighborhood inside that open. -/
theorem exists_frame (L : Line O) {U : Opens X} (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (_h : V ≤ U), x ∈ V ∧ Nonempty (Frame L.action V) := by
  obtain ⟨W, hxW, ⟨e⟩⟩ := L.locally_free x
  exact ⟨U ⊓ W, inf_le_left, ⟨hx, hxW⟩, ⟨e.restrict inf_le_right⟩⟩

/-- Linear maps preserve the derived nullity, including nonunit and zero maps. -/
theorem map_null {L M : Line O} (f : L ⟶ M) {U : Opens X}
    {s : Multiset (L.Sections U)} (hs : L.Null s) :
    M.Null (s.map (f.hom.app (op U))) := by
  intro x hx
  obtain ⟨V, hV, hxV, e, he⟩ := hs x hx
  obtain ⟨W, hW, hxW, ⟨d⟩⟩ := M.exists_frame x hxV
  let e' := e.restrict hW
  have hn := (L.null_iff_frame e' (s.map (L.action.restrict (hW.trans hV)))).mp
    (L.null_restrict (hW.trans hV) hs)
  have hm := (f.inFrames e' d).map_null hn
  refine ⟨W, hW.trans hV, hxW, d, ?_⟩
  convert hm using 1
  simp only [Multiset.map_map]
  congr 1
  funext a
  change (d.equiv W le_rfl).symm
    (M.action.restrict (hW.trans hV) (f.hom.app (op U) a)) =
    (d.equiv W le_rfl).symm (f.hom.app (op W)
      (e'.equiv W le_rfl ((e'.equiv W le_rfl).symm (L.action.restrict _ a))))
  rw [Equiv.apply_symm_apply, f.naturality]

/-- Isomorphisms reflect finite nullity by their inverse linear map. -/
theorem null_iff_iso {L M : Line O} (e : L ≅ M) {U : Opens X}
    (s : Multiset (L.Sections U)) :
    L.Null s ↔ M.Null (s.map (e.hom.hom.app (op U))) := by
  constructor
  · exact map_null e.hom
  · intro hs
    have h := map_null e.inv hs
    have hi : ∀ x, e.inv.hom.app (op U) (e.hom.hom.app (op U) x) = x := by
      intro x
      exact congrArg (fun f : L ⟶ L => f.hom.app (op U) x) e.hom_inv_id
    simpa only [Multiset.map_map, Function.comp_def, hi, Multiset.map_id'] using h

/-- The zero map is available in the ambient category of lines. -/
def zeroHom (L M : Line O) : L ⟶ M := Action.Hom.zero L.action M.action

theorem free_null_iff {U : Opens X} (s : Multiset ((free O).Sections U)) :
    (free O).Null s ↔ @IsNull (O.1.obj (op U)) inferInstance s := by
  have h := (free O).null_iff_frame (regularFrame O U) s
  change (free O).Null s ↔ @IsNull (O.1.obj (op U)) _ (s.map id) at h
  simpa only [Multiset.map_id] using h

/-- Restrict the line and its local frames to a native open subspace. -/
def onOpen (L : Line O) {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) : Line (BandScalarSheaf.onOpen hj O) where
  action := L.action.onOpen hj
  locally_free x := by
    obtain ⟨U, hx, ⟨e⟩⟩ := L.locally_free (j x)
    refine ⟨(Opens.map j).obj U, hx, ⟨e.onOpen hj _ ?_⟩⟩
    rintro y ⟨z, hz, rfl⟩
    exact hz

/-- Native restriction preserves and reflects exact finite nullity on the
ambient image open. Neither fusion nor cancellation is introduced. -/
theorem null_onOpen_iff (L : Line O) {Y : TopCat.{u}} {j : Y ⟶ X}
    (hj : Topology.IsOpenEmbedding j) (V : Opens Y)
    (s : Multiset ((L.onOpen hj).Sections V)) :
    (L.onOpen hj).Null s ↔ L.Null (U := hj.functor.obj V) s := by
  constructor
  · intro hs x hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨T, hT, hyT, ⟨e⟩⟩ := L.exists_frame (j y) (show j y ∈ hj.functor.obj V from ⟨y, hy, rfl⟩)
    let P := (Opens.map j).obj T
    have hP : P ≤ V := openPre_le_of_le_image hj hT
    have hc : hj.functor.obj P ≤ T := (hj.isOpenMap.adjunction.counit.app T).le
    have hb : T ≤ hj.functor.obj P := (openImagePreEq hj T
      (hT.trans (hj.functor.map (homOfLE le_top)).le)).ge
    have hn := ((L.onOpen hj).null_iff_frame (e.onOpen hj P hc) _).mp
      ((L.onOpen hj).null_restrict hP hs)
    refine ⟨T, hT, hyT, e, ?_⟩
    have hn' := (O.1.map (homOfLE hb).op).map_null hn
    convert hn' using 1
    simp only [Multiset.map_map]
    congr 1
    funext a
    change (e.equiv T le_rfl).symm (L.action.restrict hT a) =
      O.1.map (homOfLE hb).op
        ((e.equiv (hj.functor.obj P) hc).symm (L.action.restrict (hj.functor.map (homOfLE hP)).le a))
    rw [← e.symm_naturality hb hc, Action.restrict_restrict]
  · intro hs y hy
    obtain ⟨T, hT, hyT, e, hn⟩ := hs (j y) ⟨y, hy, rfl⟩
    let P := (Opens.map j).obj T
    have hP : P ≤ V := openPre_le_of_le_image hj hT
    have hc : hj.functor.obj P ≤ T := (hj.isOpenMap.adjunction.counit.app T).le
    refine ⟨P, hP, hyT, e.onOpen hj P hc, ?_⟩
    change IsNull ((s.map (L.action.restrict (hj.functor.map (homOfLE hP)).le)).map
      (e.equiv (hj.functor.obj P) hc).symm)
    have hn' := (O.1.map (homOfLE hc).op).map_null hn
    convert hn' using 1
    simp only [Multiset.map_map]
    congr 1
    funext a
    change (e.equiv (hj.functor.obj P) hc).symm
      (L.action.restrict (hj.functor.map (homOfLE hP)).le a) =
      O.1.map (homOfLE hc).op ((e.equiv T le_rfl).symm (L.action.restrict hT a))
    rw [← e.symm_naturality hc le_rfl, Action.restrict_restrict]

/-- A section is a frame when it is the image of 1 under a full scalar
trivialization on that open. This does not choose a frame of the line globally. -/
def IsFrameSection (L : Line O) {U : Opens X} (s : L.Sections U) : Prop :=
  ∃ e : Frame L.action U, e.equiv U le_rfl 1 = s

theorem isFrameSection_iff_unit (L : Line O) {U : Opens X} (e : Frame L.action U)
    (s : L.Sections U) : L.IsFrameSection s ↔ IsUnit ((e.equiv U le_rfl).symm s) := by
  constructor
  · rintro ⟨d, rfl⟩
    exact e.transition_isUnit d U le_rfl
  · rintro ⟨a, ha⟩
    refine ⟨e.scale a, ?_⟩
    rw [e.scale_one, ha, Equiv.apply_symm_apply]

theorem isFrameSection_restrict (L : Line O) {U V : Opens X} (h : V ≤ U)
    {s : L.Sections U} (hs : L.IsFrameSection s) :
    L.IsFrameSection (L.action.restrict h s) := by
  obtain ⟨e, rfl⟩ := hs
  refine ⟨e.restrict h, ?_⟩
  have hh := e.naturality h le_rfl (1 : O.1.obj (op U))
  rw [(O.1.map (homOfLE h).op).map_one] at hh
  exact hh.symm

/-- A family generates when near every point one member itself is a frame.
No additive ideal-generation interpretation is used. -/
def Generates (L : Line O) {ι : Type v} (s : ι → L.Sections ⊤) : Prop :=
  ∀ x : X, ∃ (i : ι) (U : Opens X) (h : U ≤ ⊤), x ∈ U ∧ L.IsFrameSection (L.action.restrict h (s i))

/-- All linear maps out of a generated line are determined by the labelled
global sections. Locality retains the case of no single global generator. -/
theorem hom_ext_of_generates (L : Line O) {ι : Type v} (s : ι → L.Sections ⊤)
    (hs : L.Generates s) {N : Action.{u,u,u} O} {f g : L.action ⟶ N}
    (hfg : ∀ i, f.hom.app (op ⊤) (s i) = g.hom.app (op ⊤) (s i)) : f = g := by
  choose i U h hx e he using hs
  apply Action.Hom.ext
  intro V t
  apply N.sheaf.eq_of_locally_eq' (fun x => V ⊓ U x) V
    (fun _ => homOfLE inf_le_left) (by
      intro x hxV
      exact Opens.mem_iSup.mpr ⟨x, hxV, hx x⟩)
  intro x
  change N.restrict inf_le_left (f.hom.app (op V) t) = N.restrict inf_le_left (g.hom.app (op V) t)
  rw [← f.naturality, ← g.naturality]
  apply (e x).hom_apply_eq f g (h := inf_le_right)
  rw [he x, f.naturality, g.naturality, hfg (i x)]

/-- On a nontrivial affine band spectrum every neighborhood of the closed
nonunit prime is the whole space, so a locally regular line has a global frame. -/
theorem affine_frame (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B] [Nontrivial B]
    (L : Line (BandSpace.affineEnrichment B).sheaf) : Nonempty (Frame L.action ⊤) := by
  obtain ⟨U, hx, e⟩ := L.locally_free (PointedMonoidSpectrum.closedPoint (A := B))
  have hu : U = ⊤ := SetLike.coe_injective
    (PointedMonoidSpectrum.open_eq_univ_of_closedPoint_mem U.isOpen hx)
  subst U
  exact e

/-- Affine generation is a unit-coordinate condition, not ordinary additive
ideal generation. The nontrivial hypothesis is confined to this closed-point argument. -/
theorem affine_generates_iff (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B] [Nontrivial B]
    (L : Line (BandSpace.affineEnrichment B).sheaf) {ι : Type v} (s : ι → L.Sections ⊤) :
    L.Generates s ↔ ∃ i, L.IsFrameSection (s i) := by
  constructor
  · intro hs
    obtain ⟨i, U, h, hx, he⟩ := hs (PointedMonoidSpectrum.closedPoint (A := B))
    have hu : U = ⊤ := SetLike.coe_injective
      (PointedMonoidSpectrum.open_eq_univ_of_closedPoint_mem U.isOpen hx)
    subst U
    exact ⟨i, by simpa only [Action.restrict_refl] using he⟩
  · rintro ⟨i, he⟩ x
    exact ⟨i, ⊤, le_rfl, trivial, by simpa only [Action.restrict_refl] using he⟩

/-- Scalar endomorphisms remain line maps even when their multiplier is zero. -/
def scalar (L : Line O) (a : O.1.obj (op ⊤)) : L ⟶ L := L.action.scalar a

/-- Nullity can be tested in every available frame on every subopen. -/
theorem null_iff_framewise (L : Line O) {U : Opens X} (s : Multiset (L.Sections U)) :
    L.Null s ↔ ∀ (V : Opens X) (h : V ≤ U) (e : Frame L.action V),
      IsNull ((s.map (L.action.restrict h)).map (e.equiv V le_rfl).symm) := by
  constructor
  · intro hs V h e
    exact (L.null_iff_frame e _).mp (L.null_restrict h hs)
  · intro hs x hx
    obtain ⟨V, h, hxV, ⟨e⟩⟩ := L.exists_frame x hx
    exact ⟨V, h, hxV, e, hs V h e⟩

theorem null_empty (L : Line O) (U : Opens X) : L.Null (0 : Multiset (L.Sections U)) := by
  apply (L.null_iff_framewise _).mpr
  intro V h e
  simpa only [Multiset.map_zero] using (Applications.Matroid.Coefficients.null_empty
    (F := O.1.obj (op V)))

theorem null_zero_cons (L : Line O) {U : Opens X} (s : Multiset (L.Sections U)) :
    L.Null (L.action.zero U ::ₘ s) ↔ L.Null s := by
  rw [L.null_iff_framewise, L.null_iff_framewise]
  apply forall_congr'
  intro V
  apply forall_congr'
  intro h
  apply forall_congr'
  intro e
  simp only [Multiset.map_cons]
  have hz : L.action.restrict h (L.action.zero U) = L.action.zero V :=
    L.action.restrict_zero (homOfLE h)
  rw [hz, e.symm_zero]
  exact Applications.Matroid.Coefficients.null_zero_cons (F := O.1.obj (op V)) _

theorem null_add (L : Line O) {U : Opens X} {s t : Multiset (L.Sections U)}
    (hs : L.Null s) (ht : L.Null t) : L.Null (s + t) := by
  apply (L.null_iff_framewise _).mpr
  intro V h e
  simp only [Multiset.map_add]
  exact Band.add ((L.null_iff_framewise s).mp hs V h e)
    ((L.null_iff_framewise t).mp ht V h e)

theorem null_smul (L : Line O) {U : Opens X} (a : O.1.obj (op U))
    {s : Multiset (L.Sections U)} (hs : L.Null s) :
    L.Null (s.map (L.action.smul U a)) := by
  apply (L.null_iff_framewise _).mpr
  intro V h e
  have hn := Band.scale (O.1.map (homOfLE h).op a) ((L.null_iff_framewise s).mp hs V h e)
  convert hn using 1
  simp only [Multiset.map_map]
  congr 1
  funext x
  change (e.equiv V le_rfl).symm (L.action.sheaf.1.map _ (L.action.smul U a x)) = _
  rw [L.action.restrict_smul, e.symm_smul]
  rfl

/-- Null scalar sums act as null line sums on every section. -/
theorem null_scalar_action (L : Line O) {U : Opens X} (x : L.Sections U)
    {s : Multiset (O.1.obj (op U))} (hs : IsNull s) :
    L.Null (s.map (fun a => L.action.smul U a x)) := by
  apply (L.null_iff_framewise _).mpr
  intro V h e
  have hn := Band.scale ((e.equiv V le_rfl).symm (L.action.restrict h x))
    ((O.1.map (homOfLE h).op).map_null hs)
  convert hn using 1
  simp only [Multiset.map_map]
  congr 1
  funext a
  change (e.equiv V le_rfl).symm (L.action.sheaf.1.map _ (L.action.smul U a x)) = _
  rw [L.action.restrict_smul, e.symm_smul]
  exact mul_comm _ _

/-- The additive partner is determined by the scalar negative of one. -/
def negative (L : Line O) {U : Opens X} (x : L.Sections U) : L.Sections U :=
  L.action.smul U (Band.negative (1 : O.1.obj (op U))) x

@[simp] theorem negative_zero (L : Line O) {U : Opens X} :
    L.negative (L.action.zero U) = L.action.zero U :=
  L.action.smul_zero U _

@[simp] theorem negative_negative (L : Line O) {U : Opens X} (x : L.Sections U) :
    L.negative (L.negative x) = x := by
  unfold negative
  rw [← L.action.mul_smul, Band.negative_one_mul_self, L.action.one_smul]

theorem negative_eq_zero_iff (L : Line O) {U : Opens X} (x : L.Sections U) :
    L.negative x = L.action.zero U ↔ x = L.action.zero U := by
  constructor
  · intro h
    have he := congrArg L.negative h
    simpa only [negative_negative, negative_zero] using he
  · rintro rfl
    exact L.negative_zero

theorem map_negative {L M : Line O} (f : L ⟶ M) {U : Opens X} (x : L.Sections U) :
    f.hom.app (op U) (L.negative x) = M.negative (f.hom.app (op U) x) :=
  f.map_smul U (Band.negative (1 : O.1.obj (op U))) x

theorem free_negative {U : Opens X} (x : O.1.obj (op U)) :
    (free O).negative x = Band.negative x := by
  change Band.negative (1 : O.1.obj (op U)) * x = Band.negative x
  exact (mul_comm _ _).trans (Band.negative_eq_mul x).symm

theorem null_pair (L : Line O) {U : Opens X} (x : L.Sections U) :
    L.Null (x ::ₘ L.negative x ::ₘ 0) := by
  have h := L.null_scalar_action x (Band.null_pair (1 : O.1.obj (op U)))
  simpa only [Multiset.map_cons, Multiset.map_zero, L.action.one_smul, negative] using h

theorem negative_coordinate (L : Line O) {U V : Opens X} (h : V ≤ U)
    (e : Frame L.action V) (x : L.Sections U) :
    (e.equiv V le_rfl).symm (L.action.restrict h (L.negative x)) =
      Band.negative ((e.equiv V le_rfl).symm (L.action.restrict h x)) := by
  change (e.equiv V le_rfl).symm (L.action.sheaf.1.map _ (L.action.smul U _ x)) = _
  rw [L.action.restrict_smul, e.symm_smul]
  have hh := (O.1.map (homOfLE h).op).map_bandNegative (1 : O.1.obj (op U))
  rw [hh, (O.1.map (homOfLE h).op).map_one]
  change Band.negative 1 * (e.equiv V le_rfl).symm (L.action.restrict h x) = _
  exact (mul_comm _ _).trans
    (Band.negative_eq_mul ((e.equiv V le_rfl).symm (L.action.restrict h x))).symm

theorem eq_negative (L : Line O) {U : Opens X} {x y : L.Sections U}
    (h : L.Null (x ::ₘ y ::ₘ 0)) : y = L.negative x := by
  choose V hV hxV e using fun p : U => L.exists_frame p p.property
  let frames (p : U) := (e p).some
  apply L.action.sheaf.eq_of_locally_eq' V U (fun p => homOfLE (hV p)) (by
    intro p hp
    exact Opens.mem_iSup.mpr ⟨⟨p, hp⟩, hxV ⟨p, hp⟩⟩)
  intro p
  apply ((frames p).equiv (V p) le_rfl).symm.injective
  have hn := (L.null_iff_framewise _).mp h (V p) (hV p) (frames p)
  simp only [Multiset.map_cons, Multiset.map_zero] at hn
  have hy := Band.eq_negative hn
  exact hy.trans (L.negative_coordinate (hV p) (frames p) x).symm

end Line
end BandLine

/-! Frame sections are local; their frame loci are intrinsic opens. -/
namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (L : Line O)
    {U : Opens X} (s : L.Sections U)
def sectionScalarMap (V : Opens X) (h : V ≤ U) (a : O.1.obj (op V)) : L.Sections V :=
  L.action.smul V a (L.action.restrict h s)

theorem sectionScalarMap_restrict {V W : Opens X} (h : V ≤ W) (k : W ≤ U)
    (a : O.1.obj (op W)) :
    L.action.restrict h (L.sectionScalarMap s W k a) =
      L.sectionScalarMap s V (h.trans k) (O.1.map (homOfLE h).op a) := by
  dsimp [sectionScalarMap]
  have e := L.action.restrict_smul (homOfLE h) a (L.action.restrict k s)
  change L.action.restrict h (L.action.smul W a (L.action.restrict k s)) =
    L.action.smul V (O.1.map (homOfLE h).op a) (L.action.restrict h (L.action.restrict k s)) at e
  rw [L.action.restrict_restrict] at e
  exact e

def frameOfSection (hs : ∀ V h, Function.Bijective (L.sectionScalarMap s V h)) :
    Frame L.action U where
  equiv V h := Equiv.ofBijective _ (hs V h)
  map_smul V _ a b := L.action.mul_smul V a b _
  naturality h k a := L.sectionScalarMap_restrict s h k a

theorem isFrameSection_iff_bijective : L.IsFrameSection s ↔
    ∀ V h, Function.Bijective (L.sectionScalarMap s V h) := by
  constructor
  · rintro ⟨e, rfl⟩ V h
    have he : L.sectionScalarMap (e.equiv U le_rfl 1) V h = e.equiv V h := by
      funext a
      dsimp [sectionScalarMap]
      rw [e.naturality, map_one]
      symm
      simpa only [mul_one] using e.map_smul V h a 1
    rw [he]
    exact (e.equiv V h).bijective
  · intro hs
    refine ⟨L.frameOfSection s hs, ?_⟩
    change L.action.smul U 1 (L.action.restrict le_rfl s) = s
    rw [Action.restrict_refl, L.action.one_smul]
end BandLine.Line
namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (L : Line O)
    {U : Opens X} (s : L.Sections U) {ι : Type u}
    (W : ι → Opens X) (hW : ∀ i, W i ≤ U) (cover : U ≤ iSup W)
    (hb : ∀ i V (h : V ≤ W i), Function.Bijective (L.sectionScalarMap s V (h.trans (hW i))))
include cover hb in
theorem sectionScalarMap_injective_of_cover : Function.Injective (L.sectionScalarMap s U le_rfl) := by
  intro a b hab
  apply (regular O).sheaf.eq_of_locally_eq' W U (fun i => homOfLE (hW i)) cover
  intro i
  apply (hb i (W i) le_rfl).1
  have e := congrArg (L.action.restrict (hW i)) hab
  rw [L.sectionScalarMap_restrict, L.sectionScalarMap_restrict] at e
  exact e

include cover hb in
theorem sectionScalarMap_surjective_of_cover : Function.Surjective (L.sectionScalarMap s U le_rfl) := by
  intro t
  let a i := (hb i (W i) le_rfl).2 (L.action.restrict (hW i) t) |>.choose
  have ha i : L.sectionScalarMap s (W i) (hW i) (a i) = L.action.restrict (hW i) t :=
    ((hb i (W i) le_rfl).2 (L.action.restrict (hW i) t)).choose_spec
  have hc : TopCat.Presheaf.IsCompatible (regular O).sheaf.obj W a := by
    intro i j
    apply (hb i (W i ⊓ W j) inf_le_left).1
    have hi := congrArg (L.action.restrict (show W i ⊓ W j ≤ W i from inf_le_left)) (ha i)
    have hj := congrArg (L.action.restrict (show W i ⊓ W j ≤ W j from inf_le_right)) (ha j)
    rw [L.sectionScalarMap_restrict, L.action.restrict_restrict] at hi hj
    exact hi.trans hj.symm
  obtain ⟨b, hba, _⟩ := (regular O).sheaf.existsUnique_gluing' W U
    (fun i => homOfLE (hW i)) cover a hc
  refine ⟨b, ?_⟩
  apply L.action.sheaf.eq_of_locally_eq' W U (fun i => homOfLE (hW i)) cover
  intro i
  change L.action.restrict (hW i) (L.sectionScalarMap s U le_rfl b) = L.action.restrict (hW i) t
  rw [L.sectionScalarMap_restrict]
  change L.sectionScalarMap s (W i) (hW i) ((regular O).sheaf.obj.map (homOfLE (hW i)).op b) = _
  rw [hba i]
  exact ha i
end BandLine.Line
namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (L : Line O)
    {U : Opens X} (s : L.Sections U) {ι : Type u}
    (W : ι → Opens X) (hW : ∀ i, W i ≤ U) (cover : U ≤ iSup W)
include cover in
theorem isFrameSection_of_cover
    (hs : ∀ i, L.IsFrameSection (L.action.restrict (hW i) s)) : L.IsFrameSection s := by
  apply (L.isFrameSection_iff_bijective s).mpr
  intro V hV
  let T i := V ⊓ W i
  have hT : V ≤ iSup T := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cover (hV hx))
    exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩
  have hb : ∀ i A (h : A ≤ T i), Function.Bijective
      (L.sectionScalarMap s A (h.trans inf_le_left |>.trans hV)) := by
    intro i A h
    have hi := (L.isFrameSection_iff_bijective _).mp (hs i) A (h.trans inf_le_right)
    convert hi using 1
    funext a
    simp only [sectionScalarMap, Action.restrict_restrict]
  have hb' : ∀ i A (h : A ≤ T i), Function.Bijective
      (L.sectionScalarMap (L.action.restrict hV s) A (h.trans inf_le_left)) := by
    intro i A h
    convert hb i A h using 1
    funext a
    simp only [sectionScalarMap, Action.restrict_restrict]
  have hi := L.sectionScalarMap_injective_of_cover (L.action.restrict hV s) T
    (fun _ => inf_le_left) hT hb'
  have he := L.sectionScalarMap_surjective_of_cover (L.action.restrict hV s) T
    (fun _ => inf_le_left) hT hb'
  have eq : L.sectionScalarMap (L.action.restrict hV s) V le_rfl = L.sectionScalarMap s V hV := by
    funext a
    simp only [sectionScalarMap, Action.restrict_refl]
  rw [eq] at hi he
  exact ⟨hi, he⟩
end BandLine.Line
namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (L : Line O) (s : L.Sections ⊤)
def frameLocus : Opens X :=
  iSup (fun V : {V : Opens X // L.IsFrameSection (L.action.restrict (show V ≤ ⊤ from le_top) s)} => V.val)

theorem le_frameLocus {V : Opens X} (h : L.IsFrameSection (L.action.restrict (show V ≤ ⊤ from le_top) s)) :
    V ≤ L.frameLocus s := le_iSup_of_le ⟨V, h⟩ le_rfl

theorem frameLocus_isFrameSection :
    L.IsFrameSection (L.action.restrict (show L.frameLocus s ≤ ⊤ from le_top) s) := by
  let I := {V : Opens X // L.IsFrameSection (L.action.restrict (show V ≤ ⊤ from le_top) s)}
  apply L.isFrameSection_of_cover _ (fun V : I => V.val)
    (fun V => L.le_frameLocus s V.property) le_rfl
  intro V
  simpa only [Action.restrict_restrict] using V.property

theorem le_frameLocus_iff (V : Opens X) : V ≤ L.frameLocus s ↔
    L.IsFrameSection (L.action.restrict (show V ≤ ⊤ from le_top) s) := by
  constructor
  · intro h
    have e := L.isFrameSection_restrict h (L.frameLocus_isFrameSection s)
    simpa only [Action.restrict_restrict] using e
  · exact L.le_frameLocus s

theorem generates_iff_frameLocus_cover {κ : Type v} (s : κ → L.Sections ⊤) :
    L.Generates s ↔ iSup (fun i => L.frameLocus (s i)) = ⊤ := by
  constructor
  · intro hs
    apply top_unique
    intro x _
    obtain ⟨i, V, hV, hx, hi⟩ := hs x
    exact Opens.mem_iSup.mpr ⟨i, L.le_frameLocus (s i) hi hx⟩
  · intro h x
    have hx : x ∈ iSup (fun i => L.frameLocus (s i)) := by rw [h]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨i, L.frameLocus (s i), le_top, hi, L.frameLocus_isFrameSection (s i)⟩
end BandLine.Line
namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (L : Line O) (s : L.Sections ⊤)
theorem frameLocus_eq_top_iff : L.frameLocus s = ⊤ ↔ L.IsFrameSection s := by
  rw [← top_le_iff, L.le_frameLocus_iff]
  rw [Action.restrict_refl]
theorem frameLocus_of_isEmpty [IsEmpty X] : L.frameLocus s = ⊤ := by
  apply SetLike.ext
  intro x
  exact isEmptyElim x
end BandLine.Line

namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (L : Line O)
theorem restrict_negative {U V : Opens X} (h : V ≤ U) (s : L.Sections U) :
    L.action.restrict h (L.negative s) = L.negative (L.action.restrict h s) := by
  apply L.eq_negative
  simpa only [Multiset.map_cons, Multiset.map_zero] using L.null_restrict h (L.null_pair s)
theorem frame_negative {U : Opens X} (e : Frame L.action U) (s : L.Sections U) :
    (e.equiv U le_rfl).symm (L.negative s) = Band.negative ((e.equiv U le_rfl).symm s) := by
  change (e.equiv U le_rfl).symm (L.action.smul U (Band.negative (1 : O.1.obj (op U))) s) = _
  rw [e.symm_smul]
  exact (mul_comm _ _).trans (Band.negative_eq_mul _).symm
end BandLine.Line

namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {L M : Line O}
theorem bijective_of_frame_preimage (f : L ⟶ M) {U : Opens X}
    (e : Frame L.action U) (d : Frame M.action U) (s : L.Sections U)
    (hs : f.hom.app (op U) s = d.equiv U le_rfl 1) :
    Function.Bijective (f.hom.app (op U)) := by
  let q := f.inFrames e d
  have hq : q.toFun ((e.equiv U le_rfl).symm s) = 1 := by
    change (d.equiv U le_rfl).symm (f.hom.app (op U) (e.equiv U le_rfl ((e.equiv U le_rfl).symm s))) = 1
    rw [Equiv.apply_symm_apply, hs, Equiv.symm_apply_apply]
  have hu : IsUnit (q.toFun 1) := by
    have hm : (e.equiv U le_rfl).symm s * q.toFun 1 = 1 := (q.apply_eq _).symm.trans hq
    apply isUnit_of_mul_isUnit_right
    rw [hm]
    exact isUnit_one
  have hb := q.bijective_iff.mpr hu
  constructor
  · intro x y h
    apply (e.equiv U le_rfl).symm.injective
    apply hb.1
    change (d.equiv U le_rfl).symm (f.hom.app (op U) (e.equiv U le_rfl ((e.equiv U le_rfl).symm x))) =
      (d.equiv U le_rfl).symm (f.hom.app (op U) (e.equiv U le_rfl ((e.equiv U le_rfl).symm y)))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]
  · intro t
    obtain ⟨a, ha⟩ := hb.2 ((d.equiv U le_rfl).symm t)
    refine ⟨e.equiv U le_rfl a, ?_⟩
    exact (d.equiv U le_rfl).symm.injective ha
end BandLine.Line

namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {L M : Line O}
theorem isFrameSection_iso (f : L ≅ M) {U : Opens X} (s : L.Sections U) :
    L.IsFrameSection s ↔ M.IsFrameSection (f.hom.hom.app (op U) s) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.mapIso (actionFunctor.mapIso f), ?_⟩
    exact congrArg (fun x => f.hom.hom.app (op U) x) he
  · rintro ⟨e, he⟩
    refine ⟨e.mapIso (actionFunctor.mapIso f.symm), ?_⟩
    have h := congrArg (fun x => f.inv.hom.app (op U) x) he
    have hi := congrArg (fun m : L ⟶ L => m.hom.app (op U) s) f.hom_inv_id
    exact h.trans hi

theorem frameLocus_iso (f : L ≅ M) (s : L.Sections ⊤) :
    M.frameLocus (f.hom.hom.app (op ⊤) s) = L.frameLocus s := by
  have h (V : Opens X) : L.IsFrameSection (L.action.restrict (show V ≤ ⊤ from le_top) s) ↔
      M.IsFrameSection (M.action.restrict (show V ≤ ⊤ from le_top) (f.hom.hom.app (op ⊤) s)) := by
    rw [← f.hom.naturality]
    exact isFrameSection_iso f _
  apply le_antisymm
  · apply (L.le_frameLocus_iff s _).mpr
    exact (h _).mpr (M.frameLocus_isFrameSection _)
  · apply (M.le_frameLocus_iff _ _).mpr
    exact (h _).mp (L.frameLocus_isFrameSection _)

theorem frameCoefficient_map (f : L ⟶ M) {U : Opens X}
    (e : Frame L.action U) (d : Frame M.action U)
    (h : f.hom.app (op U) (e.equiv U le_rfl 1) = d.equiv U le_rfl 1)
    (s : L.Sections U) :
    (d.equiv U le_rfl).symm (f.hom.app (op U) s) = (e.equiv U le_rfl).symm s := by
  apply (d.equiv U le_rfl).injective
  rw [Equiv.apply_symm_apply]
  have he : e.equiv U le_rfl ((e.equiv U le_rfl).symm s) = s := Equiv.apply_symm_apply _ _
  rw [← he]
  have hm := f.map_smul U ((e.equiv U le_rfl).symm s) (e.equiv U le_rfl 1)
  rw [← e.map_smul, mul_one, h, ← d.map_smul, mul_one] at hm
  simpa only [Equiv.symm_apply_apply] using hm
end BandLine.Line

namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (L : Line O)
def globalFrameMap (e : Frame L.action ⊤) : Line.free O ⟶ L where
  hom := {
    app V := TypeCat.ofHom (e.equiv V.unop le_top)
    naturality V W h := by
      ext a
      exact (e.naturality h.unop.le le_top a).symm }
  map_zero V := e.map_zero V le_top
  map_smul V := e.map_smul V le_top
def globalFrameInv (e : Frame L.action ⊤) : L ⟶ Line.free O where
  hom := {
    app V := TypeCat.ofHom (e.equiv V.unop le_top).symm
    naturality V W h := by
      ext a
      exact e.symm_naturality h.unop.le le_top a }
  map_zero V := e.symm_zero V le_top
  map_smul V := e.symm_smul V le_top
def globalFrameIso (e : Frame L.action ⊤) : Line.free O ≅ L where
  hom := L.globalFrameMap e
  inv := L.globalFrameInv e
  hom_inv_id := by
    apply Action.Hom.ext
    intro V a
    exact (e.equiv V le_top).symm_apply_apply a
  inv_hom_id := by
    apply Action.Hom.ext
    intro V a
    exact (e.equiv V le_top).apply_symm_apply a
end BandLine.Line
