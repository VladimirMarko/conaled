import Applications.Geometry.UnpointedMonoidComparison
import Mathlib.Algebra.Category.MonCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.Topology.Sheaves.Sheafify

/-! # Ordinary monoid local fractions and local zero adjoining -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open UnpointedMonoidComparison
universe u
namespace UnpointedMonoidSheaf
variable (M : Type u) [CommMonoid M]

abbrev space : TopCat.{u} := TopCat.of (Prime M)

/-- Ordinary fractions with denominator outside every prime of the domain. -/
def fractions : TopCat.PrelocalPredicate (fun p : space M => p.Localization) where
  pred {U} f := ∃ a b : M, ∃ hb : ∀ p : U, b ∉ p.val,
    ∀ p : U, f p = (Localization.monoidOf p.val.complement).mk' a ⟨b, hb p⟩
  res i f h := by
    obtain ⟨a, b, hb, hf⟩ := h
    exact ⟨a, b, fun p => hb ⟨p.val, i.le p.property⟩,
      fun p => hf ⟨p.val, i.le p.property⟩⟩

def localFractions := (fractions M).sheafify

abbrev Sections (U : Opens (space M)) :=
  {f : ∀ p : U, p.val.Localization // (localFractions M).pred f}

theorem fractions_one (U : Opens (space M)) : (fractions M).pred (fun _ : U => 1) := by
  refine ⟨1, 1, fun p => p.val.one_not_mem', ?_⟩
  intro p
  change 1 = (Localization.monoidOf p.val.complement).mk' 1 1
  rw [Submonoid.LocalizationMap.mk'_one, map_one]

theorem fractions_mul {U V : Opens (space M)}
    {f : ∀ p : U, p.val.Localization} {g : ∀ p : V, p.val.Localization}
    (hf : (fractions M).pred f) (hg : (fractions M).pred g) :
    (fractions M).pred (fun p : (U ⊓ V : Opens (space M)) =>
      f ⟨p.val, p.property.1⟩ * g ⟨p.val, p.property.2⟩) := by
  obtain ⟨a, b, hb, hf⟩ := hf
  obtain ⟨c, d, hd, hg⟩ := hg
  refine ⟨a * c, b * d, fun p => ?_, ?_⟩
  · exact fun h => (p.val.prime' b d h).elim
      (hb ⟨p.val, p.property.1⟩) (hd ⟨p.val, p.property.2⟩)
  · intro p
    dsimp only
    erw [hf, hg]
    exact ((Localization.monoidOf p.val.complement).mk'_mul a c _ _).symm


def sectionsSubmonoid (U : Opens (space M)) : Submonoid (∀ p : U, p.val.Localization) where
  carrier := (localFractions M).pred
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (fractions_one M U)
  mul_mem' hf hg := TopCat.PrelocalPredicate.sheafify_inductionOn₂'
    (fractions M) (fractions M) (fractions M) (fun f g => f * g)
    (fun hf hg => fractions_mul M hf hg) hf hg

instance (U : Opens (space M)) : CommMonoid (Sections M U) := (sectionsSubmonoid M U).toCommMonoid

def restrict {U V : Opens (space M)} (i : U ⟶ V) : Sections M V →* Sections M U where
  toFun f := ⟨fun p => f.val ⟨p.val, i.le p.property⟩, (localFractions M).res i f.val f.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The ordinary structure presheaf takes values in the existing CommMonCat. -/
def presheaf : TopCat.Presheaf CommMonCat.{u} (space M) where
  obj U := .of (Sections M U.unop)
  map i := CommMonCat.ofHom (restrict M i.unop)
  map_id U := by ext f p; rfl
  map_comp i j := by ext f p; rfl

def structureSheaf : TopCat.Sheaf CommMonCat.{u} (space M) :=
  ⟨presheaf M, (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget
    (Opens.grothendieckTopology (space M)) (presheaf M) (forget CommMonCat)).mpr
      (TopCat.subpresheafToTypes.isSheaf (localFractions M))⟩

/-- The independent ordinary affine monoidal space. -/
def sheafedSpace : AlgebraicGeometry.SheafedSpace CommMonCat.{u} where
  carrier := space M
  presheaf := presheaf M
  IsSheaf := (structureSheaf M).property

instance emptySections : Subsingleton (Sections M ⊥) := by
  constructor
  intro f g
  apply Subtype.ext
  funext p
  exact False.elim p.property

/-- A principal open of the ordinary prime spectrum. -/
def principalOpen (b : M) : Opens (space M) := ⟨basicOpen b, isOpen_basicOpen b⟩

def fractionSection (a b : M) : Sections M (principalOpen M b) :=
  ⟨fun p => (Localization.monoidOf p.val.complement).mk' a ⟨b, p.property⟩,
    TopCat.PrelocalPredicate.sheafifyOf ⟨a, b, fun p => p.property, fun _ => rfl⟩⟩

/-- Evaluation on ordinary local fractions. -/
def evaluation (U : Opens (space M)) (p : U) : Sections M U →* p.val.Localization where
  toFun f := f.val p
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev Stalk (p : Prime M) := (presheaf M).stalk p

def stalkCocone (p : Prime M) : Cocone ((OpenNhds.inclusion p).op ⋙ presheaf M) where
  pt := .of p.Localization
  ι := {
    app U := CommMonCat.ofHom (evaluation M U.unop.val ⟨p, U.unop.property⟩)
    naturality i j f := by ext s; rfl }

def stalkEvaluation (p : Prime M) : Stalk M p →* p.Localization :=
  (colimit.desc _ (stalkCocone M p)).hom

@[simp] theorem stalkEvaluation_germ (U : Opens (space M)) (p : Prime M) (hp : p ∈ U)
    (s : Sections M U) : stalkEvaluation M p ((presheaf M).germ U p hp s) = s.val ⟨p, hp⟩ := by
  exact congrArg (fun f => f s) (colimit.ι_desc (stalkCocone M p) (op ⟨U, hp⟩))

theorem stalkEvaluation_surjective (p : Prime M) : Function.Surjective (stalkEvaluation M p) := by
  intro z
  obtain ⟨a, b, rfl⟩ := (Localization.monoidOf p.complement).mk'_surjective z
  exact ⟨(presheaf M).germ (principalOpen M b) p b.property (fractionSection M a b),
    stalkEvaluation_germ M _ _ _ _⟩

/-- Equality in a prime localization spreads to a neighborhood. The extra
localization multiplier is retained, so cancellation is not assumed. -/
theorem eq_near_of_value_eq {U V : Opens (space M)} (s : Sections M U) (t : Sections M V)
    (p : Prime M) (hpU : p ∈ U) (hpV : p ∈ V)
    (h : s.val ⟨p, hpU⟩ = t.val ⟨p, hpV⟩) :
    ∃ (W : Opens (space M)) (_ : p ∈ W) (iU : W ⟶ U) (iV : W ⟶ V),
      restrict M iU s = restrict M iV t := by
  obtain ⟨U', hpU', iU', a, b, hb, hs⟩ := s.property ⟨p, hpU⟩
  obtain ⟨V', hpV', iV', c, d, hd, ht⟩ := t.property ⟨p, hpV⟩
  have heq : (Localization.monoidOf p.complement).mk' a ⟨b, hb ⟨p, hpU'⟩⟩ =
      (Localization.monoidOf p.complement).mk' c ⟨d, hd ⟨p, hpV'⟩⟩ :=
    (hs ⟨p, hpU'⟩).symm.trans (h.trans (ht ⟨p, hpV'⟩))
  obtain ⟨r, hr⟩ := (Localization.monoidOf p.complement).eq.mp heq
  let W := (U' ⊓ V') ⊓ principalOpen M r
  have hWU : W ≤ U := (inf_le_left.trans inf_le_left).trans iU'.le
  have hWV : W ≤ V := (inf_le_left.trans inf_le_right).trans iV'.le
  refine ⟨W, ⟨⟨hpU', hpV'⟩, r.property⟩, homOfLE hWU, homOfLE hWV, ?_⟩
  apply Subtype.ext
  funext q
  change s.val ⟨q.val, hWU q.property⟩ = t.val ⟨q.val, hWV q.property⟩
  calc
    _ = (Localization.monoidOf q.val.complement).mk' a ⟨b, hb ⟨q.val, q.property.1.1⟩⟩ :=
      hs ⟨q.val, q.property.1.1⟩
    _ = (Localization.monoidOf q.val.complement).mk' c ⟨d, hd ⟨q.val, q.property.1.2⟩⟩ :=
      (Localization.monoidOf q.val.complement).eq.mpr ⟨⟨r, q.property.2⟩, hr⟩
    _ = _ := (ht ⟨q.val, q.property.1.2⟩).symm

/-- The canonical stalk evaluation loses no information. -/
theorem stalkEvaluation_injective (p : Prime M) : Function.Injective (stalkEvaluation M p) := by
  intro x y h
  obtain ⟨U, hpU, s, rfl⟩ := (presheaf M).exists_germ_eq x
  obtain ⟨V, hpV, t, rfl⟩ := (presheaf M).exists_germ_eq y
  change stalkEvaluation M p (((presheaf M).germ U p hpU s)) = stalkEvaluation M p (((presheaf M).germ V p hpV t)) at h
  have hval := (stalkEvaluation_germ M U p hpU s).symm.trans
    (h.trans (stalkEvaluation_germ M V p hpV t))
  obtain ⟨W, hpW, iU, iV, heq⟩ := eq_near_of_value_eq M s t p hpU hpV hval
  exact (presheaf M).germ_ext W hpW iU iV heq

/-- The actual categorical stalk is canonically the prime localization. -/
def stalkEquiv (p : Prime M) : Stalk M p ≃* p.Localization :=
  MulEquiv.ofBijective (stalkEvaluation M p)
    ⟨stalkEvaluation_injective M p, stalkEvaluation_surjective M p⟩

@[simp] theorem stalkEquiv_germ (U : Opens (space M)) (p : Prime M) (hp : p ∈ U)
    (s : Sections M U) : stalkEquiv M p (((presheaf M).germ U p hp s)) = s.val ⟨p, hp⟩ :=
  stalkEvaluation_germ M U p hp s


end UnpointedMonoidSheaf

namespace MonoidSheafZeroAdjoining
variable {X : TopCat.{u}} {T : X → Type u} [∀ x, CommMonoid (T x)]
variable (P : TopCat.LocalPredicate T)

def Sections (U : Opens X) := {f : ∀ x : U, T x.val // P.pred f}

/-- The primitive pointwise operations preserve this native local predicate. -/
class IsMultiplicative : Prop where
  one_mem : ∀ U : Opens X, P.pred (fun _ : U => 1)
  mul_mem : ∀ {U : Opens X} {f g : ∀ x : U, T x.val},
    P.pred f → P.pred g → P.pred (fun x => f x * g x)

variable [IsMultiplicative P]

def sectionsSubmonoid (U : Opens X) : Submonoid (∀ x : U, T x.val) where
  carrier := P.pred
  one_mem' := IsMultiplicative.one_mem U
  mul_mem' := IsMultiplicative.mul_mem

instance (U : Opens X) : CommMonoid (Sections P U) :=
  (sectionsSubmonoid P U).toCommMonoid

def restrict {U V : Opens X} (i : U ⟶ V) : Sections P V → Sections P U :=
  fun s => ⟨fun x => s.val ⟨x.val, i.le x.property⟩, P.res i s.val s.property⟩

/-- Pointwise zero adjoining before enforcing local gluing. The alternatives are
uniform over the open; sheafification will allow them to vary locally. -/
def zeroOrSection : TopCat.PrelocalPredicate (fun p : X => WithZero (T p)) where
  pred {U} f := (∀ p, f p = 0) ∨ ∃ s : Sections P U, ∀ p, f p = (s.val p : WithZero (T p.val))
  res i f h := by
    rcases h with h | ⟨s, h⟩
    · exact Or.inl (fun p => h ⟨p.val, i.le p.property⟩)
    · exact Or.inr ⟨restrict P i s, fun p => h ⟨p.val, i.le p.property⟩⟩

/-- Local zero adjoining, rather than the generally nonsheafy pointwise operation. -/
def localZero := (zeroOrSection P).sheafify

abbrev ZeroSections (U : Opens (X)) :=
  {f : ∀ p : U, WithZero (T p.val) // (localZero P).pred f}

theorem zeroOrSection_one (U : Opens (X)) : (zeroOrSection P).pred (fun _ : U => 1) :=
  Or.inr ⟨1, fun _ => rfl⟩

theorem zeroOrSection_mul {U V : Opens (X)}
    {f : ∀ p : U, WithZero (T p.val)} {g : ∀ p : V, WithZero (T p.val)}
    (hf : (zeroOrSection P).pred f) (hg : (zeroOrSection P).pred g) :
    (zeroOrSection P).pred (fun p : (U ⊓ V : Opens (X)) =>
      f ⟨p.val, p.property.1⟩ * g ⟨p.val, p.property.2⟩) := by
  rcases hf with hf | ⟨s, hs⟩
  · exact Or.inl (fun p => by dsimp only; rw [hf]; exact zero_mul _)
  rcases hg with hg | ⟨t, ht⟩
  · exact Or.inl (fun p => by dsimp only; rw [hg]; exact mul_zero _)
  refine Or.inr ⟨restrict P (Opens.infLELeft U V) s * restrict P (Opens.infLERight U V) t, ?_⟩
  intro p
  dsimp only
  rw [hs, ht]
  rfl

def zeroSectionsSubmonoid (U : Opens (X)) :
    Submonoid (∀ p : U, WithZero (T p.val)) where
  carrier := (localZero P).pred
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (zeroOrSection_one P U)
  mul_mem' hf hg := TopCat.PrelocalPredicate.sheafify_inductionOn₂'
    (zeroOrSection P) (zeroOrSection P) (zeroOrSection P) (fun f g => f * g)
    (fun hf hg => zeroOrSection_mul P hf hg) hf hg

instance (U : Opens (X)) : CommMonoidWithZero (ZeroSections P U) where
  __ := (zeroSectionsSubmonoid P U).toCommMonoid
  zero := ⟨0, TopCat.PrelocalPredicate.sheafifyOf (Or.inl (fun _ => rfl))⟩
  zero_mul f := Subtype.ext (funext fun p => zero_mul (f.val p))
  mul_zero f := Subtype.ext (funext fun p => mul_zero (f.val p))

/-- Ordinary sections embed as sections nonzero at every fiber. -/
def sectionToZero {U : Opens (X)} (s : Sections P U) : ZeroSections P U :=
  ⟨fun p => (s.val p : WithZero (T p.val)),
    TopCat.PrelocalPredicate.sheafifyOf (Or.inr ⟨s, fun _ => rfl⟩)⟩

omit [IsMultiplicative P] [∀ x, CommMonoid (T x)] in
theorem sectionToZero_nonzero {U : Opens (X)} (s : Sections P U) (p : U) :
    (sectionToZero P s).val p ≠ 0 := WithZero.coe_ne_zero

/-- A section which is everywhere nonzero recovers an ordinary local fraction. -/
def sectionFromZero {U : Opens (X)} (s : ZeroSections P U) (hs : ∀ p, s.val p ≠ 0) :
    Sections P U := by
  refine ⟨fun p => WithZero.unzero (hs p), ?_⟩
  apply (P).locality
  intro p
  obtain ⟨V, hpV, i, h⟩ := s.property p
  rcases h with h | ⟨t, ht⟩
  · exact (hs p (h ⟨p.val, hpV⟩)).elim
  · refine ⟨V, hpV, i, ?_⟩
    have he : (fun q : V => WithZero.unzero (hs ⟨q.val, i.le q.property⟩)) = t.val := by
      funext q
      apply WithZero.coe_injective
      rw [WithZero.coe_unzero]
      exact ht q
    rw [he]
    exact t.property

omit [IsMultiplicative P] in
@[simp] theorem sectionFromZero_toZero {U : Opens (X)} (s : Sections P U) :
    sectionFromZero P (sectionToZero P s) (sectionToZero_nonzero P s) = s := by
  apply Subtype.ext
  funext p
  simp [sectionFromZero, sectionToZero]

omit [IsMultiplicative P] [∀ x, CommMonoid (T x)] in
@[simp] theorem sectionToZero_fromZero {U : Opens (X)} (s : ZeroSections P U)
    (hs : ∀ p, s.val p ≠ 0) : sectionToZero P (sectionFromZero P s hs) = s := by
  apply Subtype.ext
  funext p
  exact WithZero.coe_unzero _

/-- Sheafified zero adjoining has one empty section, not two. -/
instance emptyZeroSections : Subsingleton (ZeroSections P ⊥) := by
  constructor
  intro f g
  apply Subtype.ext
  funext p
  exact False.elim p.property

/-- Restriction preserves the locally adjoined zero and multiplication. -/
def zeroRestrict {U V : Opens X} (i : U ⟶ V) : ZeroSections P V →*₀ ZeroSections P U where
  toFun s := ⟨fun x => s.val ⟨x.val, i.le x.property⟩, (localZero P).res i s.val s.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

def zeroPresheaf : TopCat.Presheaf PointedMonoidAlgebra.PointedCommMonCat.{u} X where
  obj U := .of (ZeroSections P U.unop)
  map i := zeroRestrict P i.unop
  map_id U := by apply MonoidWithZeroHom.ext; intro s; rfl
  map_comp i j := by apply MonoidWithZeroHom.ext; intro s; rfl

/-- Local zero adjoining is an actual pointed-monoid sheaf on any space. -/
def zeroSheaf : TopCat.Sheaf PointedMonoidAlgebra.PointedCommMonCat.{u} X :=
  ⟨zeroPresheaf P, (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget
    (Opens.grothendieckTopology X) (zeroPresheaf P)
    (forget PointedMonoidAlgebra.PointedCommMonCat)).mpr
      (TopCat.subpresheafToTypes.isSheaf (localZero P))⟩

def sectionToZeroHom (U : Opens X) : Sections P U →* ZeroSections P U where
  toFun := sectionToZero P
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Canonical map from pointwise zero adjoining into local zero adjoining. -/
def rawToSection (U : Opens X) : WithZero (Sections P U) →*₀ ZeroSections P U :=
  WithZero.lift' (sectionToZeroHom P U)

/-- The pointwise construction has distinct zero and one on the empty open. -/
theorem raw_empty_zero_ne_one : (0 : WithZero (Sections P ⊥)) ≠ 1 := zero_ne_one

/-- Their images coincide in the sheaf, since the empty open has one section. -/
theorem raw_empty_same_image : rawToSection P ⊥ 0 = rawToSection P ⊥ 1 := Subsingleton.elim _ _

/-- Fiberwise nonzero sections form an ordinary monoid, including on the empty open. -/
def nonzeroSections (U : Opens X) : Submonoid (ZeroSections P U) where
  carrier := {s | ∀ p, s.val p ≠ 0}
  one_mem' _ := one_ne_zero
  mul_mem' hs ht p := mul_ne_zero (hs p) (ht p)

/-- Recover ordinary sections multiplicatively from local zero adjoining. -/
def sectionsEquiv (U : Opens X) : Sections P U ≃* nonzeroSections P U where
  toFun s := ⟨sectionToZero P s, sectionToZero_nonzero P s⟩
  invFun s := sectionFromZero P s.val s.property
  left_inv := sectionFromZero_toZero P
  right_inv s := Subtype.ext (sectionToZero_fromZero P s.val s.property)
  map_mul' _ _ := rfl

end MonoidSheafZeroAdjoining

namespace UnpointedMonoidSheaf
variable (M : Type u) [CommMonoid M]

instance : MonoidSheafZeroAdjoining.IsMultiplicative (localFractions M) where
  one_mem U := (sectionsSubmonoid M U).one_mem
  mul_mem hf hg := (sectionsSubmonoid M _).mul_mem hf hg

/-- Apply the same local-zero construction to the independent ordinary affine sheaf. -/
def zeroSheaf := MonoidSheafZeroAdjoining.zeroSheaf (localFractions M)

end UnpointedMonoidSheaf

namespace UnpointedMonoidSheafification
open PointedMonoidAlgebra
variable (X : TopCat.{u})

/-- The published pointed-category limits and filtered colimits satisfy the
native concrete sheafification theorem. -/
instance : HasWeakSheafify (Opens.grothendieckTopology X) PointedCommMonCat.{u} :=
  ⟨_, ⟨plusPlusAdjunction (Opens.grothendieckTopology X) PointedCommMonCat⟩⟩

/-- Actual zero adjoining on ordinary sheaves includes native sheafification. -/
def adjoinZero : TopCat.Sheaf CommMonCat.{u} X ⥤ TopCat.Sheaf PointedCommMonCat.{u} X :=
  sheafToPresheaf (Opens.grothendieckTopology X) CommMonCat ⋙
    (Functor.whiskeringRight _ _ _).obj UnpointedMonoidComparison.adjoinZero ⋙
      presheafToSheaf (Opens.grothendieckTopology X) PointedCommMonCat

/-- The canonical map into the sheafified zero-adjoined structure. -/
def unit (F : TopCat.Sheaf CommMonCat.{u} X) :
    F.presheaf ⋙ UnpointedMonoidComparison.adjoinZero ⟶ ((adjoinZero X).obj F).presheaf :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology X) _

/-- The universal property uses native sheafification, not a supplied comparison. -/
def homEquiv (F : TopCat.Sheaf CommMonCat.{u} X) (G : TopCat.Sheaf PointedCommMonCat.{u} X) :
    ((adjoinZero X).obj F ⟶ G) ≃ (F.presheaf ⋙ UnpointedMonoidComparison.adjoinZero ⟶ G.presheaf) :=
  (sheafificationAdjunction (Opens.grothendieckTopology X) PointedCommMonCat).homEquiv _ _

/-- Adjoining zero commutes with the actual neighborhood colimit. -/
def rawStalkIso (F : TopCat.Sheaf CommMonCat.{u} X) (x : X) :
    TopCat.Presheaf.stalk (F.presheaf ⋙ UnpointedMonoidComparison.adjoinZero) x ≅
      UnpointedMonoidComparison.adjoinZero.obj (F.presheaf.stalk x) :=
  (preservesColimitIso UnpointedMonoidComparison.adjoinZero
    ((OpenNhds.inclusion x).op ⋙ F.presheaf)).symm

@[reassoc] theorem rawStalkIso_germ (F : TopCat.Sheaf CommMonCat.{u} X)
    (U : Opens X) (x : X) (hx : x ∈ U) :
    TopCat.Presheaf.germ (F.presheaf ⋙ UnpointedMonoidComparison.adjoinZero) U x hx ≫
      (rawStalkIso X F x).hom = UnpointedMonoidComparison.adjoinZero.map (F.presheaf.germ U x hx) :=
  ι_preservesColimitIso_inv UnpointedMonoidComparison.adjoinZero
    ((OpenNhds.inclusion x).op ⋙ F.presheaf) (op ⟨U, hx⟩)

/-- Sheafified zero adjoining has the expected pointed stalk, derived from the
native sheafification unit and the algebraic adjunction. -/
def stalkIso (F : TopCat.Sheaf CommMonCat.{u} X) (x : X) :
    ((adjoinZero X).obj F).presheaf.stalk x ≅
      UnpointedMonoidComparison.adjoinZero.obj (F.presheaf.stalk x) := by
  let f := (TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map (unit X F)
  have : IsIso f := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x PointedCommMonCat _
  exact (asIso f).symm ≪≫ rawStalkIso X F x

/-- The stalk comparison is compatible with actual section germs. -/
@[reassoc] theorem stalkIso_germ (F : TopCat.Sheaf CommMonCat.{u} X) (U : Opens X) (x : X) (hx : x ∈ U) :
    (unit X F).app (op U) ≫ ((adjoinZero X).obj F).presheaf.germ U x hx ≫ (stalkIso X F x).hom =
      UnpointedMonoidComparison.adjoinZero.map (F.presheaf.germ U x hx) := by
  let f := (TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map (unit X F)
  have : IsIso f := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x PointedCommMonCat _
  rw [← Category.assoc, ← TopCat.Presheaf.stalkFunctor_map_germ]
  change (_ ≫ f) ≫ (inv f ≫ (rawStalkIso X F x).hom) = _
  erw [Category.assoc, IsIso.hom_inv_id_assoc]
  exact ι_preservesColimitIso_inv UnpointedMonoidComparison.adjoinZero
    ((OpenNhds.inclusion x).op ⋙ F.presheaf) (op ⟨U, hx⟩)

end UnpointedMonoidSheafification

namespace MonoidSheafZeroAdjoining
open PointedMonoidAlgebra
variable {X : TopCat.{u}} {T : X → Type u} [∀ x, CommMonoid (T x)]
variable (P : TopCat.LocalPredicate T) [IsMultiplicative P]

def restrictHom {U V : Opens X} (i : U ⟶ V) : Sections P V →* Sections P U where
  toFun := restrict P i
  map_one' := rfl
  map_mul' _ _ := rfl

def ordinaryPresheaf : TopCat.Presheaf CommMonCat.{u} X where
  obj U := .of (Sections P U.unop)
  map i := CommMonCat.ofHom (restrictHom P i.unop)
  map_id U := by ext s; rfl
  map_comp i j := by ext s; rfl

def ordinarySheaf : TopCat.Sheaf CommMonCat.{u} X :=
  ⟨ordinaryPresheaf P, (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget
    (Opens.grothendieckTopology X) (ordinaryPresheaf P) (forget CommMonCat)).mpr
      (TopCat.subpresheafToTypes.isSheaf P)⟩

abbrev rawPresheaf : TopCat.Presheaf PointedCommMonCat.{u} X :=
  ordinaryPresheaf P ⋙ UnpointedMonoidComparison.adjoinZero

/-- The local presentation receives the pointwise zero-adjoined presheaf. -/
def rawUnit : rawPresheaf P ⟶ zeroPresheaf P where
  app U := rawToSection P U.unop
  naturality i j f := by
    apply MonoidWithZeroHom.ext
    intro a
    induction a using WithZero.recZeroCoe <;> rfl

/-- Pointwise zero adjoining embeds on every nonempty open. Empty opens are
excluded here and handled by the separate empty-section control. -/
theorem rawToSection_injective (U : Opens X) (x : U) : Function.Injective (rawToSection P U) := by
  intro a b h
  induction a using WithZero.recZeroCoe with
  | zero =>
    induction b using WithZero.recZeroCoe with
    | zero => rfl
    | coe b =>
      have e := congrArg (fun s => s.val x) h
      exact (WithZero.coe_ne_zero (show (b.val x : WithZero (T x.val)) = 0 from e.symm)).elim
  | coe a =>
    induction b using WithZero.recZeroCoe with
    | zero =>
      have e := congrArg (fun s => s.val x) h
      exact (WithZero.coe_ne_zero (show (a.val x : WithZero (T x.val)) = 0 from e)).elim
    | coe b =>
      congr 1
      apply Subtype.ext
      funext y
      exact WithZero.coe_injective (congrArg (fun s => s.val y) h)

/-- Local injectivity of the unit is checked on actual categorical germs. -/
theorem rawUnit_stalk_injective (x : X) : Function.Injective
    ((TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map (rawUnit P)) := by
  intro a b h
  obtain ⟨U, hxU, a, rfl⟩ := (rawPresheaf P).exists_germ_eq a
  obtain ⟨V, hxV, b, rfl⟩ := (rawPresheaf P).exists_germ_eq b
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.stalkFunctor_map_germ_apply] at h
  obtain ⟨W, hxW, iU, iV, he⟩ := (zeroPresheaf P).germ_eq x hxU hxV _ _ h
  apply (rawPresheaf P).germ_ext W hxW iU iV
  apply rawToSection_injective P W ⟨x, hxW⟩
  simp only [← NatTrans.naturality_apply] at he
  exact he

/-- Every germ of the local presentation comes from a raw section on a smaller open. -/
theorem rawUnit_stalk_surjective (x : X) : Function.Surjective
    ((TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map (rawUnit P)) := by
  intro a
  obtain ⟨U, hxU, s, rfl⟩ := (zeroPresheaf P).exists_germ_eq a
  obtain ⟨V, hxV, i, h⟩ := s.property ⟨x, hxU⟩
  have lift (b : WithZero (Sections P V))
      (hb : rawToSection P V b = zeroRestrict P i s) :
      ∃ z, (TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map (rawUnit P) z =
        (zeroPresheaf P).germ U x hxU s := by
    refine ⟨(rawPresheaf P).germ V x hxV b, ?_⟩
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    change (zeroPresheaf P).germ V x hxV (rawToSection P V b) = _
    rw [hb]
    exact (zeroPresheaf P).germ_res_apply i x hxV s
  rcases h with h | ⟨t, ht⟩
  · apply lift 0
    apply Subtype.ext
    funext y
    exact (h y).symm
  · apply lift (t : WithZero (Sections P V))
    apply Subtype.ext
    funext y
    exact (ht y).symm

instance rawUnit_stalk_isIso (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map (rawUnit P)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨rawUnit_stalk_injective P x, rawUnit_stalk_surjective P x⟩

/-- Compare the independently constructed local presentation with native sheafification. -/
def comparison : (UnpointedMonoidSheafification.adjoinZero X).obj (ordinarySheaf P) ⟶ zeroSheaf P :=
  (UnpointedMonoidSheafification.homEquiv X (ordinarySheaf P) (zeroSheaf P)).symm (rawUnit P)

theorem unit_comparison :
    UnpointedMonoidSheafification.unit X (ordinarySheaf P) ≫ (comparison P).hom = rawUnit P := by
  exact (UnpointedMonoidSheafification.homEquiv X (ordinarySheaf P) (zeroSheaf P)).apply_symm_apply _

instance comparison_stalk_isIso (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map (comparison P).hom) := by
  let u := UnpointedMonoidSheafification.unit X (ordinarySheaf P)
  have : IsIso ((TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map u) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x PointedCommMonCat _
  apply (isIso_comp_left_iff ((TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map u) _).mp
  rw [← Functor.map_comp]
  change IsIso ((TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map
    (UnpointedMonoidSheafification.unit X (ordinarySheaf P) ≫ (comparison P).hom))
  rw [unit_comparison]
  exact rawUnit_stalk_isIso P x

instance comparison_isIso : IsIso (comparison P) :=
  TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (comparison P)

/-- The local-zero model is proved to be the native sheafification. -/
def comparisonIso : (UnpointedMonoidSheafification.adjoinZero X).obj (ordinarySheaf P) ≅ zeroSheaf P :=
  asIso (comparison P)

end MonoidSheafZeroAdjoining

namespace UnpointedMonoidSheaf
open PointedMonoidAlgebra
variable (M : Type u) [CommMonoid M]

/-- The inverse spectrum homeomorphism, used as the actual affine base map. -/
def spectrumInverse : PointedMonoidSheaf.space (WithZero M) ⟶ space M :=
  TopCat.ofHom ⟨removePrime, (spectrumHomeomorph (M := M)).symm.continuous⟩

/-- Ordinary local fractions become pointed local fractions under the actual
prime-localization comparison, with both numerator and denominator preserved. -/
def sectionToPointed (U : Opens (space M)) (s : Sections M U) :
    PointedMonoidSheaf.Sections (WithZero M) ((Opens.map (spectrumInverse M)).obj U) := by
  refine ⟨fun q => (pointedPrimeLocalizationEquiv q.val).symm
    ((s.val ⟨removePrime q.val, q.property⟩ : (removePrime q.val).Localization) :
      WithZero (removePrime q.val).Localization), ?_⟩
  intro q
  obtain ⟨V, hqV, i, a, b, hb, hs⟩ := s.property ⟨removePrime q.val, q.property⟩
  refine ⟨(Opens.map (spectrumInverse M)).obj V, hqV,
    (Opens.map (spectrumInverse M)).map i, (a : WithZero M), (b : WithZero M), ?_, ?_⟩
  · intro r
    exact hb ⟨removePrime r.val, r.property⟩
  · intro r
    exact (congrArg (fun z : (removePrime r.val).Localization =>
      (pointedPrimeLocalizationEquiv r.val).symm (z : WithZero (removePrime r.val).Localization))
      (hs ⟨removePrime r.val, r.property⟩)).trans
        (pointedPrimeLocalizationEquiv_symm_mk r.val a ⟨b, hb ⟨removePrime r.val, r.property⟩⟩)

def sectionToPointedHom (U : Opens (space M)) : Sections M U →*
    PointedMonoidSheaf.Sections (WithZero M) ((Opens.map (spectrumInverse M)).obj U) where
  toFun := sectionToPointed M U
  map_one' := by apply Subtype.ext; funext q; exact map_one (pointedPrimeLocalizationEquiv q.val).symm
  map_mul' a b := by
    apply Subtype.ext
    funext q
    change (pointedPrimeLocalizationEquiv q.val).symm
      ((a.val ⟨removePrime q.val, q.property⟩ : WithZero (removePrime q.val).Localization) *
       (b.val ⟨removePrime q.val, q.property⟩ : WithZero (removePrime q.val).Localization)) = _
    exact map_mul (pointedPrimeLocalizationEquiv q.val).symm _ _

def pointedPushforward : TopCat.Sheaf PointedCommMonCat.{u} (space M) :=
  (TopCat.Sheaf.pushforward PointedCommMonCat (spectrumInverse M)).obj
    (PointedMonoidSheaf.structureSheaf (WithZero M))

/-- The raw map uses the algebraic WithZero universal property on each open. -/
def rawAffineMap : presheaf M ⋙ UnpointedMonoidComparison.adjoinZero ⟶
    (pointedPushforward M).presheaf where
  app U := WithZero.lift' (sectionToPointedHom M U.unop)
  naturality i j f := by
    apply MonoidWithZeroHom.ext
    intro a
    induction a using WithZero.recZeroCoe with
    | zero => rfl
    | coe a => rfl

/-- The affine pointed comparison is induced by the native sheafification universal property. -/
def affineSheafMap : (UnpointedMonoidSheafification.adjoinZero (space M)).obj (structureSheaf M) ⟶
    pointedPushforward M :=
  (UnpointedMonoidSheafification.homEquiv (space M) (structureSheaf M) (pointedPushforward M)).symm
    (rawAffineMap M)

theorem affineSheafMap_fac :
    UnpointedMonoidSheafification.unit (space M) (structureSheaf M) ≫ (affineSheafMap M).hom =
      rawAffineMap M :=
  (UnpointedMonoidSheafification.homEquiv (space M) (structureSheaf M)
    (pointedPushforward M)).apply_symm_apply _

def pointedStalkToOrdinary (q : PointedMonoidSpectrum.Prime (WithZero M)) :
    PointedMonoidSheaf.Stalk (WithZero M) q ≅ .of (WithZero (removePrime q).Localization) :=
  PointedCommMonCat.isoOfMulEquiv
    ((PointedMonoidSheaf.stalkEquiv (WithZero M) q).trans (pointedPrimeLocalizationEquiv q))

def rawStalkToOrdinary (p : Prime M) :
    TopCat.Presheaf.stalk (presheaf M ⋙ UnpointedMonoidComparison.adjoinZero) p ≅
      PointedCommMonCat.of (WithZero p.Localization) :=
  UnpointedMonoidSheafification.rawStalkIso (space M) (structureSheaf M) p ≪≫
    UnpointedMonoidComparison.adjoinZero.mapIso (stalkEquiv M p).toCommMonCatIso

/-- The raw affine comparison induces exactly the native prime-localization map on stalks. -/
theorem rawAffineMap_stalk (q : PointedMonoidSpectrum.Prime (WithZero M)) :
    (TopCat.Presheaf.stalkFunctor PointedCommMonCat (removePrime q)).map (rawAffineMap M) ≫
      (PointedMonoidSheaf.presheaf (WithZero M)).stalkPushforward PointedCommMonCat
        (spectrumInverse M) q ≫ (pointedStalkToOrdinary M q).hom =
      (rawStalkToOrdinary M (removePrime q)).hom := by
  apply TopCat.Presheaf.stalk_hom_ext (presheaf M ⋙ UnpointedMonoidComparison.adjoinZero)
  intro U hxU
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  erw [TopCat.Presheaf.stalkPushforward_germ_assoc]
  change _ = _ ≫ (UnpointedMonoidSheafification.rawStalkIso (space M) (structureSheaf M)
    (removePrime q)).hom ≫ _
  erw [UnpointedMonoidSheafification.rawStalkIso_germ_assoc]
  apply MonoidWithZeroHom.ext
  intro a
  induction a using WithZero.recZeroCoe with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | coe a =>
    change pointedPrimeLocalizationEquiv q
      (PointedMonoidSheaf.stalkEquiv (WithZero M) q
        ((PointedMonoidSheaf.presheaf (WithZero M)).germ _ q hxU (sectionToPointed M U a))) =
      ((stalkEquiv M (removePrime q) ((presheaf M).germ U (removePrime q) hxU a) :
        (removePrime q).Localization) : WithZero (removePrime q).Localization)
    erw [PointedMonoidSheaf.stalkEquiv_germ, stalkEquiv_germ]
    exact (pointedPrimeLocalizationEquiv q).apply_symm_apply _

instance rawAffineMap_stalk_isIso (p : Prime M) :
    IsIso ((TopCat.Presheaf.stalkFunctor PointedCommMonCat p).map (rawAffineMap M)) := by
  obtain ⟨q, rfl⟩ := (primeEquiv (M := M)).symm.surjective p
  have : IsIso ((PointedMonoidSheaf.presheaf (WithZero M)).stalkPushforward PointedCommMonCat
      (spectrumInverse M) q) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      (X := PointedMonoidSheaf.space (WithZero M)) (Y := space M)
      (f := spectrumInverse M) PointedCommMonCat
      (show Topology.IsInducing (spectrumInverse M) from (spectrumHomeomorph (M := M)).symm.isInducing)
      (PointedMonoidSheaf.presheaf (WithZero M)) q
  apply (isIso_comp_right_iff _
    ((PointedMonoidSheaf.presheaf (WithZero M)).stalkPushforward PointedCommMonCat
      (spectrumInverse M) q ≫ (pointedStalkToOrdinary M q).hom)).mp
  erw [rawAffineMap_stalk]
  exact (rawStalkToOrdinary M (removePrime q)).isIso_hom

instance affineSheafMap_stalk_isIso (p : Prime M) :
    IsIso ((TopCat.Presheaf.stalkFunctor PointedCommMonCat p).map (affineSheafMap M).hom) := by
  let u := UnpointedMonoidSheafification.unit (space M) (structureSheaf M)
  have : IsIso ((TopCat.Presheaf.stalkFunctor PointedCommMonCat p).map u) := by
    change IsIso ((TopCat.Presheaf.stalkFunctor PointedCommMonCat p).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology (space M))
        (presheaf M ⋙ UnpointedMonoidComparison.adjoinZero)))
    exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := space M) p PointedCommMonCat _
  apply (isIso_comp_left_iff ((TopCat.Presheaf.stalkFunctor PointedCommMonCat p).map u) _).mp
  rw [← Functor.map_comp]
  change IsIso ((TopCat.Presheaf.stalkFunctor PointedCommMonCat p).map
    (UnpointedMonoidSheafification.unit (space M) (structureSheaf M) ≫ (affineSheafMap M).hom))
  rw [affineSheafMap_fac]
  exact rawAffineMap_stalk_isIso M p

instance affineSheafMap_isIso : IsIso (affineSheafMap M) :=
  TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (affineSheafMap M)

/-- The zero-adjoined ordinary affine space uses native sheafification. -/
def zeroAdjoinedSpace : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u} where
  carrier := space M
  presheaf := ((UnpointedMonoidSheafification.adjoinZero (space M)).obj (structureSheaf M)).presheaf
  IsSheaf := ((UnpointedMonoidSheafification.adjoinZero (space M)).obj (structureSheaf M)).property

/-- Actual affine sheafed-space recovery, including the base homeomorphism and
localization-induced sheaf map. -/
def affineSpaceIso : PointedMonoidSheaf.sheafedSpace (WithZero M) ≅ zeroAdjoinedSpace M :=
  AlgebraicGeometry.SheafedSpace.fullyFaithfulForgetToPresheafedSpace.preimageIso
    (AlgebraicGeometry.PresheafedSpace.isoOfComponents
      (TopCat.isoOfHomeo (spectrumHomeomorph (M := M)).symm)
      ((TopCat.Sheaf.forget PointedCommMonCat (space M)).mapIso (asIso (affineSheafMap M))).symm)

end UnpointedMonoidSheaf
