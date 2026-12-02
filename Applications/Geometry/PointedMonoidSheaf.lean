import Applications.Geometry.PointedMonoidCategory
import Applications.Geometry.PointedMonoidSpectrum
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Geometry.RingedSpace.SheafedSpace

/-!
# Local-fraction structure sheaf of a pointed monoid

Sections are dependent functions into prime localizations that are locally a
single fraction. The local-predicate sheaf supplies gluing; the pointwise
pointed monoid operations make it a native pointed-monoid sheaf.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open PointedMonoidAlgebra PointedMonoidSpectrum
universe u
namespace PointedMonoidSheaf
variable (A : Type u) [CommMonoidWithZero A]

/-- The underlying topological spectrum. -/
abbrev space : TopCat.{u} := TopCat.of (Prime A)

/-- A dependent function represented by one fraction with denominator avoiding
all primes in its domain. -/
def fractions : TopCat.PrelocalPredicate (fun p : space A => p.Localization) where
  pred {U} f := ∃ a b : A, ∃ hb : ∀ p : U, b ∉ p.val,
    ∀ p : U, f p = (Localization.monoidOf p.val.complement).mk' a ⟨b, hb p⟩
  res i f h := by
    obtain ⟨a, b, hb, hf⟩ := h
    exact ⟨a, b, fun p => hb ⟨p.val, i.le p.property⟩, fun p => hf ⟨p.val, i.le p.property⟩⟩

/-- Local fractions, obtained from the single-fraction predicate. -/
def localFractions := (fractions A).sheafify

/-- Sections as actual locally fractional dependent functions. -/
abbrev Sections (U : Opens (space A)) :=
  {f : ∀ p : U, p.val.Localization // (localFractions A).pred f}

theorem fractions_zero (U : Opens (space A)) : (fractions A).pred (fun _ : U => 0) := by
  refine ⟨0, 1, fun p => p.val.one_not_mem', ?_⟩
  intro p
  exact ((Localization.monoidOf p.val.complement).mk'_zero _).symm

theorem fractions_one (U : Opens (space A)) : (fractions A).pred (fun _ : U => 1) := by
  refine ⟨1, 1, fun p => p.val.one_not_mem', ?_⟩
  intro p
  change 1 = (Localization.monoidOf p.val.complement).mk' 1 1
  rw [Submonoid.LocalizationMap.mk'_one, map_one]

theorem fractions_mul {U V : Opens (space A)}
    {f : ∀ p : U, p.val.Localization} {g : ∀ p : V, p.val.Localization}
    (hf : (fractions A).pred f) (hg : (fractions A).pred g) :
    (fractions A).pred (fun p : (U ⊓ V : Opens (space A)) =>
      f ⟨p.val, p.property.1⟩ * g ⟨p.val, p.property.2⟩) := by
  obtain ⟨a, b, hb, hf⟩ := hf
  obtain ⟨c, d, hd, hg⟩ := hg
  refine ⟨a * c, b * d, fun p => ?_, ?_⟩
  · exact fun h => ((mul_mem_iff p.val b d).mp h).elim
      (hb ⟨p.val, p.property.1⟩) (hd ⟨p.val, p.property.2⟩)
  · intro p
    dsimp only
    erw [hf, hg]
    exact ((Localization.monoidOf p.val.complement).mk'_mul a c _ _).symm

/-- Pointwise multiplication preserves local fractional sections. -/
def sectionsSubmonoid (U : Opens (space A)) :
    Submonoid (∀ p : U, p.val.Localization) where
  carrier := (localFractions A).pred
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (fractions_one A U)
  mul_mem' hf hg := TopCat.PrelocalPredicate.sheafify_inductionOn₂'
    (fractions A) (fractions A) (fractions A) (fun f g => f * g)
    (fun hf hg => fractions_mul A hf hg) hf hg

instance (U : Opens (space A)) : CommMonoidWithZero (Sections A U) where
  __ := (sectionsSubmonoid A U).toCommMonoid
  zero := ⟨0, TopCat.PrelocalPredicate.sheafifyOf (fractions_zero A U)⟩
  zero_mul f := Subtype.ext (funext fun p => zero_mul (f.val p))
  mul_zero f := Subtype.ext (funext fun p => mul_zero (f.val p))

/-- Restriction is restriction of the underlying dependent function. -/
def restrict {U V : Opens (space A)} (i : U ⟶ V) : Sections A V →*₀ Sections A U where
  toFun f := ⟨fun p => f.val ⟨p.val, i.le p.property⟩, (localFractions A).res i f.val f.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The pointed presheaf of local fractions. -/
def presheaf : TopCat.Presheaf PointedCommMonCat.{u} (space A) where
  obj U := .of (Sections A U.unop)
  map i := restrict A i.unop
  map_id U := by
    apply MonoidWithZeroHom.ext
    intro f
    apply Subtype.ext
    rfl
  map_comp i j := by
    apply MonoidWithZeroHom.ext
    intro f
    apply Subtype.ext
    rfl

/-- Forgetting the pointed operations recovers the native local-predicate presheaf. -/
theorem forget_presheaf : presheaf A ⋙ forget PointedCommMonCat =
    TopCat.subpresheafToTypes (localFractions A).toPrelocalPredicate := rfl

/-- The actual structure sheaf, with its local-predicate gluing proof. -/
def structureSheaf : TopCat.Sheaf PointedCommMonCat.{u} (space A) :=
  ⟨presheaf A, (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget
    (Opens.grothendieckTopology (space A)) (presheaf A) (forget PointedCommMonCat)).mpr
      (TopCat.subpresheafToTypes.isSheaf (localFractions A))⟩

/-- The affine pointed monoidal space, before the scheme category is introduced. -/
def sheafedSpace : AlgebraicGeometry.SheafedSpace PointedCommMonCat.{u} where
  carrier := space A
  presheaf := presheaf A
  IsSheaf := (structureSheaf A).property

/-- Evaluation at a point is a pointed homomorphism on sections. -/
def evaluation (U : Opens (space A)) (p : U) : Sections A U →*₀ p.val.Localization where
  toFun f := f.val p
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem evaluation_restrict {U V : Opens (space A)} (i : U ⟶ V)
    (p : U) (s : Sections A V) : evaluation A U p (restrict A i s) = evaluation A V ⟨p.val, i.le p.property⟩ s := rfl

/-- The empty open has a unique section, including for nontrivial monoids. -/
instance emptySections : Subsingleton (Sections A ⊥) := by
  constructor
  intro f g
  apply Subtype.ext
  funext p
  exact False.elim p.property

/-- A principal open as a native open subset. -/
def principalOpen (b : A) : Opens (space A) := ⟨basicOpen b, isOpen_basicOpen b⟩

/-- The section represented by a single fraction on its denominator open. -/
def fractionSection (a b : A) : Sections A (principalOpen A b) :=
  ⟨fun p => (Localization.monoidOf p.val.complement).mk' a ⟨b, p.property⟩,
    TopCat.PrelocalPredicate.sheafifyOf ⟨a, b, fun p => p.property, fun _ => rfl⟩⟩

/-- The native categorical stalk of the constructed pointed presheaf. -/
abbrev Stalk (p : Prime A) := (presheaf A).stalk p

/-- The native germ map, exposed as a pointed homomorphism. -/
def germ (U : Opens (space A)) (p : Prime A) (hp : p ∈ U) : Sections A U →*₀ Stalk A p :=
  (presheaf A).germ U p hp

/-- Evaluation on neighborhoods forms a pointed cocone. -/
def stalkCocone (p : Prime A) : Cocone ((OpenNhds.inclusion p).op ⋙ presheaf A) where
  pt := .of p.Localization
  ι := {
    app U := evaluation A U.unop.val ⟨p, U.unop.property⟩
    naturality i j f := by
      apply MonoidWithZeroHom.ext
      intro s
      rfl }

/-- Evaluation sends the actual categorical stalk to the prime localization. -/
def stalkEvaluation (p : Prime A) : Stalk A p →*₀ p.Localization :=
  colimit.desc _ (stalkCocone A p)

@[simp] theorem stalkEvaluation_germ (U : Opens (space A)) (p : Prime A) (hp : p ∈ U)
    (s : Sections A U) : stalkEvaluation A p (germ A U p hp s) = s.val ⟨p, hp⟩ := by
  exact congrArg (fun f => f s) (colimit.ι_desc (stalkCocone A p) (op ⟨U, hp⟩))

/-- Every prime-localization fraction is the value of a germ of a fraction section. -/
theorem stalkEvaluation_surjective (p : Prime A) : Function.Surjective (stalkEvaluation A p) := by
  intro z
  obtain ⟨a, b, rfl⟩ := (Localization.monoidOf p.complement).mk'_surjective z
  refine ⟨germ A (principalOpen A b) p b.property (fractionSection A a b), ?_⟩
  exact stalkEvaluation_germ A _ _ _ _

/-- Equality in a prime localization spreads to a neighborhood. The extra
localization multiplier is retained, so cancellation is not assumed. -/
theorem eq_near_of_value_eq {U V : Opens (space A)} (s : Sections A U) (t : Sections A V)
    (p : Prime A) (hpU : p ∈ U) (hpV : p ∈ V)
    (h : s.val ⟨p, hpU⟩ = t.val ⟨p, hpV⟩) :
    ∃ (W : Opens (space A)) (_ : p ∈ W) (iU : W ⟶ U) (iV : W ⟶ V),
      restrict A iU s = restrict A iV t := by
  obtain ⟨U', hpU', iU', a, b, hb, hs⟩ := s.property ⟨p, hpU⟩
  obtain ⟨V', hpV', iV', c, d, hd, ht⟩ := t.property ⟨p, hpV⟩
  have heq : (Localization.monoidOf p.complement).mk' a ⟨b, hb ⟨p, hpU'⟩⟩ =
      (Localization.monoidOf p.complement).mk' c ⟨d, hd ⟨p, hpV'⟩⟩ :=
    (hs ⟨p, hpU'⟩).symm.trans (h.trans (ht ⟨p, hpV'⟩))
  obtain ⟨r, hr⟩ := (Localization.monoidOf p.complement).eq.mp heq
  let W := (U' ⊓ V') ⊓ principalOpen A r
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
theorem stalkEvaluation_injective (p : Prime A) : Function.Injective (stalkEvaluation A p) := by
  intro x y h
  obtain ⟨U, hpU, s, rfl⟩ := (presheaf A).exists_germ_eq x
  obtain ⟨V, hpV, t, rfl⟩ := (presheaf A).exists_germ_eq y
  change stalkEvaluation A p (germ A U p hpU s) = stalkEvaluation A p (germ A V p hpV t) at h
  have hval := (stalkEvaluation_germ A U p hpU s).symm.trans
    (h.trans (stalkEvaluation_germ A V p hpV t))
  obtain ⟨W, hpW, iU, iV, heq⟩ := eq_near_of_value_eq A s t p hpU hpV hval
  exact (presheaf A).germ_ext W hpW iU iV heq

/-- The actual categorical stalk is canonically the prime localization. -/
def stalkEquiv (p : Prime A) : Stalk A p ≃* p.Localization :=
  MulEquiv.ofBijective (stalkEvaluation A p)
    ⟨stalkEvaluation_injective A p, stalkEvaluation_surjective A p⟩

@[simp] theorem stalkEquiv_germ (U : Opens (space A)) (p : Prime A) (hp : p ∈ U)
    (s : Sections A U) : stalkEquiv A p (germ A U p hp s) = s.val ⟨p, hp⟩ :=
  stalkEvaluation_germ A U p hp s


/-- Evaluation is bijective when the selected point has no smaller open
neighborhood inside the section domain. -/
theorem evaluation_bijective_of_minimal (U : Opens (space A)) (p : U)
    (hmin : ∀ W : Opens (space A), p.val ∈ W → U ≤ W) :
    Function.Bijective (evaluation A U p) := by
  constructor
  · intro s t h
    obtain ⟨W, hpW, iU, iV, heq⟩ := eq_near_of_value_eq A s t p.val p.property p.property h
    apply Subtype.ext
    funext q
    exact congrArg (fun f : Sections A W => f.val ⟨q.val, hmin W hpW q.property⟩) heq
  · intro z
    obtain ⟨a, b, rfl⟩ := (Localization.monoidOf p.val.complement).mk'_surjective z
    have hb : U ≤ principalOpen A b := hmin _ b.property
    refine ⟨restrict A (homOfLE hb) (fractionSection A a b), ?_⟩
    rfl

/-- Sections over an open with a minimal point are its localization at that point. -/
def evaluationEquivOfMinimal (U : Opens (space A)) (p : U)
    (hmin : ∀ W : Opens (space A), p.val ∈ W → U ≤ W) :
    Sections A U ≃* p.val.Localization :=
  MulEquiv.ofBijective (evaluation A U p) (evaluation_bijective_of_minimal A U p hmin)

/-- Every monoid element defines a section by its images in the prime localizations. -/
def sectionOf (U : Opens (space A)) : A →*₀ Sections A U where
  toFun a := ⟨fun p => PointedMonoidLocalization.of p.val.complement a,
    TopCat.PrelocalPredicate.sheafifyOf ⟨a, 1, fun p => p.val.one_not_mem', by
      intro p
      exact ((Localization.monoidOf p.val.complement).mk'_one a).symm⟩⟩
  map_zero' := by apply Subtype.ext; funext p; exact map_zero _
  map_one' := by apply Subtype.ext; funext p; exact map_one _
  map_mul' a b := by apply Subtype.ext; funext p; exact map_mul _ a b

@[simp] theorem restrict_sectionOf {U V : Opens (space A)} (i : U ⟶ V) (a : A) :
    restrict A i (sectionOf A V a) = sectionOf A U a := rfl

/-- Principal-open recovery when the localization is nontrivial. -/
def principalEquivNontrivial (a : A) [Nontrivial (Localization (Submonoid.powers a))] :
    Sections A (principalOpen A a) ≃* Localization (Submonoid.powers a) :=
  (evaluationEquivOfMinimal A (principalOpen A a)
    ⟨localizationClosedPoint (Submonoid.powers a), localizationClosedPoint_mem_principal a⟩
    (fun W hp => principal_subset_of_localizationClosedPoint_mem a W.isOpen hp)).trans
    (localizationClosedEquiv (Submonoid.powers a))

@[simp] theorem principalEquivNontrivial_sectionOf (a b : A)
    [Nontrivial (Localization (Submonoid.powers a))] :
    principalEquivNontrivial A a (sectionOf A (principalOpen A a) b) =
      PointedMonoidLocalization.of (Submonoid.powers a) b :=
  localizationClosedEquiv_of (Submonoid.powers a) b

/-- Principal-open sections are the principal localization, including the empty
open arising from a trivial localization. -/
def principalEquiv (a : A) :
    Sections A (principalOpen A a) ≃* Localization (Submonoid.powers a) := by
  classical
  by_cases h : Nontrivial (Localization (Submonoid.powers a))
  · letI := h
    exact principalEquivNontrivial A a
  · letI : Subsingleton (Localization (Submonoid.powers a)) :=
      not_nontrivial_iff_subsingleton.mp h
    have hempty : IsEmpty (principalOpen A a) :=
      ⟨fun p => isEmptyElim ((principalHomeomorph a).symm p)⟩
    letI : Subsingleton (Sections A (principalOpen A a)) :=
      ⟨fun s t => Subtype.ext (funext fun p => (hempty.false p).elim)⟩
    exact
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _ }

@[simp] theorem principalEquiv_sectionOf (a b : A) :
    principalEquiv A a (sectionOf A (principalOpen A a) b) =
      PointedMonoidLocalization.of (Submonoid.powers a) b := by
  classical
  unfold principalEquiv
  split
  · exact principalEquivNontrivial_sectionOf A a b
  · letI : Subsingleton (Localization (Submonoid.powers a)) :=
      not_nontrivial_iff_subsingleton.mp (by assumption)
    exact Subsingleton.elim _ _

/-- Inverting one has no effect on a pointed monoid. -/
def powersOneEquiv : Localization (Submonoid.powers (1 : A)) ≃* A := by
  let f : Localization (Submonoid.powers (1 : A)) →*₀ A :=
    PointedMonoidLocalization.lift _ (MonoidWithZeroHom.id A) (by
      rintro ⟨s, n, rfl⟩
      simpa using (isUnit_one : IsUnit (1 : A)))
  let g := PointedMonoidLocalization.of (Submonoid.powers (1 : A))
  have hfg : ∀ a, f (g a) = a := fun a => PointedMonoidLocalization.lift_of _ _ _ a
  have hgf : g.comp f = MonoidWithZeroHom.id _ := by
    apply PointedMonoidLocalization.hom_ext
    intro a
    change g (f (g a)) = g a
    rw [hfg]
  exact
    { toFun := f
      invFun := g
      left_inv := fun x => congrArg (fun h => h x) hgf
      right_inv := hfg
      map_mul' := f.map_mul }

@[simp] theorem powersOneEquiv_of (a : A) :
    powersOneEquiv A (PointedMonoidLocalization.of (Submonoid.powers (1 : A)) a) = a := by
  unfold powersOneEquiv
  exact PointedMonoidLocalization.lift_of (B := A) _ _ _ a

@[simp] theorem principalOpen_one : principalOpen A 1 = ⊤ :=
  SetLike.coe_injective basicOpen_one

/-- Equal open domains give the canonical equality transport on sections. -/
def sectionsCongr {U V : Opens (space A)} (h : U = V) : Sections A U ≃* Sections A V :=
  h ▸ MulEquiv.refl _

@[simp] theorem sectionsCongr_sectionOf {U V : Opens (space A)} (h : U = V) (a : A) :
    sectionsCongr A h (sectionOf A U a) = sectionOf A V a := by
  cases h
  rfl

/-- Global sections recover the original pointed monoid, including the trivial monoid. -/
def globalEquiv : Sections A ⊤ ≃* A :=
  ((sectionsCongr A (principalOpen_one A).symm).trans (principalEquiv A 1)).trans
    (powersOneEquiv A)

@[simp] theorem globalEquiv_sectionOf (a : A) : globalEquiv A (sectionOf A ⊤ a) = a := by
  change powersOneEquiv A (principalEquiv A 1
    (sectionsCongr A (principalOpen_one A).symm (sectionOf A ⊤ a))) = a
  rw [sectionsCongr_sectionOf, principalEquiv_sectionOf, powersOneEquiv_of]

/-- Restriction expressed in recovered principal-localization coordinates. -/
def principalRestriction (a b : A) (h : principalOpen A b ≤ principalOpen A a) :
    Localization (Submonoid.powers a) →*₀ Localization (Submonoid.powers b) :=
  (principalEquiv A b).toMonoidWithZeroHom.comp
    ((restrict A (homOfLE h)).comp (principalEquiv A a).symm.toMonoidWithZeroHom)

@[simp] theorem principalRestriction_of (a b c : A)
    (h : principalOpen A b ≤ principalOpen A a) :
    principalRestriction A a b h (PointedMonoidLocalization.of (Submonoid.powers a) c) =
      PointedMonoidLocalization.of (Submonoid.powers b) c := by
  have hinv : (principalEquiv A a).symm
      (PointedMonoidLocalization.of (Submonoid.powers a) c) =
      sectionOf A (principalOpen A a) c :=
    (principalEquiv A a).symm_apply_eq.mpr (principalEquiv_sectionOf A a c).symm
  change principalEquiv A b (restrict A (homOfLE h)
    ((principalEquiv A a).symm (PointedMonoidLocalization.of (Submonoid.powers a) c))) = _
  rw [hinv, restrict_sectionOf, principalEquiv_sectionOf]

/-- The recovered restriction is the unique localization map with these generator images. -/
theorem principalRestriction_unique (a b : A)
    (h : principalOpen A b ≤ principalOpen A a)
    (f : Localization (Submonoid.powers a) →*₀ Localization (Submonoid.powers b))
    (hf : ∀ c, f (PointedMonoidLocalization.of (Submonoid.powers a) c) =
      PointedMonoidLocalization.of (Submonoid.powers b) c) :
    f = principalRestriction A a b h := by
  apply PointedMonoidLocalization.hom_ext
  intro c
  exact (hf c).trans (principalRestriction_of A a b c h).symm

/-- For an inclusion of denominator submonoids, sheaf restriction agrees with
the already constructed native localization map. -/
theorem principalRestriction_eq_map (a b : A)
    (h : principalOpen A b ≤ principalOpen A a)
    (hab : Submonoid.powers a ≤ Submonoid.powers b) :
    principalRestriction A a b h =
      PointedMonoidLocalization.map (Submonoid.powers a)
        (T := Submonoid.powers b) (MonoidWithZeroHom.id A) hab := by
  apply PointedMonoidLocalization.hom_ext
  intro c
  rw [principalRestriction_of]
  erw [PointedMonoidLocalization.map_of]
  rfl

section Maps
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A} {B : Type u} [CommMonoidWithZero B]

/-- The continuous inverse-image map on pointed prime spectra. -/
def spectrumMap (f : A →*₀ B) : space B ⟶ space A :=
  TopCat.ofHom ⟨comap f, continuous_comap f⟩

/-- Pullback of local-fraction sections along a pointed monoid map. -/
def sectionMap (f : A →*₀ B) (U : Opens (space A)) :
    Sections A U →*₀ Sections B ((Opens.map (spectrumMap f)).obj U) where
  toFun s := ⟨fun q => primeMap f q.val (s.val ⟨comap f q.val, q.property⟩), by
    intro q
    obtain ⟨W, hq, i, a, b, hb, hs⟩ := s.property ⟨comap f q.val, q.property⟩
    refine ⟨(Opens.map (spectrumMap f)).obj W, hq,
      homOfLE (fun r hr => i.le hr), f a, f b,
      fun r => hb ⟨comap f r.val, r.property⟩, ?_⟩
    intro r
    change primeMap f r.val (s.val ⟨comap f r.val, i.le r.property⟩) = _
    have hr := hs ⟨comap f r.val, r.property⟩
    change s.val ⟨comap f r.val, i.le r.property⟩ = _ at hr
    rw [hr]
    exact primeMap_mk f r.val a ⟨b, hb ⟨comap f r.val, r.property⟩⟩⟩
  map_zero' := by apply Subtype.ext; funext q; exact map_zero _
  map_one' := by apply Subtype.ext; funext q; exact map_one _
  map_mul' s t := by apply Subtype.ext; funext q; exact map_mul _ _ _

/-- The affine map as a morphism of native sheafed spaces. -/
def affineMap (f : A →*₀ B) : sheafedSpace B ⟶ sheafedSpace A :=
  InducedCategory.homMk
    { base := spectrumMap f
      c :=
        { app := fun U => sectionMap f U.unop
          naturality := by
            intro U V i
            apply MonoidWithZeroHom.ext
            intro s
            apply Subtype.ext
            rfl } }

@[simp] theorem sectionMap_sectionOf (f : A →*₀ B) (U : Opens (space A)) (a : A) :
    sectionMap f U (sectionOf A U a) =
      sectionOf B ((Opens.map (spectrumMap f)).obj U) (f a) := by
  apply Subtype.ext
  funext q
  exact primeMap_of f q.val a

/-- Under the proved stalk equivalences, the native stalk map is the prime-localization map. -/
theorem affineMap_stalk (f : A →*₀ B) (q : Prime B)
    (x : Stalk A (comap f q)) :
    stalkEquiv B q ((affineMap f).hom.stalkMap q x) =
      primeMap f q (stalkEquiv A (comap f q) x) := by
  obtain ⟨U, hq, s, rfl⟩ := (presheaf A).exists_germ_eq x
  have hg := AlgebraicGeometry.PresheafedSpace.stalkMap_germ_apply
    (affineMap f).hom U q hq s
  change (affineMap f).hom.stalkMap q (germ A U (comap f q) hq s) =
    germ B ((Opens.map (spectrumMap f)).obj U) q hq (sectionMap f U s) at hg
  change stalkEquiv B q ((affineMap f).hom.stalkMap q
    (germ A U (comap f q) hq s)) =
    primeMap f q (stalkEquiv A (comap f q) (germ A U (comap f q) hq s))
  rw [hg]
  erw [stalkEquiv_germ, stalkEquiv_germ]
  rfl

/-- The affine morphism has local maps on its actual categorical stalks. -/
instance affineMap_stalk_isLocalHom (f : A →*₀ B) (q : Prime B) :
    IsLocalHom (show Stalk A (comap f q) →*₀ Stalk B q from
      (affineMap f).hom.stalkMap q) where
  map_nonunit x hx := by
    have h := hx.map (stalkEquiv B q)
    erw [affineMap_stalk] at h
    simpa using ((h.of_map (primeMap f q) _).map (stalkEquiv A (comap f q)).symm)

/-- Recover a pointed monoid map from the map on global sections. -/
def globalMap (F : sheafedSpace B ⟶ sheafedSpace A) : A →*₀ B :=
  (globalEquiv B).toMonoidWithZeroHom.comp
    ((F.hom.c.app (op ⊤)).comp (sectionOf A ⊤))

@[simp] theorem globalMap_affineMap (f : A →*₀ B) : globalMap (affineMap f) = f := by
  apply MonoidWithZeroHom.ext
  intro a
  change globalEquiv B (sectionMap f ⊤ (sectionOf A ⊤ a)) = f a
  rw [sectionMap_sectionOf]
  exact globalEquiv_sectionOf B (f a)

/-- Every global section is recovered from its global monoid element. -/
@[simp] theorem sectionOf_globalEquiv (s : Sections A ⊤) :
    sectionOf A ⊤ (globalEquiv A s) = s := by
  apply (globalEquiv A).injective
  exact globalEquiv_sectionOf A (globalEquiv A s)

/-- A native stalk map expressed in the proved localization coordinates. -/
def stalkMapOnLocalizations (F : sheafedSpace B ⟶ sheafedSpace A) (q : Prime B) :
    (F.hom.base q).Localization →*₀ q.Localization :=
  (stalkEquiv B q).toMonoidWithZeroHom.comp
    ((show Stalk A (F.hom.base q) →*₀ Stalk B q from F.hom.stalkMap q).comp
      (stalkEquiv A (F.hom.base q)).symm.toMonoidWithZeroHom)

/-- Locality is required on the actual native stalk maps. -/
def LocalStalkMaps (F : sheafedSpace B ⟶ sheafedSpace A) : Prop :=
  ∀ q, IsLocalHom (show Stalk A (F.hom.base q) →*₀ Stalk B q from F.hom.stalkMap q)

/-- Global-section recovery commutes with every native stalk map. -/
theorem stalkMapOnLocalizations_of (F : sheafedSpace B ⟶ sheafedSpace A)
    (q : Prime B) (a : A) :
    stalkMapOnLocalizations F q (PointedMonoidLocalization.of (F.hom.base q).complement a) =
      PointedMonoidLocalization.of q.complement (globalMap F a) := by
  have hinv : (stalkEquiv A (F.hom.base q)).symm
      (PointedMonoidLocalization.of (F.hom.base q).complement a) =
      germ A ⊤ (F.hom.base q) (by trivial) (sectionOf A ⊤ a) := by
    apply (stalkEquiv A (F.hom.base q)).injective
    rw [MulEquiv.apply_symm_apply]
    exact (stalkEquiv_germ A ⊤ (F.hom.base q) (by trivial) (sectionOf A ⊤ a)).symm
  change stalkEquiv B q (F.hom.stalkMap q
    ((stalkEquiv A (F.hom.base q)).symm
      (PointedMonoidLocalization.of (F.hom.base q).complement a))) = _
  rw [hinv]
  have hg := AlgebraicGeometry.PresheafedSpace.stalkMap_germ_apply F.hom ⊤ q (by trivial)
    (sectionOf A ⊤ a)
  erw [hg]
  have hs := sectionOf_globalEquiv (F.hom.c.app (op ⊤) (sectionOf A ⊤ a))
  change sectionOf B ⊤ (globalMap F a) = F.hom.c.app (op ⊤) (sectionOf A ⊤ a) at hs
  change stalkEquiv B q (germ B ⊤ q (by trivial)
    (F.hom.c.app (op ⊤) (sectionOf A ⊤ a))) = _
  rw [← hs]
  exact stalkEquiv_germ B ⊤ q (by trivial) (sectionOf B ⊤ (globalMap F a))

/-- The local stalk condition is preserved by the localization coordinates. -/
theorem local_stalkMapOnLocalizations (F : sheafedSpace B ⟶ sheafedSpace A)
    (hF : LocalStalkMaps F) (q : Prime B) : IsLocalHom (stalkMapOnLocalizations F q) := by
  letI := hF q
  constructor
  intro x hx
  have hx' := hx.map (stalkEquiv B q).symm
  change IsUnit ((stalkEquiv B q).symm (stalkEquiv B q
    (F.hom.stalkMap q ((stalkEquiv A (F.hom.base q)).symm x)))) at hx'
  erw [MulEquiv.symm_apply_apply] at hx'
  have h := IsUnit.of_map (show Stalk A (F.hom.base q) →*₀ Stalk B q from
    F.hom.stalkMap q) _ hx'
  simpa using h.map (stalkEquiv A (F.hom.base q))

/-- Locality determines the map on points from the recovered global monoid map. -/
theorem base_eq_comap_globalMap (F : sheafedSpace B ⟶ sheafedSpace A)
    (hF : LocalStalkMaps F) (q : Prime B) : F.hom.base q = comap (globalMap F) q := by
  letI := local_stalkMapOnLocalizations F hF q
  apply (SetLike.coe_injective : Function.Injective (fun p : Prime A => (p : Set A)))
  ext a
  apply not_iff_not.mp
  let p : Prime A := F.hom.base q
  change a ∉ p ↔ globalMap F a ∉ q
  rw [← isUnit_of_iff, ← isUnit_of_iff, ← stalkMapOnLocalizations_of F q a]
  exact (isUnit_map_iff (stalkMapOnLocalizations F q) _).symm

/-- An affine sheafed-space morphism is determined by its point map and global sections. -/
theorem hom_ext_globalMap (F G : sheafedSpace B ⟶ sheafedSpace A)
    (hb : F.hom.base = G.hom.base) (hg : globalMap F = globalMap G) : F = G := by
  obtain ⟨f, fc⟩ := F
  obtain ⟨g, gc⟩ := G
  obtain rfl : f = g := hb
  apply AlgebraicGeometry.SheafedSpace.hom_stalk_ext
    (InducedCategory.homMk ⟨f, fc⟩ : sheafedSpace B ⟶ sheafedSpace A)
    (InducedCategory.homMk ⟨f, gc⟩ : sheafedSpace B ⟶ sheafedSpace A) rfl
  intro q
  erw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    Category.id_comp]
  have hloc : stalkMapOnLocalizations (InducedCategory.homMk ⟨f, fc⟩) q =
      stalkMapOnLocalizations (InducedCategory.homMk ⟨f, gc⟩) q := by
    apply PointedMonoidLocalization.hom_ext
    intro a
    exact (stalkMapOnLocalizations_of (InducedCategory.homMk ⟨f, fc⟩) q a).trans
      ((congrArg (fun k : A →*₀ B => PointedMonoidLocalization.of q.complement (k a)) hg).trans
        (stalkMapOnLocalizations_of (InducedCategory.homMk ⟨f, gc⟩) q a).symm)
  apply MonoidWithZeroHom.ext
  intro x
  apply (stalkEquiv B q).injective
  have h := congrArg (fun h => h (stalkEquiv A (f q) x)) hloc
  change stalkEquiv B q ((AlgebraicGeometry.PresheafedSpace.Hom.stalkMap ⟨f, fc⟩ q)
      ((stalkEquiv A (f q)).symm (stalkEquiv A (f q) x))) =
    stalkEquiv B q ((AlgebraicGeometry.PresheafedSpace.Hom.stalkMap ⟨f, gc⟩ q)
      ((stalkEquiv A (f q)).symm (stalkEquiv A (f q) x))) at h
  erw [MulEquiv.symm_apply_apply] at h
  exact h

/-- Every affine morphism with local stalk maps is induced by its global monoid map. -/
theorem affineMap_globalMap (F : sheafedSpace B ⟶ sheafedSpace A)
    (hF : LocalStalkMaps F) : affineMap (globalMap F) = F := by
  apply hom_ext_globalMap
  · apply ConcreteCategory.hom_ext
    intro q
    exact (base_eq_comap_globalMap F hF q).symm
  · exact globalMap_affineMap _

/-- Full affine Hom recovery, with locality imposed on native categorical stalk maps. -/
def affineHomEquiv : (A →*₀ B) ≃
    {F : sheafedSpace B ⟶ sheafedSpace A // LocalStalkMaps F} where
  toFun f := ⟨affineMap f, fun q => affineMap_stalk_isLocalHom f q⟩
  invFun F := globalMap F.val
  left_inv := globalMap_affineMap
  right_inv F := Subtype.ext (affineMap_globalMap F.val F.property)

@[simp] theorem affineMap_id : affineMap (MonoidWithZeroHom.id A) = 𝟙 (sheafedSpace A) := by
  apply hom_ext_globalMap
  · apply ConcreteCategory.hom_ext
    intro p
    exact comap_id p
  · apply MonoidWithZeroHom.ext
    intro a
    rw [globalMap_affineMap]
    change a = globalEquiv A (sectionOf A ⊤ a)
    exact (globalEquiv_sectionOf A a).symm

/-- Affine maps reverse composition of pointed monoid maps. -/
@[simp] theorem affineMap_comp {C : Type u} [CommMonoidWithZero C]
    (f : A →*₀ B) (g : B →*₀ C) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f := by
  apply hom_ext_globalMap
  · apply ConcreteCategory.hom_ext
    intro p
    exact comap_comp f g p
  · apply MonoidWithZeroHom.ext
    intro a
    rw [globalMap_affineMap]
    change g (f a) = globalEquiv C (sectionMap g ⊤ (sectionMap f ⊤ (sectionOf A ⊤ a)))
    have hf : sectionMap f ⊤ (sectionOf A ⊤ a) = sectionOf B ⊤ (f a) :=
      sectionMap_sectionOf f ⊤ a
    have hg : sectionMap g ⊤ (sectionOf B ⊤ (f a)) = sectionOf C ⊤ (g (f a)) :=
      sectionMap_sectionOf g ⊤ (f a)
    rw [hf, hg]
    exact (globalEquiv_sectionOf C (g (f a))).symm

end Maps

end PointedMonoidSheaf
