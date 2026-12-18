import Applications.Geometry.PluckerOrdinaryGlue

/-! Normalized coordinates on every open in a Plücker chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace Applications.Matroid.PluckerCharts.Ordinary

variable {T : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S]

def readAffine (f : T ⟶ Spec (CommRingCat.of R)) : R →+* Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop).hom

lemma read_comp (f : T ⟶ Spec (CommRingCat.of S)) (g : R →+* S) (x : R) :
    readAffine (f ≫ Spec.map (CommRingCat.ofHom g)) x = readAffine f (g x) := by
  rw [readAffine, Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality]
  rfl

variable {j k : Coordinate}

theorem in_two_charts (f : T ⟶ affine j) (g : T ⟶ affine k)
    (h : f ≫ inclusion j = g ≫ inclusion k) (i : Coordinate) :
    readAffine f (IntegralChart.coordinate j k) * readAffine g (IntegralChart.coordinate k i) =
      readAffine f (IntegralChart.coordinate j i) := by
  let p := (overlap_pullback j k).lift f g h
  have hf : p ≫ first j k = f := (overlap_pullback j k).lift_fst f g h
  have hg : p ≫ second j k = g := (overlap_pullback j k).lift_snd f g h
  rw [← hf, ← hg, second, ← Category.assoc, first, first, read_comp,
    read_comp, read_comp, read_comp, restrict_coord, restrict_coord, restrict_coord,
    mul_comm, ← map_mul, pivot_mul]

variable {V W : quadricScheme.Opens}

def project (h : V ≤ patch j) : V.toScheme ⟶ affine j :=
  IsOpenImmersion.lift (inclusion j) V.ι (by
    change V.ι.opensRange ≤ (inclusion j).opensRange
    rwa [Scheme.Opens.opensRange_ι, image])

@[reassoc] lemma project_fac (h : V ≤ patch j) : project h ≫ inclusion j = V.ι :=
  IsOpenImmersion.lift_fac _ _ _

def values (h : V ≤ patch j) : IntegralChart.Carrier j →+* Γ(quadricScheme, V) :=
  V.topIso.hom.hom.comp (readAffine (project h))

def coeff (h : V ≤ patch j) (i : Coordinate) := values h (IntegralChart.coordinate j i)

lemma coeff_self (h : V ≤ patch j) : coeff h j = 1 := by simp [coeff]

lemma coeff_mul (h : V ≤ patch j) (g : V ≤ patch k) (i : Coordinate) :
    coeff h k * coeff g i = coeff h i := by
  unfold coeff values
  simp only [RingHom.comp_apply, ← map_mul]
  rw [in_two_charts (project h) (project g) (by rw [project_fac, project_fac])]

lemma coeff_restrict (a : V ≤ W) (h : W ≤ patch j) (i : Coordinate) :
    quadricScheme.presheaf.map (homOfLE a).op (coeff h i) = coeff (a.trans h) i := by
  have e : quadricScheme.homOfLE a ≫ project h = project (a.trans h) := by
    rw [← cancel_mono (inclusion j), Category.assoc, project_fac, project_fac, Scheme.homOfLE_ι]
  have t : (quadricScheme.homOfLE a).appTop ≫ V.topIso.hom =
      W.topIso.hom ≫ quadricScheme.presheaf.map (homOfLE a).op :=
    quadricScheme.restrictFunctorΓ.hom.naturality (homOfLE a).op
  unfold coeff values readAffine
  rw [← e, Scheme.Hom.comp_appTop]
  simp only [RingHom.comp_apply, CommRingCat.hom_comp]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom t.symm) _

instance projectIso (j : Coordinate) : IsIso (project (j := j) le_rfl) := by
  let e := IsOpenImmersion.isoOfRangeEq (patch j).ι (inclusion j) (by
    change ((patch j).ι.opensRange : Set quadricScheme) = ((inclusion j).opensRange : Set quadricScheme)
    rw [Scheme.Opens.opensRange_ι, image])
  exact inferInstanceAs (IsIso e.hom)

/-- Pull back a coefficient along a test mapping into its chart. -/
def testMap (f : T ⟶ affine j) : Γ(quadricScheme, patch j) →+* Γ(T, ⊤) :=
  ((patch j).topIso.inv ≫ (f ≫ inv (project (j := j) le_rfl)).appTop).hom

lemma test_coeff (f : T ⟶ affine j) (i : Coordinate) :
    testMap f (coeff (j := j) le_rfl i) = readAffine f (IntegralChart.coordinate j i) := by
  have e : (f ≫ inv (project (j := j) le_rfl)) ≫ project (j := j) le_rfl = f := by simp
  have r := congrArg Scheme.Hom.appTop e
  rw [Scheme.Hom.comp_appTop] at r
  unfold testMap coeff values readAffine
  simp only [RingHom.comp_apply, CommRingCat.hom_comp]
  simp only [← CommRingCat.comp_apply, Category.assoc, Iso.hom_inv_id_assoc, r]

def pointMap (f : IntegralChart.Carrier j →+* R) : Γ(quadricScheme, patch j) →+* R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp (testMap (Spec.map (CommRingCat.ofHom f)))

lemma point_coeff (f : IntegralChart.Carrier j →+* R) (i : Coordinate) :
    pointMap f (coeff (j := j) le_rfl i) = (IntegralChart.homEquiv j f).val i := by
  rw [pointMap, RingHom.comp_apply, test_coeff, readAffine,
    ← Scheme.ΓSpecIso_inv_naturality, IntegralChart.homEquiv_apply]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (show (CommRingCat.ofHom f ≫ (Scheme.ΓSpecIso _).inv) ≫ (Scheme.ΓSpecIso _).hom =
      CommRingCat.ofHom f by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])) _

theorem scalar_change (f : IntegralChart.Carrier j →+* R) (g : R →+* S) (i : Coordinate) :
    pointMap (g.comp f) (coeff (j := j) le_rfl i) = g (pointMap f (coeff (j := j) le_rfl i)) := by
  rw [point_coeff, point_coeff, IntegralChart.homEquiv_natural]
  rfl

end Applications.Matroid.PluckerCharts.Ordinary
