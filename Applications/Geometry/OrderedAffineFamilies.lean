import Applications.Matroid.PrimitivePlucker
import Applications.Geometry.OrderedFamilyClassification
import Applications.Geometry.BandAffineMaps

/-! # Generated ordered families over affine bands -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TopologicalSpace Opposite BandScalarSheaf BandLine
universe u
namespace Applications.Matroid.PluckerBand
open Coefficients
variable {E B C : Type u} {r : ℕ} [CommMonoidWithZero B] [NullRelation B] [Band B]
  [CommMonoidWithZero C] [NullRelation C] [Band C]

abbrev affineSheaf (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B] :=
  (BandSpace.affineEnrichment B).sheaf

theorem read_constant (b : B) :
    (BandScheme.globalIso B).hom (BandSheaf.constant ⊤ b) = b := by
  rw [BandScheme.globalIso_apply]
  exact PointedMonoidSheaf.globalEquiv_sectionOf B b

def Point.sections (p : Point B E r) (i : Fin r → E) : (Line.free (affineSheaf B)).Sections ⊤ :=
  BandSheaf.constant ⊤ (p.val i)

theorem Point.generates_iff (p : Point B E r) :
    (Line.free (affineSheaf B)).Generates p.sections ↔ p.Primitive := by
  cases subsingleton_or_nontrivial B with
  | inl h =>
    exact iff_of_true (fun x => False.elim ((inferInstance : IsEmpty (PointedMonoidSpectrum.Prime B)).false x))
      (Or.inl h)
  | inr h =>
    rw [Line.affine_generates_iff B,Point.primitive_iff]
    apply exists_congr
    intro i
    rw [Line.isFrameSection_iff_unit _ (regularFrame _ ⊤)]
    change IsUnit (BandSheaf.constant ⊤ (p.val i)) ↔ _
    constructor
    · intro hu
      have he := hu.map (BandScheme.globalIso B).hom.toMonoidWithZeroHom
      change IsUnit ((BandScheme.globalIso B).hom (BandSheaf.constant ⊤ (p.val i))) at he
      rwa [read_constant] at he
    exact fun hu => hu.map (BandSheaf.constant (B := B) ⊤).toMonoidWithZeroHom

def Primitive.family (p : Primitive B E r) : Family E r (affineSheaf B) where
  line := Line.free (affineSheaf B)
  sections := p.val.sections
  generates := p.val.generates_iff.mpr p.property
  laws := by
    apply (frame_laws_iff (fun _ : PUnit.{u+1} => ⊤) (fun _ => ⟨⟨⟩,trivial⟩)
      (fun _ => regularFrame _ ⊤) _).mpr
    intro _
    refine ⟨p.val.map (BandSheaf.constant ⊤),?_⟩
    funext i
    unfold coefficients
    rw [Action.restrict_refl]
    rfl

/-- Transport a frame along the inverse family map. The sole ambiguity
is the transition unit between this frame and the original one. -/
theorem Primitive.commonUnit_of_iso {p q : Primitive B E r} (e : p.family ≅ q.family) :
    p.CommonUnit q := by
  let d := regularFrame (affineSheaf B) ⊤
  let g := d.mapIso (Line.actionFunctor.mapIso e.inv.lineIso)
  let f := (BandScheme.globalIso B).hom
  apply (commonUnit_iff p q).mpr
  refine ⟨Units.map f.toMonoidWithZeroHom.toMonoidHom (d.transitionUnit g ⊤ le_rfl),fun i => ?_⟩
  have he := Line.frameCoefficient_map e.inv.linear d g rfl (q.family.sections i)
  rw [e.inv.section_eq] at he
  have ht := d.coefficient_change g ⊤ le_rfl (p.family.sections i)
  have ht := ht.trans (congrArg (fun a => (d.transitionUnit g ⊤ le_rfl).val * a) he)
  change BandSheaf.constant ⊤ (p.val.val i) =
    (show PointedMonoidSheaf.Sections B ⊤ from (d.transitionUnit g ⊤ le_rfl).val) * BandSheaf.constant ⊤ (q.val.val i) at ht
  have h := congrArg (BandScheme.globalIso B).hom ht
  rw [map_mul,read_constant,read_constant] at h
  exact h

def Primitive.unitHom {p q : Primitive B E r} (a : Bˣ)
    (ha : ∀ i, p.val.val i = (a : B) * q.val.val i) : q.family ⟶ p.family where
  linear := (Line.free (affineSheaf B)).scalar (BandSheaf.constant ⊤ (a : B))
  section_eq i := by
    change ((regular (affineSheaf B)).scalar (BandSheaf.constant ⊤ (a : B))).hom.app (op ⊤)
      (BandSheaf.constant ⊤ (q.val.val i)) = BandSheaf.constant ⊤ (p.val.val i)
    rw [Action.scalar_top]
    change BandSheaf.constant ⊤ (a : B) * BandSheaf.constant ⊤ (q.val.val i) = _
    rw [← map_mul, ← ha]

theorem Primitive.iso_iff (p q : Primitive B E r) :
    Nonempty (p.family ≅ q.family) ↔ p.CommonUnit q := by
  constructor
  · exact fun ⟨e⟩ => commonUnit_of_iso e
  intro h
  obtain ⟨a,ha⟩ := (commonUnit_iff p q).mp h
  exact ⟨(asIso (unitHom a ha)).symm⟩

namespace Family
variable (B) [Nontrivial B] (A : Family E r (affineSheaf B)) (e : Frame A.line.action ⊤)

omit [Nontrivial B] in
private theorem frame_point :
    ∃ p : Point ((affineSheaf B).1.obj (op ⊤)) E r,
      ∀ i, p.val i = (e.equiv ⊤ le_rfl).symm (A.sections i) := by
  obtain ⟨p,hp⟩ := (frame_laws_iff (fun _ : PUnit.{u+1} => ⊤)
    (fun _ => ⟨⟨⟩,trivial⟩) (fun _ => e) A.sections).mp A.laws ⟨⟩
  refine ⟨p,fun i => ?_⟩
  rw [hp,coefficients,Action.restrict_refl]

/-- Reading a global frame on the affine spectrum recovers a primitive tuple. -/
def inFrame : Primitive B E r := by
  let p := A.frame_point B e
  refine ⟨p.choose.map (BandScheme.globalIso B).hom,Point.Primitive.map ?_ _⟩
  obtain ⟨j,hj⟩ := (A.line.affine_generates_iff B A.sections).mp A.generates
  exact Or.inr ⟨j,by rw [p.choose_spec]; exact (A.line.isFrameSection_iff_unit e _).mp hj⟩

theorem inFrame_apply (i : Fin r → E) :
    (A.inFrame B e).val.val i =
      (BandScheme.globalIso B).hom ((e.equiv ⊤ le_rfl).symm (A.sections i)) :=
  congrArg (BandScheme.globalIso B).hom ((A.frame_point B e).choose_spec i)

def inFrameHom : (A.inFrame B e).family ⟶ A where
  linear := A.line.globalFrameMap e
  section_eq i := by
    change e.equiv ⊤ le_rfl (BandSheaf.constant ⊤ ((A.inFrame B e).val.val i)) = _
    rw [inFrame_apply,BandScheme.globalIso_apply]
    change e.equiv ⊤ le_rfl (PointedMonoidSheaf.sectionOf B ⊤
      (PointedMonoidSheaf.globalEquiv B ((e.equiv ⊤ le_rfl).symm (A.sections i)))) = _
    rw [PointedMonoidSheaf.sectionOf_globalEquiv,Equiv.apply_symm_apply]

end Family

def affineFamilyEquiv (B E : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B] (r : ℕ) :
    PrimitiveClass B E r ≃ IsomorphismClass E r (affineSheaf B) :=
  Equiv.ofBijective (Quotient.map Primitive.family (fun p q => (p.iso_iff q).mpr)) (by
    constructor
    · intro p q
      refine Quotient.inductionOn₂ p q ?_
      intro a b h
      exact Quotient.sound ((a.iso_iff b).mp (Quotient.exact h))
    intro q
    refine Quotient.inductionOn q ?_
    intro A
    cases subsingleton_or_nontrivial B with
    | inl h =>
      let : IsEmpty (PointedMonoidSheaf.sheafedSpace B).toPresheafedSpace := inferInstanceAs (IsEmpty (PointedMonoidSpectrum.Prime B))
      exact ⟨Primitive.toClass ⟨vertex B E r,Or.inl h⟩,Quotient.sound ⟨Family.emptyIso _ _⟩⟩
    | inr h =>
      obtain ⟨e⟩ := Line.affine_frame B A.line
      exact ⟨(A.inFrame B e).toClass,Quotient.sound ⟨asIso (A.inFrameHom B e)⟩⟩)

def Primitive.familyBaseChange (p : Primitive B E r) (f : Hom B C) :
    p.family.pullback (ScalarMap.ofSpaceMap (BandScheme.specMap f)) ≅ (p.map f).family :=
  Family.Hom.toIso {
    linear := (Line.pullbackFree (ScalarMap.ofSpaceMap (BandScheme.specMap f))).hom
    section_eq i := by
      refine (Line.pullbackFree_section (ScalarMap.ofSpaceMap (BandScheme.specMap f)) ⊤
        (BandSheaf.constant ⊤ (p.val.val i))).trans ?_
      rw [ScalarMap.app_self]
      exact PointedMonoidSheaf.sectionMap_sectionOf f.toMonoidWithZeroHom ⊤ (p.val.val i) }

theorem affineFamilyEquiv_naturality (f : Hom B C) (p : PrimitiveClass B E r) :
    affineFamilyEquiv C E r (p.map f) =
      pullbackClasses (ScalarMap.ofSpaceMap (BandScheme.specMap f)) (affineFamilyEquiv B E r p) := by
  refine Quotient.inductionOn p ?_
  intro q
  exact Quotient.sound ⟨(q.familyBaseChange f).symm⟩

end Applications.Matroid.PluckerBand
