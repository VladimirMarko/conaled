import Applications.Geometry.GeneratedLine
import Applications.Geometry.OrderedLineRelations

/-! # Strong ordered Plücker families on a sheaf of bands -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open CategoryTheory TopologicalSpace Opposite BandScalarSheaf BandLine
universe u
namespace Applications.Matroid.PluckerBand
variable (E : Type u) (r : ℕ) {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X)

/-- A generated line with alternating sections satisfying all tensor-square relations. -/
structure Family where
  line : Line O
  sections : (Fin r → E) → line.Sections ⊤
  generates : line.Generates sections
  laws : SectionLaws line sections

variable {E r}
variable {O}

set_option backward.isDefEq.respectTransparency false in
/-- A single normalized chart over global sections gives a family on the free line. -/
def Chart.freeFamily {j : Fin r → E} (q : Chart j (O.1.obj (op ⊤))) : Family E r O where
  line := Line.free O
  sections := q.val.val
  generates x := by
    refine ⟨j, ⊤, le_rfl, trivial, regularFrame O ⊤, ?_⟩
    change (1 : O.1.obj (op ⊤)) = (Line.free O).action.restrict le_rfl (q.val.val j)
    rw [Action.restrict_refl, q.property]
  laws := by
    apply (frame_laws_iff (fun _ : PUnit.{u+1} => ⊤) (fun _ => ⟨⟨⟩,trivial⟩)
      (fun _ => regularFrame O ⊤) _).mpr
    intro _
    refine ⟨q.val,?_⟩
    funext i
    unfold coefficients
    rw [Action.restrict_refl]
    rfl

namespace Family

/-- All scalar-linear section-preserving maps are retained before taking
isomorphisms or a quotient. No invertibility is assumed here. -/
structure Hom (A B : Family E r O) where
  linear : A.line ⟶ B.line
  section_eq (i : Fin r → E) : linear.hom.app (op ⊤) (A.sections i) = B.sections i

namespace Hom

@[ext] theorem ext {A B : Family E r O} (f g : Hom A B) : f = g := by
  have h : f.linear = g.linear := A.line.hom_ext_of_generates A.sections A.generates
    (fun i => (f.section_eq i).trans (g.section_eq i).symm)
  cases f
  cases g
  cases h
  rfl

def id (A : Family E r O) : Hom A A where
  linear := 𝟙 A.line
  section_eq _ := rfl

def comp {A B C : Family E r O} (f : Hom A B) (g : Hom B C) : Hom A C where
  linear := f.linear ≫ g.linear
  section_eq i := by
    change g.linear.hom.app (op ⊤) (f.linear.hom.app (op ⊤) (A.sections i)) = _
    rw [f.section_eq, g.section_eq]

end Hom

instance : Category (Family E r O) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext _ _
  comp_id _ := Hom.ext _ _
  assoc _ _ _ := Hom.ext _ _

instance {A B : Family E r O} : Subsingleton (A ⟶ B) := ⟨Hom.ext⟩

variable {A B : Family E r O}

def Hom.lineIso (f : A ⟶ B) : A.line ≅ B.line :=
  Line.isoOfGeneratingImage f.linear A.sections B.sections B.generates f.section_eq

def Hom.toIso (f : A ⟶ B) : A ≅ B where
  hom := f
  inv := ⟨f.lineIso.inv, by
    intro i
    rw [← f.section_eq i]
    exact congrArg (fun g : A.line ⟶ A.line => g.hom.app (op ⊤) (A.sections i))
      f.lineIso.hom_inv_id⟩
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

instance (f : A ⟶ B) : IsIso f := by
  change IsIso f.toIso.hom
  infer_instance

theorem section_preserving_iso_unique {A B : Family E r O} (e f : A ≅ B) : e = f := by
  apply Iso.ext
  exact Subsingleton.elim _ _

instance isomorphismSetoid : Setoid (Family E r O) where
  r A B := Nonempty (A ≅ B)
  iseqv := ⟨fun A => ⟨Iso.refl A⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

end Family

def IsomorphismClass (E : Type u) (r : ℕ) (O : TopCat.Sheaf BandCat.{u} X) :=
  Quotient (Family.isomorphismSetoid (E := E) (r := r) (O := O))

section Pullback
variable {Y : TopCat.{u}} {R : TopCat.Sheaf BandCat.{u} Y}
    (A : Family E r O) (f : ScalarMap O R)

def Family.pullback : Family E r R where
  line := A.line.pullback f
  sections i := A.line.pullbackSection f ⊤ (A.sections i)
  generates := A.line.pullback_generates f A.sections A.generates
  laws := A.laws.pullback f

def Family.pullbackMap {B : Family E r O} (g : A ⟶ B) : A.pullback f ⟶ B.pullback f where
  linear := A.line.pullbackMap f g.linear
  section_eq i := (A.line.pullbackMap_section f g.linear ⊤ (A.sections i)).trans
    (congrArg (B.line.pullbackSection f ⊤) (g.section_eq i))

def pullbackFunctor : Family E r O ⥤ Family E r R where
  obj A := A.pullback f
  map g := Family.pullbackMap _ f g
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def Family.pullbackIdentity : A.pullback (ScalarMap.id O) ≅ A :=
  Family.Hom.toIso {
    linear := A.line.pullbackId.hom
    section_eq i := A.line.pullbackId_section ⊤ (A.sections i) }

def Family.pullbackComposition {Z : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z}
    (g : ScalarMap R S) : (A.pullback f).pullback g ≅ A.pullback (f.comp g) :=
  Family.Hom.toIso {
    linear := (A.line.pullbackComp f g).hom
    section_eq i := A.line.pullbackCompMap_section f g ⊤ (A.sections i) }

/-- Isomorphism classes inherit geometric pullback after the family maps
and their identity/composition comparisons have been constructed. -/
def pullbackClasses : IsomorphismClass E r O → IsomorphismClass E r R :=
  Quotient.map (fun A => A.pullback f) (fun _ _ ⟨e⟩ => ⟨(pullbackFunctor (E := E) (r := r) f).mapIso e⟩)

end Pullback

namespace Family
variable (A : Family E r O)
def chartOpen (j : Fin r → E) : Opens X := A.line.frameLocus (A.sections j)
theorem chartOpen_cover (x : X) : ∃ j, x ∈ A.chartOpen j := by
  apply Opens.mem_iSup.mp
  change x ∈ iSup (fun j => A.line.frameLocus (A.sections j))
  rw [(A.line.generates_iff_frameLocus_cover A.sections).mp A.generates]
  trivial

def chartFrame (j : Fin r → E) : Frame A.line.action (A.chartOpen j) :=
  Line.pivotFrame A.sections j
theorem chartFrame_one (j : Fin r → E) :
    (A.chartFrame j).equiv (A.chartOpen j) le_rfl 1 =
      A.line.action.restrict (show A.chartOpen j ≤ ⊤ from le_top) (A.sections j) :=
  Line.pivotFrame_one A.sections j

def chartTuple (j i : Fin r → E) : O.1.obj (op (A.chartOpen j)) :=
  Line.pivotCoefficient A.sections j i
theorem chartTuple_self (j : Fin r → E) : A.chartTuple j j = 1 :=
  Line.pivotCoefficient_self A.sections j

theorem chartFrame_one_restrict (A : Family E r O) (j : Fin r → E) {V : Opens X} (h : V ≤ A.chartOpen j) :
    (A.chartFrame j).equiv V h 1 = A.line.action.restrict (show V ≤ ⊤ from le_top) (A.sections j) :=
  Line.pivotFrame_one_restrict A.sections j h

def normalizedChart (j : Fin r → E) : Chart j (O.1.obj (op (A.chartOpen j))) := by
  refine ⟨⟨A.chartTuple j,?_,?_,?_⟩,A.chartTuple_self j⟩
  all_goals
    obtain ⟨q,h⟩ := (frame_laws_iff A.chartOpen A.chartOpen_cover A.chartFrame A.sections).mp
      A.laws j
    change q.val = A.chartTuple j at h
    rw [← h]
  · exact q.repeated
  · exact q.swap
  · exact q.strong

theorem chartTuple_restrict (j i : Fin r → E) {V : Opens X} (h : V ≤ A.chartOpen j) :
    O.1.map (homOfLE h).op (A.chartTuple j i) =
      ((A.chartFrame j).equiv V h).symm (A.line.action.restrict le_top (A.sections i)) :=
  Line.pivotCoefficient_restrict A.sections j i h

theorem chartTuple_overlap_unit (j k : Fin r → E) {V : Opens X}
    (hj : V ≤ A.chartOpen j) (hk : V ≤ A.chartOpen k) :
    IsUnit (O.1.map (homOfLE hj).op (A.chartTuple j k)) :=
  Line.pivotCoefficient_overlap_unit A.sections j k hj hk

theorem chartTuple_change (j k i : Fin r → E) {V : Opens X}
    (hj : V ≤ A.chartOpen j) (hk : V ≤ A.chartOpen k) :
    O.1.map (homOfLE hj).op (A.chartTuple j i) =
      O.1.map (homOfLE hj).op (A.chartTuple j k) *
        O.1.map (homOfLE hk).op (A.chartTuple k i) :=
  Line.pivotCoefficient_change A.sections j k i hj hk

theorem normalizedChart_rechart (j k : Fin r → E) {V : Opens X}
    (hj : V ≤ A.chartOpen j) (hk : V ≤ A.chartOpen k) :
    ((A.normalizedChart j).map (O.1.map (homOfLE hj).op)).val.normalize k
      (A.chartTuple_overlap_unit j k hj hk) =
        (A.normalizedChart k).map (O.1.map (homOfLE hk).op) := by
  apply Subtype.ext
  apply Point.ext
  intro i
  change (↑(A.chartTuple_overlap_unit j k hj hk).unit⁻¹ : O.1.obj (op V)) *
    O.1.map (homOfLE hj).op (A.chartTuple j i) = O.1.map (homOfLE hk).op (A.chartTuple k i)
  rw [A.chartTuple_change j k i hj hk, ← mul_assoc,
    (A.chartTuple_overlap_unit j k hj hk).val_inv_mul, one_mul]

variable {A} {B : Family E r O}
theorem Hom.chartOpen_eq (f : A ⟶ B) (j : Fin r → E) : A.chartOpen j = B.chartOpen j := by
  have h := Line.frameLocus_iso f.lineIso (A.sections j)
  change B.line.frameLocus (f.linear.hom.app (op ⊤) (A.sections j)) = A.chartOpen j at h
  rw [f.section_eq] at h
  exact h.symm

theorem Hom.chartTuple_eq (f : A ⟶ B) (j i : Fin r → E) {V : Opens X}
    (hA : V ≤ A.chartOpen j) (hB : V ≤ B.chartOpen j) :
    O.1.map (homOfLE hA).op (A.chartTuple j i) = O.1.map (homOfLE hB).op (B.chartTuple j i) :=
  Line.pivotCoefficient_map f.linear A.sections B.sections f.section_eq j i hA hB

end Family
end Applications.Matroid.PluckerBand
