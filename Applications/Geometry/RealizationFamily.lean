import Applications.Geometry.OrderedFamilyClassification
import Applications.Matroid.RealizationBand

/-! # Frames on bases and actual zero sections off the bases -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TopologicalSpace Opposite BandScalarSheaf BandLine
universe u
namespace Applications.Matroid.PluckerBand.Realization
variable {E : Type u} {r : ℕ} {j : Fin r → E} {U : Set (Fin r → E)}
  {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {R : TopCat.Sheaf BandCat.{u} Y}
  {A B : Family E r O}

/-- No residue fields are involved in the zero condition. -/
structure Fixed (U : Set (Fin r → E)) (A : Family E r O) : Prop where
  frame : ∀ i ∈ U, A.line.IsFrameSection (A.sections i)
  zero : ∀ i ∉ U, A.sections i = A.line.action.zero ⊤

theorem Fixed.transport (h : Fixed U A) (f : A ⟶ B) : Fixed U B where
  frame i hi := by
    apply (B.line.frameLocus_eq_top_iff _).mp
    exact (f.chartOpen_eq i).symm.trans ((A.line.frameLocus_eq_top_iff _).mpr (h.frame i hi))
  zero i hi := by
    rw [← f.section_eq i,h.zero i hi]
    exact f.linear.map_zero _

theorem Fixed.pullback (h : Fixed U A) (f : ScalarMap O R) : Fixed U (A.pullback f) where
  frame i hi := A.line.pullbackSection_frame f (h.frame i hi)
  zero i hi := by
    change A.line.pullbackSection f ⊤ (A.sections i) = _
    rw [h.zero i hi]
    exact (A.line.pullUnit f).map_zero _

def OnClass (U : Set (Fin r → E)) : IsomorphismClass E r O → Prop :=
  Quotient.lift (Fixed U) (by
    rintro A B ⟨e⟩
    exact propext ⟨fun h => h.transport e.hom,fun h => h.transport e.inv⟩)

abbrev Classes (U : Set (Fin r → E)) (O : TopCat.Sheaf BandCat.{u} X) :=
  {p : IsomorphismClass E r O // OnClass U p}

def pullback (f : ScalarMap O R) (p : Classes U O) : Classes U R :=
  ⟨pullbackClasses f p.val,by
    obtain ⟨q,h⟩ := p
    refine Quotient.inductionOn q (motive := fun q => OnClass U q →
      OnClass U (pullbackClasses f q)) (fun A h => Fixed.pullback h f) h⟩


theorem Fixed.top (h : Fixed U A) (hj : j ∈ U) : ⊤ ≤ A.chartOpen j :=
  le_of_eq ((A.line.frameLocus_eq_top_iff _).mpr (h.frame j hj)).symm

def Fixed.normalized (h : Fixed U A) (hj : j ∈ U) : Data j U (O.1.obj (op ⊤)) :=
  ⟨⟨(A.normalizedChart j).map (O.1.map (homOfLE (h.top hj)).op),
    fun i hi => A.chartTuple_overlap_unit j i (h.top hj) (h.top hi)⟩,by
    intro i hi
    change O.1.map (homOfLE (h.top hj)).op (A.chartTuple j i) = 0
    rw [A.chartTuple_restrict,Action.restrict_refl,h.zero i hi]
    exact Frame.symm_zero _ _ _⟩

theorem Fixed.normalized_apply (h : Fixed U A) (hj : j ∈ U) (i : Fin r → E) :
    (h.normalized hj).chart.val.val i =
      ((A.chartFrame j).equiv ⊤ (h.top hj)).symm (A.sections i) := by
  change O.1.map (homOfLE (h.top hj)).op (A.chartTuple j i) = _
  rw [A.chartTuple_restrict,Action.restrict_refl]

def Fixed.recoveryHom (h : Fixed U A) (hj : j ∈ U) :
    (h.normalized hj).chart.freeFamily (O := O) ⟶ A where
  linear := A.line.globalFrameMap ((A.chartFrame j).restrict (h.top hj))
  section_eq i := by
    change (A.chartFrame j).equiv ⊤ (h.top hj) ((h.normalized hj).chart.val.val i) = _
    rw [h.normalized_apply,Equiv.apply_symm_apply]

variable (p : Data j U (O.1.obj (op ⊤)))

theorem Data.fixed : Fixed U (p.chart.freeFamily (O := O)) where
  frame i hi := ((Line.free O).isFrameSection_iff_unit (regularFrame O ⊤) _).mpr
    (p.val.property i hi)
  zero i hi := p.property i hi

theorem Data.normalized (hj : j ∈ U) : p.fixed.normalized hj = p := by
  apply Data.ext
  intro i
  let A := p.chart.freeFamily (O := O)
  have he : (regularFrame O ⊤).equiv ⊤ le_rfl 1 =
      A.line.action.restrict (show ⊤ ≤ ⊤ from le_rfl) (A.sections j) := by
    rw [Action.restrict_refl]
    exact p.chart.property.symm
  change O.1.map (homOfLE (p.fixed.top hj)).op (A.chartTuple j i) = _
  rw [A.chartTuple_in_frame j i _ (regularFrame O ⊤) he,Action.restrict_refl]
  rfl

def Data.toClass : Classes U O := ⟨Quotient.mk _ (p.chart.freeFamily (O := O)),p.fixed⟩

def familyEquiv (hj : j ∈ U) (O : TopCat.Sheaf BandCat.{u} X) :
    Data j U (O.1.obj (op ⊤)) ≃ Classes U O :=
  Equiv.ofBijective (Data.toClass (O := O)) (by
    constructor
    · intro p q h
      obtain ⟨e⟩ : Nonempty (p.chart.freeFamily (O := O) ≅ q.chart.freeFamily (O := O)) :=
        Quotient.exact (congrArg Subtype.val h)
      exact (p.normalized hj).symm.trans ((Data.ext (p := p.fixed.normalized hj) (q := q.fixed.normalized hj) fun i =>
        e.hom.chartTuple_eq j i (p.fixed.top hj) (q.fixed.top hj)).trans (q.normalized hj))
    rintro ⟨q,h⟩
    obtain ⟨A,rfl⟩ := Quotient.exists_rep q
    change Fixed U A at h
    exact ⟨h.normalized hj,Subtype.ext (Quotient.sound ⟨asIso (h.recoveryHom hj)⟩)⟩)

theorem familyEquiv_naturality (hj : j ∈ U) (f : ScalarMap O R) :
    familyEquiv hj R (p.map (f.app (le_refl (f.pre ⊤)))) =
      pullback f (familyEquiv hj O p) := by
  apply Subtype.ext
  symm
  apply Quotient.sound
  let e : (p.chart.freeFamily (O := O)).pullback f ⟶
      (p.map (f.app (le_refl (f.pre ⊤)))).chart.freeFamily (O := R) :=
    { linear := (Line.pullbackFree f).hom
      section_eq i := Line.pullbackFree_section f ⊤ (p.chart.val.val i) }
  exact ⟨asIso e⟩

end Applications.Matroid.PluckerBand.Realization
