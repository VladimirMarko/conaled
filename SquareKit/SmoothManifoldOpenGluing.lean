import SquareKit.SmoothManifoldDisjointOpen

/-! Arbitrary open-cover gluing into sheaves, with overlap equations at all stages. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open scoped Manifold ContDiff
namespace SquareKit.ManifoldRealization.OpenGluing
open EuclideanOpen SmoothManifoldAction DisjointOpen
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (modelWithCorners n) ∞ M]
  {J : Type} (U : J → TopologicalSpace.Opens M)
  (cover : ∀ x : M, ∃ i, x ∈ U i)
  {F : Sheaf SmoothOpenSite.topology Type} (k : ∀ i, object n (U i) ⟶ F)

abbrev overlap (i j : J) : TopologicalSpace.Opens M := U i ⊓ U j

def left (i j : J) : overlap U i j → U i := fun x => ⟨x.val,x.property.1⟩
def right (i j : J) : overlap U i j → U j := fun x => ⟨x.val,x.property.2⟩

omit [IsManifold (modelWithCorners n) ∞ M] in
theorem left_smooth (i j : J) :
    ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (left U i j) :=
  (ContMDiff.subtypeVal_comp_iff (U i) _).mp contMDiff_subtype_val

omit [IsManifold (modelWithCorners n) ∞ M] in
theorem right_smooth (i j : J) :
    ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (right U i j) :=
  (ContMDiff.subtypeVal_comp_iff (U j) _).mp contMDiff_subtype_val

/-- Equality on the actual open intersections, as arrows of sheaves. -/
def Matching : Prop := ∀ i j,
  map (left U i j) (left_smooth U i j) ≫ k i =
    map (right U i j) (right_smooth U i j) ≫ k j

variable (matching : Matching U k)

include matching
theorem test {W : Domain} (i j : J) (f : ordinaryOpen W → U i) (g : ordinaryOpen W → U j)
    (hf : ContMDiff (modelWithCorners W.dimension) (modelWithCorners n) ∞ f)
    (hg : ContMDiff (modelWithCorners W.dimension) (modelWithCorners n) ∞ g)
    (h : ∀ x, (f x).val = (g x).val) : hat f hf ≫ k i = hat g hg ≫ k j := by
  let t : ordinaryOpen W → overlap U i j :=
    fun x => ⟨(f x).val, (f x).property, (h x).symm ▸ (g x).property⟩
  have ht : ContMDiff (modelWithCorners W.dimension) (modelWithCorners n) ∞ t := by
    apply (ContMDiff.subtypeVal_comp_iff (overlap U i j) _).mp
    change ContMDiff (modelWithCorners W.dimension) (modelWithCorners n) ∞
      (Subtype.val ∘ f)
    exact contMDiff_subtype_val.comp hf
  have hl : left U i j ∘ t = f := rfl
  have hr : right U i j ∘ t = g := funext fun x => Subtype.ext (h x)
  have he := congrArg (fun a => hat t ht ≫ a) (matching i j)
  simpa only [← Category.assoc, hat_postcomp, hl, hr] using he

theorem lifted_test {W : Domain} (p q : (subordinate (n := n) U cover).Index)
    (a : W ⟶ (subordinate (n := n) U cover).charts.domain p)
    (b : W ⟶ (subordinate (n := n) U cover).charts.domain q)
    (h : ∀ x, (subordinate (n := n) U cover).charts.coordinate p (a.toFun x) =
      (subordinate (n := n) U cover).charts.coordinate q (b.toFun x)) :
    embedding.map a ≫ hat (chartLift U cover p) (chartLift_smooth U cover p) ≫ k p.1 =
      embedding.map b ≫ hat (chartLift U cover q) (chartLift_smooth U cover q) ≫ k q.1 := by
  rw [← Category.assoc, ← Category.assoc, hat_precomp, hat_precomp]
  exact test U k matching p.1 q.1 _ _ _ _ h

/-- Arbitrary sheaf-valued maps glue using a subordinate manifold chart family. -/
def descend : object n M ⟶ F :=
  (atlasIso (DisjointOpen.subordinate (n := n) U cover)).hom ≫
    (DisjointOpen.subordinate (n := n) U cover).charts.descend
      (fun p => hat (DisjointOpen.chartLift U cover p) (DisjointOpen.chartLift_smooth U cover p) ≫ k p.1)
      (fun r => lifted_test U cover k matching r.first r.second r.left r.right r.agreement)

theorem chart_descend (p : (subordinate (n := n) U cover).Index) :
    (subordinate (n := n) U cover).charts.chart p ≫ (atlasIso (subordinate (n := n) U cover)).inv ≫
      descend U cover k matching =
      hat (chartLift U cover p) (chartLift_smooth U cover p) ≫ k p.1 := by
  simp only [descend, Iso.inv_hom_id_assoc]
  exact Charts.chart_descend (subordinate (n := n) U cover).charts
    (fun p => hat (chartLift U cover p) (chartLift_smooth U cover p) ≫ k p.1)
    (fun r => lifted_test U cover k matching r.first r.second r.left r.right r.agreement) p

theorem component_test {W : Domain} (i : J) (f : ordinaryOpen W → U i)
    (hf : ContMDiff (modelWithCorners W.dimension) (modelWithCorners n) ∞ f)
    (q : (subordinate (n := n) U cover).Index) (b : W ⟶ (subordinate (n := n) U cover).charts.domain q)
    (h : ∀ x, (f x).val = (subordinate (n := n) U cover).charts.coordinate q (b.toFun x)) :
    hat f hf ≫ k i =
      embedding.map b ≫ hat (chartLift U cover q) (chartLift_smooth U cover q) ≫ k q.1 := by
  rw [← Category.assoc, hat_precomp]
  exact test U k matching i q.1 _ _ _ _ h

/-- The descended map recovers each supplied map on the whole open piece. -/
@[reassoc] theorem inclusion_descend (i : J) :
    DisjointOpen.inclusion U i ≫ descend U cover k matching = k i := by
  let A := subordinate (n := n) U cover
  let B := ChartFamily.preferred (n := n) (M := U i)
  let l := B.localMap A (Subtype.val : U i → M) contMDiff_subtype_val
  have hl : DisjointOpen.inclusion U i ≫ (atlasIso A).hom = l.realize := by
    change B.interpret .preferred Subtype.val contMDiff_subtype_val ≫
      (ChartFamily.preferred (n := n) (M := M)).interpret A id contMDiff_id = _
    rw [← ChartFamily.interpret_comp]
    rfl
  apply B.charts.hom_ext
  intro p
  apply cover_jointly_epic (B.charts.domain p) (l.defining p) (l.covers p) F
  intro q
  change embedding.map (subInclusion _ _) ≫ B.charts.chart p ≫
    (DisjointOpen.inclusion U i ≫ ((atlasIso A).hom ≫ _)) = _
  rw [← Category.assoc (DisjointOpen.inclusion U i), hl]
  rw [← Category.assoc (B.charts.chart p),
    ← Category.assoc (embedding.map (subInclusion _ _))]
  rw [l.test p (l.index p q) _ (subInclusion _ _) (l.coordinate p q) (l.agreement p q)]
  rw [Category.assoc]
  rw [Charts.chart_descend (subordinate (n := n) U cover).charts
    (fun p => hat (chartLift U cover p) (chartLift_smooth U cover p) ≫ k p.1)
    (fun r => lifted_test U cover k matching r.first r.second r.left r.right r.agreement)
    (l.index p q)]
  have hb : B.charts.chart p = hat (chartPoint (B.chart p)) (chartPoint_smooth _ (B.smooth p)) := by
    have h := chart_eq_hat B p
    simpa only [B, atlasIso, ChartFamily.comparison_refl, Iso.refl_inv, Category.comp_id] using h
  rw [hb]
  simpa only [← Category.assoc, hat_precomp] using
    (component_test U cover k matching i _
      ((chartPoint_smooth _ (B.smooth p)).comp (euclideanOpenMap_contMDiff (subInclusion _ _)))
      (l.index p q) (l.coordinate p q) (l.agreement p q)).symm

end SquareKit.ManifoldRealization.OpenGluing
