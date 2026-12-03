import Applications.Geometry.Nisnevich.SmoothSite
/-! Arbitrary geometric base change preserves Nisnevich families. Comparisons use
the existing chosen pullbacks and their native natural isomorphisms. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Motivic
namespace AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
universe u w
variable {S T : Scheme.{u}}
/-- The chosen smooth-site base change is a pullback on underlying arrows. -/
lemma baseChange_square (b : T ⟶ S) {X Y : SmoothSite S} (a : Y ⟶ X) :
    IsPullback ((SmoothSite.baseChange b).map a).left (pullback.fst Y.hom b)
      (pullback.fst X.hom b) a.left := by
  have h : IsPullback (((SmoothSite.baseChange b).map a).left ≫ pullback.snd X.hom b)
      (pullback.fst Y.hom b) b (a.left ≫ X.hom) := by
    simpa [SmoothSite.baseChange] using (IsPullback.of_hasPullback Y.hom b).flip
  exact h.of_right (by simp [SmoothSite.baseChange]) (IsPullback.of_hasPullback X.hom b).flip
/-- Arbitrary geometric base change preserves Nisnevich covering families. -/
lemma baseChange_cover (b : T ⟶ S) {X : SmoothSite S} {ι : Type w}
    (U : ι → SmoothSite S) (f : ∀ i, U i ⟶ X)
    (h : Presieve.ofArrows U f ∈ SmoothSite.Nisnevich.precoverage S X) :
    Presieve.ofArrows (fun i ↦ (SmoothSite.baseChange b).obj (U i))
      (fun i ↦ (SmoothSite.baseChange b).map (f i)) ∈
        SmoothSite.Nisnevich.precoverage T ((SmoothSite.baseChange b).obj X) := by
  change (Presieve.ofArrows _ _).map (SmoothSite.Nisnevich.forget T) ∈
    AlgebraicGeometry.Nisnevich.precoverage _
  rw [Presieve.map_ofArrows]
  have hc := (SmoothSite.Nisnevich.family_iff U f).mp h
  exact Precoverage.mem_coverings_of_isPullback (fun i ↦ (f i).left)
    ((AlgebraicGeometry.Nisnevich.family_iff _ _).mpr hc) (pullback.fst X.hom b)
    (fun i ↦ ((SmoothSite.baseChange b).map (f i)).left)
    (fun i ↦ pullback.fst (U i).hom b) (fun i ↦ baseChange_square b (f i))
/-- Transport a covering family along actual isomorphisms of its target and members. -/
lemma cover_iso {X X' : SmoothSite S} {ι : Type w} {U U' : ι → SmoothSite S}
    (f : ∀ i, U i ⟶ X) (f' : ∀ i, U' i ⟶ X')
    (e : X' ≅ X) (es : ∀ i, U' i ≅ U i)
    (comm : ∀ i, f' i ≫ e.hom = (es i).hom ≫ f i)
    (h : Presieve.ofArrows U f ∈ SmoothSite.Nisnevich.precoverage S X) :
    Presieve.ofArrows U' f' ∈ SmoothSite.Nisnevich.precoverage S X' :=
  Precoverage.mem_coverings_of_isPullback f h e.hom f' (fun i ↦ (es i).hom)
    (fun i ↦ IsPullback.of_vert_isIso ⟨comm i⟩)

/-- Naturally isomorphic geometric functors give equivalent covering families. -/
lemma cover_natIso {F G : SmoothSite S ⥤ SmoothSite T} (e : F ≅ G)
    {X : SmoothSite S} {ι : Type w} (U : ι → SmoothSite S) (f : ∀ i, U i ⟶ X) :
    Presieve.ofArrows (fun i ↦ F.obj (U i)) (fun i ↦ F.map (f i)) ∈
        precoverage T (F.obj X) ↔
      Presieve.ofArrows (fun i ↦ G.obj (U i)) (fun i ↦ G.map (f i)) ∈
        precoverage T (G.obj X) := by
  constructor
  · exact cover_iso _ _ (e.symm.app X) (fun i ↦ e.symm.app (U i))
      (fun i ↦ (e.inv.naturality (f i)))
  · exact cover_iso _ _ (e.app X) (fun i ↦ e.app (U i))
      (fun i ↦ (e.hom.naturality (f i)))

/-- The native identity comparison transports covers back to the original family. -/
lemma baseChangeId_cover {X : SmoothSite S} {ι : Type w}
    (U : ι → SmoothSite S) (f : ∀ i, U i ⟶ X) :
    Presieve.ofArrows (fun i ↦ (SmoothSite.baseChange (𝟙 S)).obj (U i))
      (fun i ↦ (SmoothSite.baseChange (𝟙 S)).map (f i)) ∈
        precoverage S ((SmoothSite.baseChange (𝟙 S)).obj X) ↔
      Presieve.ofArrows U f ∈ precoverage S X :=
  cover_natIso (SmoothSite.baseChangeId S) U f

/-- One base change and two successive base changes have the same covering condition,
through the actual pullback comparison. -/
lemma baseChangeComp_cover {R : Scheme.{u}} (b : T ⟶ S) (c : R ⟶ T)
    {X : SmoothSite S} {ι : Type w} (U : ι → SmoothSite S) (f : ∀ i, U i ⟶ X) :
    Presieve.ofArrows (fun i ↦ (SmoothSite.baseChange (c ≫ b)).obj (U i))
      (fun i ↦ (SmoothSite.baseChange (c ≫ b)).map (f i)) ∈
        precoverage R ((SmoothSite.baseChange (c ≫ b)).obj X) ↔
      Presieve.ofArrows
        (fun i ↦ (SmoothSite.baseChange c).obj ((SmoothSite.baseChange b).obj (U i)))
        (fun i ↦ (SmoothSite.baseChange c).map ((SmoothSite.baseChange b).map (f i))) ∈
      precoverage R ((SmoothSite.baseChange c).obj ((SmoothSite.baseChange b).obj X)) :=
  cover_natIso (SmoothSite.baseChangeComp b c) U f

end AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
