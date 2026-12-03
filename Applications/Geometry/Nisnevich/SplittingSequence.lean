import Applications.Geometry.Nisnevich.ClosedApproximation
/-! Finite splitting sequences of actual finitely presented closed immersions.
The descent theorem constructs a stage sequence of equal finite length over qcqs bases. -/
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace AlgebraicGeometry.Nisnevich

/-- A finite closed filtration with a section on each open stratum and empty end.
Each next closed scheme is retained with its ideal, not merely its support. -/
inductive SplittingSequence : {X Y : Scheme.{u}} → (Y ⟶ X) → Type (u + 1)
  | empty {X Y : Scheme.{u}} (f : Y ⟶ X) (hX : IsEmpty X) : SplittingSequence f
  | step {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
      (hI : LocallyOfFinitePresentation I.subschemeι)
      (s : Scheme.Opens.toScheme I.support.compl ⟶ Y) (hs : s ≫ f = Scheme.Opens.ι I.support.compl)
      (tail : SplittingSequence (pullback.fst I.subschemeι f)) : SplittingSequence f

/-- The number of closed steps, ending in the explicit empty scheme. -/
noncomputable def SplittingSequence.length {X Y : Scheme.{u}} {f : Y ⟶ X} : SplittingSequence f → ℕ
  | .empty _ _ => 0
  | .step _ _ _ _ _ t => t.length + 1
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
/-- A global section gives a one-step sequence ending in the empty closed subscheme. -/
noncomputable def SplittingSequence.ofSection {X Y : Scheme.{u}} (f : Y ⟶ X)
    (s : X ⟶ Y) (hs : s ≫ f = 𝟙 X) : SplittingSequence f :=
  .step f ⊤ inferInstance (Scheme.Opens.ι _ ≫ s)
    (by simp [Category.assoc, hs]) (.empty _ inferInstance)

/-- Sections on a closed subscheme and its complement give a two-step sequence. -/
noncomputable def SplittingSequence.twoStep {X Y : Scheme.{u}} (f : Y ⟶ X)
    (I : X.IdealSheafData) (hI : LocallyOfFinitePresentation I.subschemeι)
    (s : Scheme.Opens.toScheme I.support.compl ⟶ Y)
    (hs : s ≫ f = Scheme.Opens.ι I.support.compl)
    (a : I.subscheme ⟶ Y) (ha : a ≫ f = I.subschemeι) : SplittingSequence f :=
  .step f I hI s hs (.ofSection _ (pullback.lift (𝟙 _) a (by simpa using ha.symm)) (by simp))

@[simp] lemma SplittingSequence.length_twoStep {X Y : Scheme.{u}} (f : Y ⟶ X)
    (I : X.IdealSheafData) (hI : LocallyOfFinitePresentation I.subschemeι)
    (s : Scheme.Opens.toScheme I.support.compl ⟶ Y)
    (hs : s ≫ f = Scheme.Opens.ι I.support.compl)
    (a : I.subscheme ⟶ Y) (ha : a ≫ f = I.subschemeι) :
    (SplittingSequence.twoStep f I hI s hs a ha).length = 2 := rfl
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Scheme.IdealSheafData
/-- The pullback ideal scheme agrees with the actual closed intersection. -/
noncomputable def comapSupIso {X : Scheme.{u}} (I K : X.IdealSheafData) :
    (K.comap I.subschemeι).subscheme ≅ (I ⊔ K).subscheme :=
  K.comapIso I.subschemeι ≪≫ (sup_isPullback I K).isoPullback.symm

@[reassoc (attr := simp)]
lemma comapSupIso_hom_inclusion {X : Scheme.{u}} (I K : X.IdealSheafData) :
    (comapSupIso I K).hom ≫ inclusion (show I ≤ I ⊔ K from le_sup_left) =
      (K.comap I.subschemeι).subschemeι := by
  simp [comapSupIso]
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Nisnevich
open AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- Construct the two-step sequence over a closed base from ambient-valued sections. -/
noncomputable def SplittingSequence.twoStepOver {X Y : Scheme.{u}} (f : Y ⟶ X)
    (I K : X.IdealSheafData) [LocallyOfFinitePresentation K.subschemeι]
    (s : Scheme.Opens.toScheme (K.comap I.subschemeι).support.compl ⟶ Y)
    (hs : s ≫ f = Scheme.Opens.ι (K.comap I.subschemeι).support.compl ≫ I.subschemeι)
    (a : (I ⊔ K).subscheme ⟶ Y) (ha : a ≫ f = (I ⊔ K).subschemeι) :
    SplittingSequence (pullback.fst I.subschemeι f) := by
  let L := K.comap I.subschemeι
  have : LocallyOfFinitePresentation L.subschemeι := by
    rw [← K.comapIso_hom_fst I.subschemeι]
    infer_instance
  have he : L.subschemeι ≫ I.subschemeι = ((comapSupIso I K).hom ≫ a) ≫ f := by
    rw [Category.assoc, ha]
    rw [← inclusion_subschemeι (show I ≤ I ⊔ K from le_sup_left),
      ← Category.assoc, comapSupIso_hom_inclusion]
  exact SplittingSequence.twoStep _ L inferInstance
    (pullback.lift (Scheme.Opens.ι L.support.compl) s hs.symm) (by simp)
    (pullback.lift L.subschemeι ((comapSupIso I K).hom ≫ a) he) (by simp)

end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation
variable {X Y : Scheme.{u}} {J : Type u} [Category.{u} J] [IsFiltered J]
  (F : J ⥤ X.IdealSheafData)
set_option backward.isDefEq.respectTransparency false in
omit [IsFiltered J] in
lemma open_complement_eq (K : X.IdealSheafData) (j₀ : Jᵒᵖ) (k : Over j₀) :
    (diagram F).map k.hom ⁻¹ᵁ ((F.obj j₀.unop).subschemeι ⁻¹ᵁ K.support.compl) =
      (K.comap (F.obj k.left.unop).subschemeι).support.compl := by
  rw [← Scheme.Hom.comp_preimage]
  change (inclusion _ ≫ (F.obj j₀.unop).subschemeι) ⁻¹ᵁ _ = _
  rw [inclusion_subschemeι, support_comap]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Descend two strata when their defining ideal already extends to the ambient scheme. -/
lemma twoStep_descends_of_extended_ideal [CompactSpace X] [QuasiSeparatedSpace X]
    (K : X.IdealSheafData) [LocallyOfFinitePresentation K.subschemeι] (j₀ : Jᵒᵖ)
    (hU : IsCompact (((F.obj j₀.unop).subschemeι ⁻¹ᵁ K.support.compl) :
      Set (F.obj j₀.unop).subscheme))
    (f : Y ⟶ X) [LocallyOfFinitePresentation f]
    (a : (opensCone (diagram F) (closedCone F) j₀
      ((F.obj j₀.unop).subschemeι ⁻¹ᵁ K.support.compl)).pt ⟶ Y)
    (ha : a ≫ f = ((closedCone F).π.app j₀ ⁻¹ᵁ
      ((F.obj j₀.unop).subschemeι ⁻¹ᵁ K.support.compl)).ι ≫ (⨆ j, F.obj j).subschemeι)
    (b : (⨆ j, (intersect F K).obj j).subscheme ⟶ Y)
    (hb : b ≫ f = (⨆ j, (intersect F K).obj j).subschemeι) :
    ∃ j : J, Nonempty (AlgebraicGeometry.Nisnevich.SplittingSequence
      (pullback.fst (F.obj j).subschemeι f)) := by
  obtain ⟨k, a', b', ha', haf, hb', hbf⟩ :=
    simultaneous_sections_descend F K j₀ _ hU f a ha b hb
  let I := F.obj k.left.unop
  let s := I.subscheme.homOfLE (le_of_eq (open_complement_eq F K j₀ k).symm) ≫ a'
  have hs : s ≫ f = Scheme.Opens.ι (K.comap I.subschemeι).support.compl ≫ I.subschemeι := by
    dsimp [s]
    rw [Category.assoc, haf, ← Category.assoc]
    change (_ ≫ Scheme.Opens.ι _) ≫ I.subschemeι = _
    rw [Scheme.homOfLE_ι]
  exact ⟨k.left.unop, ⟨AlgebraicGeometry.Nisnevich.SplittingSequence.twoStepOver f I K s hs b' hbf⟩⟩
end AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- A finitely presented closed immersion in an affine scheme has compact open complement. -/
lemma isCompact_complement_of_locallyOfFinitePresentation {X : Scheme.{u}} [IsAffine X]
    (I : X.IdealSheafData) [LocallyOfFinitePresentation I.subschemeι] :
    IsCompact ((I.support : Set X)ᶜ) := by
  let J := I.ideal ⟨⊤, isAffineOpen_top X⟩
  have hJ : J.FG := fg_of_locallyOfFinitePresentation I
  have hc := (PrimeSpectrum.isCompact_isOpen_iff_ideal.mpr ⟨J, hJ, rfl⟩).1
  have he : I = ofIdealTop J := (equivOfIsAffine.symm_apply_apply I).symm
  rw [he, coe_support_ofIdealTop, ← X.toSpecΓ_preimage_zeroLocus, ← Set.preimage_compl]
  exact X.isoSpec.hom.isClosedEmbedding.isCompact_preimage hc
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- A finitely presented closed immersion in a quasi-compact scheme has compact open complement. -/
lemma isCompact_complement_of_locallyOfFinitePresentation_qc {X : Scheme.{u}}
    [CompactSpace X] (I : X.IdealSheafData) [LocallyOfFinitePresentation I.subschemeι] :
    IsCompact ((I.support : Set X)ᶜ) := by
  let C := X.affineCover.finiteSubcover
  have (i : C.I₀) : IsAffine (C.X i) := by
    dsimp [C, Scheme.OpenCover.finiteSubcover]
    infer_instance
  have hfp (i : C.I₀) : LocallyOfFinitePresentation (I.comap (C.f i)).subschemeι := by
    rw [← I.comapIso_hom_fst (C.f i)]
    infer_instance
  have hc (i : C.I₀) : IsCompact ((C.f i) '' ((I.comap (C.f i)).support : Set (C.X i))ᶜ) :=
    (isCompact_complement_of_locallyOfFinitePresentation (I.comap (C.f i))).image (C.f i).continuous
  have he : (I.support : Set X)ᶜ =
      ⋃ i, (C.f i) '' ((I.comap (C.f i)).support : Set (C.X i))ᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, y, rfl⟩ := C.exists_eq x
      exact Set.mem_iUnion.mpr ⟨i, y, by simpa [support_comap] using hx, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, y, hy, rfl⟩
      simpa [support_comap] using hy
  rw [he]
  exact isCompact_iUnion hc
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
@[reassoc (attr := simp)]
lemma comapSupIso_inv_subschemeι {X : Scheme.{u}} (I K : X.IdealSheafData) :
    (comapSupIso I K).inv ≫ (K.comap I.subschemeι).subschemeι =
      inclusion (show I ≤ I ⊔ K from le_sup_left) := by
  rw [← comapSupIso_hom_inclusion I K, Iso.inv_hom_id_assoc]
end AlgebraicGeometry.Scheme.IdealSheafData
namespace AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation
variable {X Y : Scheme.{u}} {J : Type u} [Category.{u} J] [IsFiltered J]
  (F : J ⥤ X.IdealSheafData)
set_option backward.isDefEq.respectTransparency false in
omit [IsFiltered J] in
lemma limit_open_complement_eq (L : X.IdealSheafData) (j₀ : Jᵒᵖ) :
    (closedCone F).π.app j₀ ⁻¹ᵁ ((F.obj j₀.unop).subschemeι ⁻¹ᵁ L.support.compl) =
      (L.comap (⨆ j, F.obj j).subschemeι).support.compl := by
  rw [← Scheme.Hom.comp_preimage]
  change (inclusion _ ≫ (F.obj j₀.unop).subschemeι) ⁻¹ᵁ _ = _
  rw [inclusion_subschemeι, support_comap]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A two-step splitting over a closed intersection in an affine base descends
to an actual stage. The input ideal may have arbitrary nonreduced scheme structure. -/
lemma twoStep_descends_of_affine [IsAffine X]
    (K : (⨆ j, F.obj j).subscheme.IdealSheafData)
    [LocallyOfFinitePresentation K.subschemeι]
    (f : Y ⟶ X) [LocallyOfFinitePresentation f]
    (a : Scheme.Opens.toScheme K.support.compl ⟶ Y)
    (ha : a ≫ f = Scheme.Opens.ι K.support.compl ≫ (⨆ j, F.obj j).subschemeι)
    (b : K.subscheme ⟶ Y)
    (hb : b ≫ f = K.subschemeι ≫ (⨆ j, F.obj j).subschemeι) :
    ∃ j : J, Nonempty (AlgebraicGeometry.Nisnevich.SplittingSequence
      (pullback.fst (F.obj j).subschemeι f)) := by
  obtain ⟨L, hL, hLK⟩ := exists_finitelyPresented_comap_eq_of_affine (⨆ j, F.obj j) K
  subst K
  let := hL
  have : Nonempty J := IsFiltered.nonempty
  let j₀ : Jᵒᵖ := Opposite.op (Classical.choice (inferInstance : Nonempty J))
  have hU : IsCompact (((F.obj j₀.unop).subschemeι ⁻¹ᵁ L.support.compl) : Set (F.obj j₀.unop).subscheme) :=
    QuasiCompact.isCompact_preimage (f := (F.obj j₀.unop).subschemeι)
      L.support.compl L.support.compl.isOpen (isCompact_complement_of_locallyOfFinitePresentation L)
  let a₀ := (⨆ j, F.obj j).subscheme.homOfLE
    (le_of_eq (limit_open_complement_eq F L j₀)) ≫ a
  have ha₀ : a₀ ≫ f = ((closedCone F).π.app j₀ ⁻¹ᵁ
      ((F.obj j₀.unop).subschemeι ⁻¹ᵁ L.support.compl)).ι ≫ (⨆ j, F.obj j).subschemeι := by
    dsimp [a₀]
    rw [Category.assoc, ha, ← Category.assoc, Scheme.homOfLE_ι]
  have hsup : (⨆ j, F.obj j) ⊔ L ≤ ⨆ j, (intersect F L).obj j := by
    rw [iSup_sup]
    rfl
  let b₀ := inclusion hsup ≫ (comapSupIso (⨆ j, F.obj j) L).inv ≫ b
  have hb₀ : b₀ ≫ f = (⨆ j, (intersect F L).obj j).subschemeι := by
    dsimp [b₀]
    simp only [Category.assoc, hb, comapSupIso_inv_subschemeι_assoc,
      inclusion_subschemeι]
  exact twoStep_descends_of_extended_ideal F L j₀ hU f a₀ ha₀ b₀ hb₀
end AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation

namespace AlgebraicGeometry.Nisnevich
set_option backward.isDefEq.respectTransparency false in
/-- Compose all stratum sections with a morphism over the fixed base. -/
noncomputable def SplittingSequence.map {X Y : Scheme.{u}} {f : Y ⟶ X}
    (t : SplittingSequence f) {Z : Scheme.{u}} (g : Z ⟶ X) (h : Y ⟶ Z) (hh : h ≫ g = f) :
    SplittingSequence g := by
  induction t generalizing Z with
  | empty f hX => exact .empty g hX
  | step f I hI s hs tail ih =>
    let h' : pullback I.subschemeι f ⟶ pullback I.subschemeι g :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ h)
        (by rw [Category.assoc, hh, pullback.condition])
    exact .step g I hI (s ≫ h) (by rw [Category.assoc, hh, hs])
      (ih _ h' (by simp [h']))
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
set_option backward.isDefEq.respectTransparency false in
/-- Pull back the entire finite filtration along an arbitrary scheme morphism.
Actual pulled-back ideals and section equations are retained at every step. -/
noncomputable def SplittingSequence.baseChange {X Y : Scheme.{u}} {f : Y ⟶ X}
    (t : SplittingSequence f) {X' : Scheme.{u}} (g : X' ⟶ X) :
    SplittingSequence (pullback.fst g f) := by
  induction t generalizing X' with
  | empty f hX => exact .empty _ ⟨fun x ↦ hX.false (g x)⟩
  | step f I hI s hs tail ih =>
    let L := I.comap g
    let := hI
    have hL : LocallyOfFinitePresentation L.subschemeι := by
      rw [← I.comapIso_hom_fst g]
      infer_instance
    have hU : L.support.compl = g ⁻¹ᵁ I.support.compl := by
      rw [Scheme.IdealSheafData.support_comap]
      rfl
    let s₀ := X'.homOfLE (le_of_eq hU) ≫ g ∣_ I.support.compl ≫ s
    have hs₀ : Scheme.Opens.ι L.support.compl ≫ g = s₀ ≫ f := by
      dsimp [s₀]
      rw [Category.assoc, Category.assoc, hs, morphismRestrict_ι,
        ← Category.assoc, Scheme.homOfLE_ι]
    let h := (I.comapIso g).hom ≫ pullback.snd g I.subschemeι
    have hc : h ≫ I.subschemeι = L.subschemeι ≫ g := by
      dsimp [h]
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, I.comapIso_hom_fst]
    let p := pullback.fst h (pullback.fst I.subschemeι f)
    let q := pullback.snd h (pullback.fst I.subschemeι f)
    have he : (p ≫ L.subschemeι) ≫ g = (q ≫ pullback.snd I.subschemeι f) ≫ f := by
      calc
        (p ≫ L.subschemeι) ≫ g = (p ≫ h) ≫ I.subschemeι := by simp [Category.assoc, hc]
        _ = (q ≫ pullback.fst I.subschemeι f) ≫ I.subschemeι := by
          rw [pullback.condition]
        _ = (q ≫ pullback.snd I.subschemeι f) ≫ f := by
          rw [Category.assoc, pullback.condition, ← Category.assoc]
    let v := pullback.lift (p ≫ L.subschemeι) (q ≫ pullback.snd I.subschemeι f) he
    let m : pullback h (pullback.fst I.subschemeι f) ⟶
        pullback L.subschemeι (pullback.fst g f) := pullback.lift p v (by simp [v])
    exact .step _ L hL (pullback.lift (Scheme.Opens.ι L.support.compl) s₀ hs₀)
      (by simp) ((ih h).map _ m (by simp [m, p]))
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
@[simp] lemma SplittingSequence.length_map {X Y : Scheme.{u}} {f : Y ⟶ X}
    (t : SplittingSequence f) {Z : Scheme.{u}} (g : Z ⟶ X) (h : Y ⟶ Z) (hh : h ≫ g = f) :
    (t.map g h hh).length = t.length := by
  induction t generalizing Z with
  | empty => rfl
  | step f I hI s hs tail ih =>
    change (tail.map _ _ _).length + 1 = tail.length + 1
    rw [ih]
@[simp] lemma SplittingSequence.length_baseChange {X Y : Scheme.{u}} {f : Y ⟶ X}
    (t : SplittingSequence f) {X' : Scheme.{u}} (g : X' ⟶ X) :
    (t.baseChange g).length = t.length := by
  induction t generalizing X' with
  | empty => rfl
  | step f I hI s hs tail ih =>
    change ((tail.baseChange _).map _ _ _).length + 1 = tail.length + 1
    rw [length_map, ih]
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
set_option backward.isDefEq.respectTransparency false in
/-- Replace an iterated pullback by the pullback along its composite base map. -/
noncomputable def SplittingSequence.flatten {X Y Z W : Scheme.{u}} (f : Y ⟶ X)
    (i : Z ⟶ X) (g : W ⟶ Z) (j : W ⟶ X) (hj : g ≫ i = j)
    (t : SplittingSequence (pullback.fst g (pullback.fst i f))) :
    SplittingSequence (pullback.fst j f) := by
  let p := pullback.fst g (pullback.fst i f)
  let q := pullback.snd g (pullback.fst i f)
  have he : p ≫ j = (q ≫ pullback.snd i f) ≫ f := by
    rw [← hj, ← Category.assoc, pullback.condition, Category.assoc,
      pullback.condition, ← Category.assoc]
  let m := pullback.lift p (q ≫ pullback.snd i f) he
  exact t.map _ m (by simp [m, p])
set_option backward.isDefEq.respectTransparency false in
/-- Replace a pullback along a composite by the corresponding iterated pullback. -/
noncomputable def SplittingSequence.unflatten {X Y Z W : Scheme.{u}} (f : Y ⟶ X)
    (i : Z ⟶ X) (g : W ⟶ Z) (j : W ⟶ X) (hj : g ≫ i = j)
    (t : SplittingSequence (pullback.fst j f)) :
    SplittingSequence (pullback.fst g (pullback.fst i f)) := by
  have he : (pullback.fst j f ≫ g) ≫ i = pullback.snd j f ≫ f := by
    rw [Category.assoc, hj, pullback.condition]
  let q := pullback.lift (pullback.fst j f ≫ g) (pullback.snd j f) he
  let m : pullback j f ⟶ pullback g (pullback.fst i f) :=
    pullback.lift (pullback.fst j f) q (by simp [q])
  exact t.map _ m (by simp [m])
/-- Restrict a sequence on a pullback to a further base map, using its stated composite. -/
noncomputable def SplittingSequence.pullbackAlong {X Y Z W : Scheme.{u}} (f : Y ⟶ X)
    (i : Z ⟶ X) (g : W ⟶ Z) (j : W ⟶ X) (hj : g ≫ i = j)
    (t : SplittingSequence (pullback.fst i f)) :
    SplittingSequence (pullback.fst j f) :=
  (t.baseChange g).flatten f i g j hj
@[simp] lemma SplittingSequence.length_flatten {X Y Z W : Scheme.{u}} (f : Y ⟶ X)
    (i : Z ⟶ X) (g : W ⟶ Z) (j : W ⟶ X) (hj : g ≫ i = j)
    (t : SplittingSequence (pullback.fst g (pullback.fst i f))) :
    (t.flatten f i g j hj).length = t.length := by simp [flatten]
@[simp] lemma SplittingSequence.length_unflatten {X Y Z W : Scheme.{u}} (f : Y ⟶ X)
    (i : Z ⟶ X) (g : W ⟶ Z) (j : W ⟶ X) (hj : g ≫ i = j)
    (t : SplittingSequence (pullback.fst j f)) :
    (t.unflatten f i g j hj).length = t.length := by simp [unflatten]
@[simp] lemma SplittingSequence.length_pullbackAlong {X Y Z W : Scheme.{u}} (f : Y ⟶ X)
    (i : Z ⟶ X) (g : W ⟶ Z) (j : W ⟶ X) (hj : g ≫ i = j)
    (t : SplittingSequence (pullback.fst i f)) :
    (t.pullbackAlong f i g j hj).length = t.length := by simp [pullbackAlong]
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation
open AlgebraicGeometry.Nisnevich Opposite
variable {X Y : Scheme.{u}} {J : Type u} [Category.{u} J] [IsFiltered J]
set_option backward.isDefEq.respectTransparency false in
private lemma finite_sequence_descends_of_qcqs_aux [CompactSpace X] [QuasiSeparatedSpace X]
    (f : Y ⟶ X) [LocallyOfFinitePresentation f] (n : ℕ) :
    ∀ (F : J ⥤ X.IdealSheafData)
      (t : SplittingSequence (pullback.fst (⨆ j, F.obj j).subschemeι f)),
      t.length ≤ n → ∃ (j : J) (t' : SplittingSequence (pullback.fst (F.obj j).subschemeι f)),
        t'.length = t.length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F t ht
    cases t with
    | empty _ hT =>
      let := hT
      obtain ⟨j, hj⟩ := exists_empty_stage F
      exact ⟨j, .empty _ hj, rfl⟩
    | step _ K hK s hs tail =>
      let := hK
      obtain ⟨L, hL, hLK⟩ := exists_finitelyPresented_comap_eq_of_qcqs (⨆ j, F.obj j) K
      subst K
      let := hL
      have : Nonempty J := IsFiltered.nonempty
      let T := ⨆ j, F.obj j
      let K := L.comap T.subschemeι
      have hsup : T ⊔ L ≤ ⨆ j, (intersect F L).obj j := by
        dsimp [T]
        rw [iSup_sup]
        rfl
      let e := inclusion hsup ≫ (comapSupIso T L).inv
      have he : e ≫ (K.subschemeι ≫ T.subschemeι) =
          (⨆ j, (intersect F L).obj j).subschemeι := by
        dsimp [e, K]
        simp only [Category.assoc, comapSupIso_inv_subschemeι_assoc, inclusion_subschemeι]
      let tc := (tail.flatten f T.subschemeι K.subschemeι
        (K.subschemeι ≫ T.subschemeι) rfl).pullbackAlong f
        (K.subschemeι ≫ T.subschemeι) e (⨆ j, (intersect F L).obj j).subschemeι he
      have hlen : tc.length = tail.length := by simp [tc]
      have hlt : tail.length < n := by
        change tail.length + 1 ≤ n at ht
        omega
      obtain ⟨j, tj, htj⟩ := ih tail.length hlt (intersect F L) tc (by rw [hlen])
      let j₀ : Jᵒᵖ := op j
      let U := (F.obj j).subschemeι ⁻¹ᵁ L.support.compl
      have hU : IsCompact (U : Set (F.obj j).subscheme) :=
        QuasiCompact.isCompact_preimage (f := (F.obj j).subschemeι)
          L.support.compl L.support.compl.isOpen (isCompact_complement_of_locallyOfFinitePresentation_qc L)
      let a := s ≫ pullback.snd T.subschemeι f
      have ha : a ≫ f = Scheme.Opens.ι K.support.compl ≫ T.subschemeι := by
        dsimp [a]
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs]
      let a₀ := T.subscheme.homOfLE (le_of_eq (limit_open_complement_eq F L j₀)) ≫ a
      have ha₀ : a₀ ≫ f = ((closedCone F).π.app j₀ ⁻¹ᵁ U).ι ≫ T.subschemeι := by
        dsimp [a₀]
        rw [Category.assoc, ha, ← Category.assoc, Scheme.homOfLE_ι]
      obtain ⟨k, a', ha', haf⟩ := open_section_descends F j₀ U hU f a₀ ha₀
      -- k already lies over j, so its closed tail is a restriction of tj.
      let I := F.obj k.left.unop
      let d := inclusion ((intersect F L).map k.hom.unop).le
      have hd : d ≫ ((intersect F L).obj j).subschemeι = (I ⊔ L).subschemeι :=
        inclusion_subschemeι _
      let tk := tj.pullbackAlong f _ d (I ⊔ L).subschemeι hd
      let R := L.comap I.subschemeι
      have hR : LocallyOfFinitePresentation R.subschemeι := by
        rw [← L.comapIso_hom_fst I.subschemeι]
        infer_instance
      let z := (comapSupIso I L).hom
      have hz : z ≫ (I ⊔ L).subschemeι = R.subschemeι ≫ I.subschemeι := by
        rw [← inclusion_subschemeι (show I ≤ I ⊔ L from le_sup_left),
          ← Category.assoc, comapSupIso_hom_inclusion]
      let tr := tk.pullbackAlong f _ z (R.subschemeι ≫ I.subschemeι) hz
      let tt := tr.unflatten f I.subschemeι R.subschemeι (R.subschemeι ≫ I.subschemeι) rfl
      let sk := I.subscheme.homOfLE (le_of_eq (open_complement_eq F L j₀ k).symm) ≫ a'
      have hsk : sk ≫ f = Scheme.Opens.ι R.support.compl ≫ I.subschemeι := by
        dsimp [sk]
        rw [Category.assoc, haf, ← Category.assoc]
        change (_ ≫ Scheme.Opens.ι _) ≫ I.subschemeι = _
        rw [Scheme.homOfLE_ι]
      refine ⟨k.left.unop, .step _ R hR
        (pullback.lift (Scheme.Opens.ι R.support.compl) sk hsk.symm) (by simp) tt, ?_⟩
      simp only [SplittingSequence.length]
      congr 1
      simpa [tt, tr, tk, hlen] using htj
end AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation

namespace AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation
open AlgebraicGeometry.Nisnevich
/-- Every finite splitting sequence over a closed intersection in a qcqs scheme
 descends as a whole to a stage, with the same length. Closed ideals, open strata,
 section equations, and the empty end are constructed during the induction. -/
lemma finite_sequence_descends_of_qcqs {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    {J : Type u} [Category.{u} J] [IsFiltered J]
    (F : J ⥤ X.IdealSheafData) (f : Y ⟶ X) [LocallyOfFinitePresentation f]
    (t : SplittingSequence (pullback.fst (⨆ j, F.obj j).subschemeι f)) :
    ∃ (j : J) (t' : SplittingSequence (pullback.fst (F.obj j).subschemeι f)),
      t'.length = t.length :=
  finite_sequence_descends_of_qcqs_aux f t.length F t le_rfl
end AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation

namespace AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation
open AlgebraicGeometry.Nisnevich
/-- Affine specialization of equal-length finite splitting-sequence descent. -/
lemma finite_sequence_descends_of_affine {X Y : Scheme.{u}} [IsAffine X]
    {J : Type u} [Category.{u} J] [IsFiltered J]
    (F : J ⥤ X.IdealSheafData) (f : Y ⟶ X) [LocallyOfFinitePresentation f]
    (t : SplittingSequence (pullback.fst (⨆ j, F.obj j).subschemeι f)) :
    ∃ (j : J) (t' : SplittingSequence (pullback.fst (F.obj j).subschemeι f)),
      t'.length = t.length := finite_sequence_descends_of_qcqs F f t
end AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation

namespace AlgebraicGeometry.Nisnevich
open Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- Restrict the first stratum and attach a chosen splitting sequence on its closed part. -/
noncomputable def SplittingSequence.stepAfterBaseChange {X Y X' : Scheme.{u}} (f : Y ⟶ X)
    (I : X.IdealSheafData) (hI : LocallyOfFinitePresentation I.subschemeι)
    (s : Scheme.Opens.toScheme I.support.compl ⟶ Y)
    (hs : s ≫ f = Scheme.Opens.ι I.support.compl) (g : X' ⟶ X)
    (tail : SplittingSequence (pullback.fst (I.comap g).subschemeι (pullback.fst g f))) :
    SplittingSequence (pullback.fst g f) := by
  let L := I.comap g
  let := hI
  have hL : LocallyOfFinitePresentation L.subschemeι := by
    rw [← I.comapIso_hom_fst g]
    infer_instance
  have hU : L.support.compl = g ⁻¹ᵁ I.support.compl := by
    rw [support_comap]
    rfl
  let s₀ := X'.homOfLE (le_of_eq hU) ≫ g ∣_ I.support.compl ≫ s
  have hs₀ : Scheme.Opens.ι L.support.compl ≫ g = s₀ ≫ f := by
    dsimp [s₀]
    rw [Category.assoc, Category.assoc, hs, morphismRestrict_ι,
      ← Category.assoc, Scheme.homOfLE_ι]
  exact .step _ L hL (pullback.lift (Scheme.Opens.ι L.support.compl) s₀ hs₀) (by simp) tail

@[simp] lemma SplittingSequence.length_stepAfterBaseChange {X Y X' : Scheme.{u}} (f : Y ⟶ X)
    (I : X.IdealSheafData) (hI : LocallyOfFinitePresentation I.subschemeι)
    (s : Scheme.Opens.toScheme I.support.compl ⟶ Y)
    (hs : s ≫ f = Scheme.Opens.ι I.support.compl) (g : X' ⟶ X)
    (tail : SplittingSequence (pullback.fst (I.comap g).subschemeι (pullback.fst g f))) :
    (SplittingSequence.stepAfterBaseChange f I hI s hs g tail).length = tail.length + 1 := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A nonempty qcqs base has a finitely presented final closed stratum with a section;
its complement carries a strictly shorter sequence. -/
lemma SplittingSequence.exists_last_closed_section {X Y : Scheme.{u}} {f : Y ⟶ X}
    (t : SplittingSequence f) [CompactSpace X] [QuasiSeparatedSpace X] :
    IsEmpty X ∨ ∃ (I : X.IdealSheafData), LocallyOfFinitePresentation I.subschemeι ∧
      ∃ (s : I.subscheme ⟶ Y), s ≫ f = I.subschemeι ∧
      ∃ t' : SplittingSequence (pullback.fst (Scheme.Opens.ι I.support.compl) f),
        t'.length < t.length := by
  revert ‹CompactSpace X› ‹QuasiSeparatedSpace X›
  induction t with
  | empty f hX => intro _ _; exact Or.inl hX
  | @step X Y f K hK s hs tail ih =>
    intro hX hXqs
    let := hX
    let := hXqs
    let := hK
    let : CompactSpace K.subscheme := QuasiCompact.compactSpace_of_compactSpace K.subschemeι
    let : QuasiSeparatedSpace K.subscheme := quasiSeparatedSpace_of_quasiSeparated K.subschemeι
    rcases ih with he | ⟨L, hL, a, ha, tt, hlen⟩
    · let := he
      have hKtop : K = ⊤ := by
        rw [← ker_subschemeι K]
        exact (K.subschemeι.ker_eq_top_iff_isEmpty).mpr he
      have hU : K.support.compl = ⊤ := by rw [hKtop, support_top]; ext x; simp
      let e := X.homOfLE (le_of_eq hU.symm)
      let b : X ⟶ Y := X.topIso.inv ≫ e ≫ s
      have hb : b ≫ f = 𝟙 X := by
        dsimp [b, e]
        rw [Category.assoc, Category.assoc, hs, Scheme.homOfLE_ι]
        exact X.topIso.inv_hom_id
      let I : X.IdealSheafData := ⊥
      have hempty : IsEmpty (Scheme.Opens.toScheme I.support.compl) := by
        dsimp [I]
        exact ⟨fun x ↦ x.property (by trivial)⟩
      refine Or.inr ⟨I, inferInstance, I.subschemeι ≫ b, by simp [Category.assoc, hb],
        .empty _ hempty, ?_⟩
      change 0 < tail.length + 1
      omega
    · let := hL
      obtain ⟨M, hM, hML⟩ := exists_finitelyPresented_comap_eq_of_qcqs K L
      subst L
      let := hM
      let I := K ⊔ M
      let U := I.support.compl
      let g := Scheme.Opens.ι U
      let R := K.comap g
      let h : R.subscheme ⟶ K.subscheme := (K.comapIso g).hom ≫ pullback.snd g K.subschemeι
      have hh : h ≫ K.subschemeι = R.subschemeι ≫ g := by
        dsimp [h]
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, comapIso_hom_fst]
      have hr : Set.range h ⊆ Set.range (Scheme.Opens.ι (M.comap K.subschemeι).support.compl) := by
        rintro _ ⟨z, rfl⟩
        rw [Scheme.Opens.range_ι]
        change h z ∈ (M.comap K.subschemeι).support.compl
        rw [support_comap]
        intro hm
        have hk : K.subschemeι (h z) ∈ K.support := (range_subschemeι K).le ⟨h z, rfl⟩
        have hz : K.subschemeι (h z) = g (R.subschemeι z) :=
          congrArg (fun m : R.subscheme ⟶ X ↦ m z) hh
        have hx : g (R.subschemeι z) ∉ I.support := (R.subschemeι z).property
        apply hx
        rw [← hz]
        change K.subschemeι (h z) ∈ (K ⊔ M).support
        rw [support_sup]
        exact ⟨hk, hm⟩
      let h' := IsOpenImmersion.lift (Scheme.Opens.ι (M.comap K.subschemeι).support.compl) h hr
      have hh' : h' ≫ Scheme.Opens.ι (M.comap K.subschemeι).support.compl = h :=
        IsOpenImmersion.lift_fac _ _ _
      let t₀ := tt.flatten f K.subschemeι (Scheme.Opens.ι (M.comap K.subschemeι).support.compl)
        (Scheme.Opens.ι (M.comap K.subschemeι).support.compl ≫ K.subschemeι) rfl
      let t₁ := t₀.pullbackAlong f _ h' (R.subschemeι ≫ g)
        (by rw [← Category.assoc, hh', hh])
      let t₂ := t₁.unflatten f g R.subschemeι (R.subschemeι ≫ g) rfl
      let t' := SplittingSequence.stepAfterBaseChange f K hK s hs g t₂
      let b := (comapSupIso K M).inv ≫ a ≫ pullback.snd K.subschemeι f
      have hb : b ≫ f = I.subschemeι := by
        dsimp [b]
        rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc a, ha,
          ← Category.assoc, comapSupIso_inv_subschemeι, inclusion_subschemeι]
      refine Or.inr ⟨I, locallyOfFinitePresentation_sup K M, b, hb, t', ?_⟩
      simpa [t', t₂, t₁, t₀, SplittingSequence.length] using Nat.add_lt_add_right hlen 1
end AlgebraicGeometry.Nisnevich
