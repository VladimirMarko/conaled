import SquareKit.SheafTruncation
import Mathlib.CategoryTheory.Adjunction.Limits

/-! Transport of closed predicates between sheaf categories. Carrier, arrow and
section universes are independent. Local existence is characterized by its
universal property against closed predicates. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace SquareKit.SheafPredicate
universe u v w u' v' w' u'' v'' w''
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  {E : Type u''} [Category.{v''} E] {L : GrothendieckTopology E}
  {X Y Z : Sheaf J (Type w)}

theorem injective_app (m : X ⟶ Y) [Mono m] (U : Cᵒᵖ) :
    Function.Injective (m.hom.app U) :=
  (mono_iff_injective _).mp (((sheafToPresheaf J (Type w)) ⋙ (evaluation _ _).obj U).map_mono m)

theorem range_le_iff_factor (f : X ⟶ Z) (m : Y ⟶ Z) [Mono m] :
    Subfunctor.range f.hom ≤ Subfunctor.range m.hom ↔ ∃ t : X ⟶ Y, t ≫ m = f := by
  constructor
  · intro h
    let e := SheafTruncation.rangeIso m (injective_app m)
    let t := lift _ (SheafTruncation.range_closed m (injective_app m)) f
      (fun U x ↦ h U ⟨x, rfl⟩)
    have he : e.hom ≫ inclusion _ _ = m := SheafTruncation.rangeIso_projection m _
    have hfac := e.inv ≫= he
    rw [Iso.inv_hom_id_assoc] at hfac
    exact ⟨t ≫ e.inv, by rw [Category.assoc, ← hfac]; rfl⟩
  · rintro ⟨t, rfl⟩
    exact Subfunctor.range_comp_le t.hom m.hom

theorem range_precomp_iso (e : X ≅ Y) (g : Y ⟶ Z) :
    Subfunctor.range (e.hom ≫ g).hom = Subfunctor.range g.hom := by
  apply le_antisymm (Subfunctor.range_comp_le e.hom.hom g.hom)
  have h := Subfunctor.range_comp_le e.inv.hom (e.hom ≫ g).hom
  change Subfunctor.range (e.inv ≫ e.hom ≫ g).hom ≤ _ at h
  rwa [Iso.inv_hom_id_assoc] at h

variable (F : Sheaf J (Type w) ⥤ Sheaf K (Type w'))

/-- The actual range of the transported inclusion. -/
def transport (P : Subfunctor X.obj) (hP : Closed P) : Subfunctor (F.obj X).obj :=
  Subfunctor.range (F.map (inclusion P hP)).hom

theorem transport_closed [F.PreservesMonomorphisms] (P : Subfunctor X.obj) (hP : Closed P) :
    Closed (transport F P hP) :=
  SheafTruncation.range_closed _ (injective_app _)

theorem transport_mono {P Q : Subfunctor X.obj} (hP : Closed P) (hQ : Closed Q) (e : P ≤ Q) :
    transport F P hP ≤ transport F Q hQ := by
  let t := lift Q hQ (inclusion P hP) (fun U x ↦ e U x.property)
  have h : F.map t ≫ F.map (inclusion Q hQ) = F.map (inclusion P hP) :=
    (F.map_comp t (inclusion Q hQ)).symm
  unfold transport
  rw [← h]
  exact Subfunctor.range_comp_le _ _

@[simp] theorem transport_id (P : Subfunctor X.obj) (hP : Closed P) :
    transport (𝟭 _) P hP = P := Subfunctor.range_ι P

theorem transport_comp [F.PreservesMonomorphisms] (G : Sheaf K (Type w') ⥤ Sheaf L (Type w''))
    (P : Subfunctor X.obj) (hP : Closed P) :
    transport (F ⋙ G) P hP = transport G _ (transport_closed F P hP) := by
  let m := F.map (inclusion P hP)
  let e := SheafTruncation.rangeIso m (injective_app m)
  have he : e.hom ≫ inclusion _ _ = m := SheafTruncation.rangeIso_projection m _
  change Subfunctor.range (G.map m).hom = _
  have h : G.map m = G.map e.hom ≫ G.map (inclusion _ _) :=
    (congrArg G.map he.symm).trans (G.map_comp _ _)
  rw [h]
  exact range_precomp_iso (G.mapIso e) _

theorem transport_preimage [PreservesLimitsOfShape WalkingCospan F]
    (P : Subfunctor Y.obj) (hP : Closed P) (f : X ⟶ Y) :
    transport F _ (SheafImage.preimage_isSheaf P f hP) =
      (transport F P hP).preimage (F.map f).hom := by
  ext U x
  have h := SheafImage.sections_isPullback ((subtype_pullback P hP f).map F) U
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(F.map (reindexMap P hP f)).hom.app U y, ConcreteCategory.congr_hom h.w y⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, _, hz⟩ := Types.exists_of_isPullback h y x hy
    exact ⟨z, hz⟩

theorem transport_inf [PreservesLimitsOfShape WalkingCospan F]
    (P Q : Subfunctor X.obj) (hP : Closed P) (hQ : Closed Q) :
    transport F _ (SheafImage.inf_isSheaf P Q hP hQ) =
      transport F P hP ⊓ transport F Q hQ := by
  have hi := SheafImage.inf_isSheaf P Q hP hQ
  refine le_antisymm (le_inf (transport_mono F hi hP inf_le_left)
    (transport_mono F hi hQ inf_le_right)) ?_
  let m := inclusion _ hi
  let a := lift P hP m (fun _ x ↦ x.property.1)
  let b := lift Q hQ m (fun _ x ↦ x.property.2)
  have sq : IsPullback a b (inclusion P hP) (inclusion Q hQ) := by
    apply IsPullback.mk' (by rfl)
    · intro W f g h _
      apply (cancel_mono m).mp
      exact congrArg (fun t ↦ t ≫ inclusion P hP) h
    · intro W f g hg
      let t := lift _ hi (f ≫ inclusion P hP) (fun U x ↦ by
        refine ⟨(f.hom.app U x).property, ?_⟩
        rw [hg]
        exact (g.hom.app U x).property)
      exact ⟨t, (cancel_mono (inclusion P hP)).mp rfl, (cancel_mono (inclusion Q hQ)).mp hg⟩
  rintro U x ⟨⟨y, hy⟩, z, hz⟩
  obtain ⟨t, ht, _⟩ := Types.exists_of_isPullback
    (SheafImage.sections_isPullback (sq.map F) U) y z (hy.trans hz.symm)
  refine ⟨t, ?_⟩
  have h : F.map m = F.map a ≫ F.map (inclusion P hP) := F.map_comp a (inclusion P hP)
  change (F.map m).hom.app U t = x
  rw [h]
  exact (congrArg ((F.map (inclusion P hP)).hom.app U) ht).trans hy

/-- Equations use just the equalizer of the interpreted pair. -/
theorem transport_equation (f g : X ⟶ Y) [PreservesLimit (parallelPair f g) F]
    (P : Subfunctor X.obj) (hP : Closed P)
    (e : ∀ U x, P.obj U x ↔ f.hom.app U x = g.hom.app U x)
    (U : Dᵒᵖ) (x : (F.obj X).obj.obj U) :
    (transport F P hP).obj U x ↔ (F.map f).hom.app U x = (F.map g).hom.app U x := by
  let m := inclusion P hP
  have he : m ≫ f = m ≫ g := by
    ext V y
    exact (e V y.val).mp y.property
  let lim : IsLimit (Fork.ofι m he) := Fork.IsLimit.mk _
    (fun s ↦ lift P hP s.ι (fun V y ↦
      (e V _).mpr (congrArg (fun k ↦ k.hom.app V y) s.condition)))
    (fun _ ↦ rfl) (fun _ _ h ↦ (cancel_mono m).mp h)
  let H := F ⋙ sheafToPresheaf K (Type w') ⋙ (evaluation _ _).obj U
  have hl := isLimitForkMapOfIsLimit H he lim
  constructor
  · rintro ⟨y, rfl⟩
    exact ConcreteCategory.congr_hom ((H.map_comp m f).symm.trans
      ((congrArg H.map he).trans (H.map_comp m g))) y
  · intro h
    let a : PUnit.{w'+1} ⟶ H.obj X := ↾fun _ ↦ x
    obtain ⟨t, ht⟩ := Fork.IsLimit.lift' hl a (by ext; exact h)
    exact ⟨t PUnit.unit, ConcreteCategory.congr_hom ht PUnit.unit⟩

theorem range_le_preimage (m : X ⟶ Y) (f : Y ⟶ Z) (P : Subfunctor Z.obj) :
    Subfunctor.range m.hom ≤ P.preimage f.hom ↔ Subfunctor.range (m ≫ f).hom ≤ P := by
  rw [← Subfunctor.image_le_iff, ← Subfunctor.range_comp]
  rfl

variable {G : Sheaf K (Type w') ⥤ Sheaf J (Type w)}

/-- Test an inclusion into a closed target by transposing the factorization.
This needs an adjunction but no exactness or small-site hypothesis. -/
theorem transport_le_preimage (adj : F ⊣ G) (P : Subfunctor X.obj) (hP : Closed P)
    {B : Sheaf K (Type w')} (g : F.obj X ⟶ B) (Q : Subfunctor B.obj) (hQ : Closed Q) :
    transport F P hP ≤ Q.preimage g.hom ↔
      P ≤ (transport G Q hQ).preimage ((adj.homEquiv _ _) g).hom := by
  have := adj.isRightAdjoint
  have hr : Subfunctor.range (inclusion P hP).hom = P := Subfunctor.range_ι P
  have hs : Subfunctor.range (inclusion Q hQ).hom = Q := Subfunctor.range_ι Q
  unfold transport
  rw [range_le_preimage]
  conv_lhs => rhs; rw [← hs]
  conv_rhs => lhs; rw [← hr]
  rw [range_le_preimage, range_le_iff_factor, range_le_iff_factor]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨adj.homEquiv _ _ t, by rw [← adj.homEquiv_naturality_right, ht,
      adj.homEquiv_naturality_left]⟩
  · rintro ⟨t, ht⟩
    refine ⟨(adj.homEquiv _ _).symm t, (adj.homEquiv _ _).injective ?_⟩
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, ht,
      adj.homEquiv_naturality_left]

/-- An adjunction and preservation of the image inclusion suffice for local
existence. Factorization against closed predicates avoids choosing global witnesses. -/
theorem transport_localImage [F.PreservesMonomorphisms] (adj : F ⊣ G)
    (P : Subfunctor X.obj) (hP : Closed P) (f : X ⟶ Y) :
    transport F _ (SheafImage.localImage_isSheaf P f) =
      SheafImage.localImage (transport F P hP) (F.map f) := by
  have := adj.isRightAdjoint
  have compare (Q : Subfunctor (F.obj Y).obj) (hQ : Closed Q) :
      transport F _ (SheafImage.localImage_isSheaf P f) ≤ Q ↔
        SheafImage.localImage (transport F P hP) (F.map f) ≤ Q := by
    have h := transport_le_preimage F adj _ (SheafImage.localImage_isSheaf P f)
      (𝟙 (F.obj Y)) Q hQ
    have h' := transport_le_preimage F adj P hP (F.map f ≫ 𝟙 (F.obj Y)) Q hQ
    rw [adj.homEquiv_naturality_left, Category.comp_id] at h'
    rw [SheafImage.adjunction _ _ _ hQ, h']
    exact h.trans (SheafImage.adjunction _ _ _
      (SheafImage.preimage_isSheaf _ _ (transport_closed G Q hQ)))
  exact le_antisymm ((compare _ (SheafImage.localImage_isSheaf _ _)).mpr le_rfl)
    ((compare _ (transport_closed F _ (SheafImage.localImage_isSheaf P f))).mp le_rfl)

/-- Restricting the source turns a local existential into the sheaf image
of a map. Apply `SheafImage.imageEquiv` on the right for Mathlib's image. -/
theorem localImage_inclusion (P : Subfunctor X.obj) (hP : Closed P) (f : X ⟶ Y) :
    SheafImage.localImage P f = SheafImage.localImage ⊤ (inclusion P hP ≫ f) := by
  rw [SheafImage.top_eq_range]
  change _ = (Subfunctor.range (P.ι ≫ f.hom)).sheafify J
  rw [Subfunctor.range_comp, Subfunctor.range_ι]
  rfl

end SquareKit.SheafPredicate
