import SquareKit.SheafGroupoidStack
import SquareKit.Internal.PseudofunctorCoherence
import SquareKit.ElementSiteLocalEquivalence

/-! Principal bundles restricted to the original site, with their actual regular
unit and a covering sieve of local regular presentations. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.SheafGroupoid.OriginalSite
open CategoryTheory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (G : Operations J) [G.Laws]

/-- Restrict represented objects along sheafified representables. -/
abbrev presentation := (sectionParameter J).op.toPseudofunctor.comp G.pseudofunctor

/-- Restrict all principal bundles and all their equivariant arrows. -/
abbrev pseudofunctor :=
  (sectionParameter J).op.toPseudofunctor.comp (Bundle.pseudofunctor G)

/-- The strong unit is the restriction of the existing regular-bundle unit. -/
def unit : presentation G ⟶ pseudofunctor G :=
  PseudofunctorCoherence.precomp (sectionParameter J).op.toPseudofunctor (Bundle.unit G)

/-- Full faithfulness retains every represented arrow and automorphism. -/
def unitFullyFaithful (U : C) :
    ((unit G).app (.mk (op U))).toFunctor.FullyFaithful :=
  Bundle.regularFullyFaithful G

/-- Arrows on which a bundle admits an actual regular presentation. -/
def localPresentationSieve {U : C}
    (P : Bundle.Principal G ((sectionParameter J).obj U)) : Sieve U where
  arrows V f := ∃ m : G.Object ((sectionParameter J).obj V),
    Nonempty (Bundle.regular G m ≅ Bundle.reindex P ((sectionParameter J).map f))
  downward_closed := by
    rintro V W f ⟨m, ⟨e⟩⟩ g
    refine ⟨m.restrict G ((sectionParameter J).map g), ⟨?_⟩⟩
    exact StackLocalGeneration.refinedImageIso (unit G) f g e

/-- A section of the total space over a represented arrow gives its regular presentation. -/
def presentationOfLift {U V : C}
    (P : Bundle.Principal G ((sectionParameter J).obj U)) (f : V ⟶ U)
    (q : (sectionParameter J).obj V ⟶ Bundle.total P)
    (hq : q ≫ Bundle.projection P = (sectionParameter J).map f) :
    Bundle.regular G ((Bundle.localObject P).restrict G q) ≅
      Bundle.reindex P ((sectionParameter J).map f) :=
  (Bundle.restriction q).mapIso (Bundle.localIso P) ≪≫
    eqToIso (congrArg (Bundle.reindex P) hq)

/-- Local surjectivity at the generic section produces a covering sieve on the
original site, including sites with empty covers and genuinely joint covers. -/
theorem localPresentationSieve_mem {U : C}
    (P : Bundle.Principal G ((sectionParameter J).obj U)) :
    localPresentationSieve G P ∈ J U := by
  let x := sectionEquiv (𝟙 ((sectionParameter J).obj U))
  apply J.superset_covering (S := Presheaf.imageSieve (Bundle.projection P).hom x)
  · intro V f hf
    obtain ⟨t, ht⟩ := hf
    let q : (sectionParameter J).obj V ⟶ Bundle.total P := sectionEquiv.symm t
    have hq : q ≫ Bundle.projection P = (sectionParameter J).map f := by
      apply sectionEquiv.injective
      rw [sectionEquiv_comp]
      change (Bundle.projection P).hom.app (op V) (sectionEquiv (sectionEquiv.symm t)) = _
      rw [Equiv.apply_symm_apply, ht]
      simpa only [Category.comp_id, Quiver.Hom.unop_op, x] using
        (sectionEquiv_naturality f.op (𝟙 ((sectionParameter J).obj U))).symm
    exact ⟨(Bundle.localObject P).restrict G q, ⟨presentationOfLift G P f q hq⟩⟩
  · exact Presheaf.imageSieve_mem J (Bundle.projection P).hom x

end SquareKit.SheafGroupoid.OriginalSite

namespace SquareKit.SheafGroupoid.OriginalSite.Descent
open CategoryTheory Opposite
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {U : C} (R : Sieve U) (A : Sheaf J (Type (max u v)))

/-- The covering sieve together with an arbitrary sheaf coordinate. -/
def parameter : Cᵒᵖ ⥤ Type (max u v) where
  obj V := {f : V.unop ⟶ U // R f} × A.obj.obj V
  map k := TypeCat.ofHom fun x => ⟨⟨k.unop ≫ x.1.val,
    R.downward_closed x.1.property k.unop⟩, A.obj.map k x.2⟩
  map_id V := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Prod.ext
    · apply Subtype.ext; exact Category.id_comp _
    · exact A.obj.map_id_apply _ _
  map_comp k l := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Prod.ext
    · apply Subtype.ext; exact Category.assoc _ _ _
    · exact A.obj.map_comp_apply _ _ _

/-- The actual map from a covering sieve to the sheafified representable, with
the additional coordinate retained. -/
def parameterMap : parameter R A ⟶ (SheafRelation.product ((sectionParameter J).obj U) A).obj where
  app V := TypeCat.ofHom fun x =>
    ((toSheafify J (uliftYoneda.{u}.obj U)).app V ⟨x.1.val⟩, x.2)
  naturality V W k := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Prod.ext
    · exact ConcreteCategory.congr_hom
        (NatTrans.naturality (toSheafify J (uliftYoneda.{u}.obj U)) k) ⟨x.1.val⟩
    · rfl

instance parameterMap_isLocallyInjective : Presheaf.IsLocallyInjective J (parameterMap R A) where
  equalizerSieve_mem {V} x y h := by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply J.superset_covering (S := Presheaf.equalizerSieve
      (F := uliftYoneda.{u}.obj U) (ULift.up x.1.val) (ULift.up y.1.val))
    · intro W k hk
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg ULift.down hk
      · exact congrArg (A.obj.map k.op) h₂
    · exact Presheaf.equalizerSieve_mem J (toSheafify J (uliftYoneda.{u}.obj U)) _ _ h₁

/-- A covering sieve remains locally surjective after sheafification and adding
an arbitrary sheaf coordinate. This includes the empty covering sieve. -/
theorem parameterMap_isLocallySurjective (hR : R ∈ J U) :
    Presheaf.IsLocallySurjective J (parameterMap R A) where
  imageSieve_mem {V} x := by
    apply J.transitive (Presheaf.imageSieve_mem J
      (toSheafify J (uliftYoneda.{u}.obj U)) x.1)
    rintro W k ⟨f, hf⟩
    apply J.superset_covering _ (J.pullback_stable f.down hR)
    intro T l hl
    refine ⟨⟨⟨l ≫ f.down, hl⟩, A.obj.map (l ≫ k).op x.2⟩, ?_⟩
    apply Prod.ext
    · change (toSheafify J (uliftYoneda.{u}.obj U)).app (op T) ⟨l ≫ f.down⟩ = _
      have hn := NatTrans.naturality_apply (toSheafify J (uliftYoneda.{u}.obj U)) l.op f
      change (toSheafify J (uliftYoneda.{u}.obj U)).app (op T) ⟨l ≫ f.down⟩ =
        ((sectionParameter J).obj U).obj.map l.op
          ((toSheafify J (uliftYoneda.{u}.obj U)).app (op W) f) at hn
      rw [hn]
      rw [hf]
      exact (((sectionParameter J).obj U).obj.map_comp_apply k.op l.op x.1).symm
    · rfl

/-- Sheaf families on a covering sieve extend to the sheafified parameter. -/
def parameterSheafEquivalence (hR : R ∈ J U) :
    Sheaf (ElementSite.topology (parameter R A) J) (Type (max u v)) ≌
      Sheaf (ElementSite.topology
        (SheafRelation.product ((sectionParameter J).obj U) A).obj J) (Type (max u v)) := by
  letI := parameterMap_isLocallySurjective R A hR
  exact ElementSite.localSheafEquivalence (parameterMap R A) J (Type (max u v))

end SquareKit.SheafGroupoid.OriginalSite.Descent

namespace SquareKit.SheafGroupoid.OriginalSite.Descent
open CategoryTheory Opposite
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

abbrev sectionOfArrow {U V : C} (f : U ⟶ V) :=
  sectionEquiv ((sectionParameter J).map f)

theorem map_sectionOfArrow {U V W : C} (f : U ⟶ V) (g : V ⟶ W) :
    ((sectionParameter J).map g).hom.app (op U) (sectionOfArrow (J := J) f) =
      sectionOfArrow (J := J) (f ≫ g) := by
  rw [← sectionEquiv_comp, ← (sectionParameter J).map_comp]

theorem restrict_sectionOfArrow {U V W : C} (f : U ⟶ V) (k : W ⟶ U) :
    ((sectionParameter J).obj V).obj.map k.op (sectionOfArrow (J := J) f) =
      sectionOfArrow (J := J) (k ≫ f) := by
  rw [← sectionEquiv_naturality, ← (sectionParameter J).map_comp]
  rfl

theorem map_generic {U V : C} (f : U ⟶ V) :
    ((sectionParameter J).map f).hom.app (op U) (sectionOfArrow (J := J) (𝟙 U)) =
      sectionOfArrow (J := J) f := by
  rw [map_sectionOfArrow, Category.id_comp]

variable {G : Operations J} [G.Laws]

omit [G.Laws] in
theorem genericPairEq {U V : C} (f : U ⟶ V) (m : G.Section (op U)) :
    (((sectionParameter J).map f).hom.app (op U) (sectionOfArrow (J := J) (𝟙 U)), m.val) =
      (sectionOfArrow (J := J) f, m.val) := Prod.ext (map_generic f) rfl

abbrev fiber {V : C} (P : Bundle.Principal G ((sectionParameter J).obj V))
    {U : C} (f : U ⟶ V) (m : G.Section (op U)) :=
  Bundle.Fiber G _ P.family
    (((sectionParameter J).obj V).obj.elementsMk (op U) (sectionOfArrow (J := J) f)) m

def evaluate {V W U : C} {P : Bundle.Principal G ((sectionParameter J).obj V)}
    {Q : Bundle.Principal G ((sectionParameter J).obj W)}
    {f : U ⟶ V} {g : U ⟶ W}
    (h : Bundle.reindex P ((sectionParameter J).map f) ⟶
      Bundle.reindex Q ((sectionParameter J).map g)) (m : G.Section (op U)) :
    fiber P f m → fiber Q g m := fun p =>
  Q.family.family.map (ElementFamilies.vertical _
    (genericPairEq g m))
    (h.hom.app (Bundle.point G ((sectionParameter J).obj U)
      (((sectionParameter J).obj U).obj.elementsMk (op U) (sectionOfArrow (J := J) (𝟙 U))) m)
      (P.family.family.map (ElementFamilies.vertical _
        (genericPairEq f m).symm) p))

theorem evaluate_id {V U : C} {P : Bundle.Principal G ((sectionParameter J).obj V)}
    (f : U ⟶ V) (m : G.Section (op U)) (p : fiber P f m) :
    evaluate (𝟙 (Bundle.reindex P ((sectionParameter J).map f))) m p = p := by
  change P.family.family.map _ (P.family.family.map _ p) = p
  rw [← ConcreteCategory.comp_apply, ← P.family.family.map_comp]
  have h : ElementFamilies.vertical (Bundle.base G ((sectionParameter J).obj V)).obj
      (genericPairEq f m).symm ≫
      ElementFamilies.vertical _ (genericPairEq f m) = 𝟙 _ := by
    apply Functor.Elements.hom_ext
    simp [ElementFamilies.vertical]
  rw [h]
  erw [P.family.family.map_id]
  rfl

theorem evaluate_comp {V W T U : C}
    {P : Bundle.Principal G ((sectionParameter J).obj V)}
    {Q : Bundle.Principal G ((sectionParameter J).obj W)}
    {B : Bundle.Principal G ((sectionParameter J).obj T)}
    {f : U ⟶ V} {g : U ⟶ W} {k : U ⟶ T}
    (h : Bundle.reindex P ((sectionParameter J).map f) ⟶
      Bundle.reindex Q ((sectionParameter J).map g))
    (l : Bundle.reindex Q ((sectionParameter J).map g) ⟶
      Bundle.reindex B ((sectionParameter J).map k))
    (m : G.Section (op U)) (p : fiber P f m) :
    evaluate (h ≫ l) m p = evaluate l m (evaluate h m p) := by
  have hc : ElementFamilies.vertical (Bundle.base G ((sectionParameter J).obj W)).obj
      (genericPairEq g m) ≫
      ElementFamilies.vertical _ (genericPairEq g m).symm = 𝟙 _ := by
    apply Functor.Elements.hom_ext
    simp [ElementFamilies.vertical]
  have cancel (q : (Bundle.reindex Q ((sectionParameter J).map g)).family.family.obj
      (Bundle.point G ((sectionParameter J).obj U)
        (((sectionParameter J).obj U).obj.elementsMk (op U)
          (sectionOfArrow (J := J) (𝟙 U))) m)) :
      Q.family.family.map (ElementFamilies.vertical _ (genericPairEq g m).symm)
        (Q.family.family.map (ElementFamilies.vertical _ (genericPairEq g m)) q) = q := by
    rw [← ConcreteCategory.comp_apply, ← Q.family.family.map_comp, hc, Q.family.family.map_id]
    rfl
  dsimp only [evaluate]
  rw [cancel]
  rfl

def compositionIso {V U W : C} (P : Bundle.Principal G ((sectionParameter J).obj V))
    (f : U ⟶ V) (k : W ⟶ U) :
    Bundle.reindex P ((sectionParameter J).map (k ≫ f)) ≅
      Bundle.reindex (Bundle.reindex P ((sectionParameter J).map f)) ((sectionParameter J).map k) :=
  eqToIso (by rw [(sectionParameter J).map_comp]; rfl)

theorem restriction_comp_eq {V U W : C} (f : U ⟶ V) (k : W ⟶ U) :
    (pseudofunctor G).map (k ≫ f).op.toLoc =
      (pseudofunctor G).map f.op.toLoc ≫ (pseudofunctor G).map k.op.toLoc := by
  change (Bundle.restriction ((sectionParameter J).map (k ≫ f))).toCatHom =
    (Bundle.restriction ((sectionParameter J).map f)).toCatHom ≫
      (Bundle.restriction ((sectionParameter J).map k)).toCatHom
  rw [(sectionParameter J).map_comp]
  rfl

theorem mapComp'_eq {V U W : C} (f : U ⟶ V) (k : W ⟶ U) :
    (pseudofunctor G).mapComp' f.op.toLoc k.op.toLoc (k ≫ f).op.toLoc (by grind) =
      eqToIso (restriction_comp_eq (G := G) f k) := by
  dsimp only [Pseudofunctor.mapComp', pseudofunctor, Pseudofunctor.comp]
  simp only [Functor.toPseudofunctor_mapComp, Bundle.pseudofunctor,
    Functor.toPseudofunctor'_mapComp, Quiver.Hom.toLoc,
    PrelaxFunctor.map₂Iso_eqToIso, eqToIso_trans]


theorem pullHom_eq {V W U T : C}
    {P : Bundle.Principal G ((sectionParameter J).obj V)}
    {Q : Bundle.Principal G ((sectionParameter J).obj W)} {f : U ⟶ V} {g : U ⟶ W}
    (h : Bundle.reindex P ((sectionParameter J).map f) ⟶
      Bundle.reindex Q ((sectionParameter J).map g)) (k : T ⟶ U) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := pseudofunctor G)
      h k (k ≫ f) (k ≫ g) =
    (compositionIso P f k).hom ≫ h.reindex ((sectionParameter J).map k) ≫
      (compositionIso Q g k).inv := by
  simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, mapComp'_eq,
    eqToIso.hom, eqToIso.inv, Cat.eqToHom_app]
  rfl

end SquareKit.SheafGroupoid.OriginalSite.Descent
