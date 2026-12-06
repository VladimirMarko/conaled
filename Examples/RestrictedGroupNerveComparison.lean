import SquareKit.Internal.Cubical.HomotopyLevelTransport
import SquareKit.Internal.Cubical.CartesianNativePathWhiskering
import SquareKit.Internal.Cubical.GroupoidNerve
import Examples.RestrictedIntegerComparison
import SquareKit.Internal.Cubical.CartesianPathMapCoherence

/-! Actual small group-nerve admissions and the restricted selected automorphism ua decoder. -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison
open CategoryTheory SquareKit.Cubical
universe u
variable (G : Type u) [Group G] (Γ : Presheaf.Context.{u})
noncomputable def sourceCode := Presheaf.GroupNerve.code G Γ
noncomputable def targetCode := Cartesian.GroupNerve.code G (Cartesian.restrict Γ)
noncomputable def sourceIso : Presheaf.SmallUniverse.liftedDecode (sourceCode G Γ) ≅
    Presheaf.Raising.family (Presheaf.GroupNerve.family G Γ) :=
  Presheaf.Raising.iso (Presheaf.GroupNerve.decodedIso G Γ)
noncomputable def targetIso : Cartesian.SmallUniverse.liftedDecode (targetCode G Γ) ≅
    Cartesian.Raising.family (Cartesian.GroupNerve.family G (Cartesian.restrict Γ)) :=
  Cartesian.Raising.iso (Cartesian.GroupNerve.decodedIso G (Cartesian.restrict Γ))
def raisedRestriction : Cartesian.restrictFamily (Presheaf.Raising.family (Presheaf.GroupNerve.family G Γ)) ≅
    Cartesian.Raising.family (Cartesian.GroupNerve.family G (Cartesian.restrict Γ)) :=
  Cartesian.Raising.iso (Presheaf.GroupNerve.restrictionIso G Γ)
noncomputable def carrierIso : Cartesian.restrictFamily (Presheaf.SmallUniverse.liftedDecode (sourceCode G Γ)) ≅
    Cartesian.SmallUniverse.liftedDecode (targetCode G Γ) :=
  Functor.isoWhiskerLeft (Cartesian.elements _) (sourceIso G Γ) ≪≫ raisedRestriction G Γ ≪≫ (targetIso G Γ).symm
noncomputable def sourceAut (e : G ≃* G) : Presheaf.SmallUniverse.liftedDecode (sourceCode G Γ) ≅
    Presheaf.SmallUniverse.liftedDecode (sourceCode G Γ) :=
  sourceIso G Γ ≪≫ Presheaf.Raising.iso (Presheaf.GroupNerve.autIso e Γ) ≪≫ (sourceIso G Γ).symm
noncomputable def targetAut (e : G ≃* G) : Cartesian.SmallUniverse.liftedDecode (targetCode G Γ) ≅
    Cartesian.SmallUniverse.liftedDecode (targetCode G Γ) :=
  targetIso G Γ ≪≫ Cartesian.Raising.iso (Cartesian.GroupNerve.autIso e (Cartesian.restrict Γ)) ≪≫ (targetIso G Γ).symm
end Examples.RestrictedGroupNerveComparison
namespace Examples.RestrictedGroupNerveComparison.NativeIsoLine
open CategoryTheory SquareKit.Cubical.Presheaf
variable {Γ : Context.{1}} (a b : Γ ⟶ smallFamilyCodes.{0})
  (k : SmallUniverse.liftedDecode a ≅ SmallUniverse.liftedDecode b)
noncomputable def chartIso {Δ : Context.{0}} (σ : raisedContext Δ ⟶ Γ) : decode (σ ≫ a) ≅ decode (σ ≫ b) where
  hom := SmallUniverse.lowerChartMap a b σ k.hom
  inv := SmallUniverse.lowerChartMap b a σ k.inv
  hom_inv_id := by
    ext x z
    exact congrArg (fun f => (f.app (σ.mapElements.obj ((raisedElements Δ).obj x)) (ULift.up z)).down) k.hom_inv_id
  inv_hom_id := by
    ext x z
    exact congrArg (fun f => (f.app (σ.mapElements.obj ((raisedElements Δ).obj x)) (ULift.up z)).down) k.inv_hom_id
variable (E : HomotopyEquivalence k.hom)
noncomputable def path := SmallUniverse.NativeUnivalence.ua a b k.hom E
noncomputable def unglue := SmallUniverse.NativeUnivalence.unglue a b k.hom E
noncomputable def unglueIso :
    SmallUniverse.liftedDecode (SmallUniverse.codeOfPath (path a b k E)) ≅
      reindex (SmallUniverse.liftedDecode b) (projection (interval Γ)) := by
  have hg (x) : Function.Bijective ((unglue a b k E).app x) := by
    let σ := SmallUniverse.chart (intervalBase x)
    let e := SmallUniverse.lowerChartEquivalence a b σ k.hom E
    have hc := ((Examples.RestrictedIntegerComparison.smallUnglueIso (σ ≫ a) (σ ≫ b) (chartIso a b k σ) e).app
      (SmallUniverse.NativeUnivalence.smallPoint x)).toEquiv.bijective
    exact (Equiv.cast (congrArg (SmallUniverse.liftedDecode b).obj
      (SmallUniverse.NativeUnivalence.chartBasePoint_eq x))).bijective.comp
      (Equiv.ulift.symm.bijective.comp (hc.comp Equiv.ulift.bijective))
  letI : ∀ x, IsIso ((unglue a b k E).app x) := fun x => (isIso_iff_bijective _).mpr (hg x)
  letI : IsIso (unglue a b k E) := NatIso.isIso_of_isIso_app (unglue a b k E)
  let result := asIso (unglue a b k E)
  exact result
end Examples.RestrictedGroupNerveComparison.NativeIsoLine
namespace Examples.RestrictedGroupNerveComparison
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
variable (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom)
noncomputable def sourcePath := NativeIsoLine.path (sourceCode G Γ) (sourceCode G Γ) (sourceAut G Γ e) E
noncomputable def line := Presheaf.SmallUniverse.liftedDecode (Presheaf.SmallUniverse.codeOfPath (sourcePath G Γ e E))
noncomputable def relative := Cartesian.relativeFamily (line G Γ e E)
noncomputable def relativeIso : relative G Γ e E ≅
    Cartesian.reindex (Cartesian.SmallUniverse.liftedDecode (targetCode G Γ))
      (Cartesian.projection (Cartesian.interval (Cartesian.restrict (Presheaf.raisedContext Γ)))) :=
  Functor.isoWhiskerLeft (Cartesian.intervalElements (Presheaf.raisedContext Γ))
    (NativeIsoLine.unglueIso (sourceCode G Γ) (sourceCode G Γ) (sourceAut G Γ e) E) ≪≫
  Functor.isoWhiskerLeft (Cartesian.projection (Cartesian.interval _)).mapElements (carrierIso G Γ)
noncomputable def relativeSmall : Cartesian.SmallUniverse.SmallPresentation.Data (relative G Γ e E) where
  Fiber x := (Presheaf.SmallUniverse.decodePresentation (Presheaf.SmallUniverse.codeOfPath (sourcePath G Γ e E))).Fiber
    ((Cartesian.intervalElements (Presheaf.raisedContext Γ)).obj x)
  equiv x := (Presheaf.SmallUniverse.decodePresentation (Presheaf.SmallUniverse.codeOfPath (sourcePath G Γ e E))).equiv
    ((Cartesian.intervalElements (Presheaf.raisedContext Γ)).obj x)
noncomputable def relativeFilling : Cartesian.Filling (relative G Γ e E) :=
  ((Cartesian.SmallUniverse.NativeDecode.filling (targetCode G Γ)).reindex
    (Cartesian.projection (Cartesian.interval _))).transport (relativeIso G Γ e E).symm
theorem relativeFilling_lawful : (relativeFilling G Γ e E).Lawful :=
  Cartesian.Filling.transport_lawful _ _
    ((Cartesian.SmallUniverse.NativeDecode.filling_lawful (targetCode G Γ)).reindex
      (Cartesian.projection (Cartesian.interval _)))
noncomputable def admittedLine := Cartesian.SmallUniverse.LargeConstructors.construct
  (relativeSmall G Γ e E) (relativeFilling G Γ e E) (relativeFilling_lawful G Γ e E)
noncomputable def endpointZero : Cartesian.reindex (relative G Γ e E) (Cartesian.endpointSub _ false) ≅
    Cartesian.SmallUniverse.liftedDecode (targetCode G Γ) :=
  Functor.isoWhiskerLeft (Cartesian.elements _)
    (eqToIso (Presheaf.SmallUniverse.NativeUnivalence.decode_zero (sourcePath G Γ e E))) ≪≫ carrierIso G Γ
noncomputable def endpointOne : Cartesian.reindex (relative G Γ e E) (Cartesian.endpointSub _ true) ≅
    Cartesian.SmallUniverse.liftedDecode (targetCode G Γ) :=
  Functor.isoWhiskerLeft (Cartesian.elements _)
    (eqToIso (Presheaf.SmallUniverse.NativeUnivalence.decode_one (sourcePath G Γ e E))) ≪≫ carrierIso G Γ
end Examples.RestrictedGroupNerveComparison

namespace Examples.RestrictedGroupNerveComparison
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
variable (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom)
set_option backward.isDefEq.respectTransparency false in
theorem aut_conjugate :
    Functor.whiskerLeft (Cartesian.elements _) (sourceAut G Γ e).hom ≫ (carrierIso G Γ).hom =
      (carrierIso G Γ).hom ≫ (targetAut G Γ e).hom := by
  let s := Functor.isoWhiskerLeft (Cartesian.elements _) (sourceIso G Γ)
  let t := targetIso G Γ
  let r := raisedRestriction G Γ
  let a := Functor.isoWhiskerLeft (Cartesian.elements _) (Presheaf.Raising.iso (Presheaf.GroupNerve.autIso e Γ))
  let b := Cartesian.Raising.iso (Cartesian.GroupNerve.autIso e (Cartesian.restrict Γ))
  change (s.hom ≫ a.hom ≫ s.inv) ≫ (s.hom ≫ r.hom ≫ t.inv) =
    (s.hom ≫ r.hom ≫ t.inv) ≫ (t.hom ≫ b.hom ≫ t.inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h : a.hom ≫ r.hom = r.hom ≫ b.hom := by
    ext x z
    rfl
  rw [← Category.assoc a.hom, h, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem relative_one :
    Functor.whiskerLeft (Cartesian.endpointSub _ true).mapElements (relativeIso G Γ e E).hom =
      (endpointOne G Γ e E).hom := by
  change Functor.whiskerLeft (Cartesian.elements _)
    (Functor.whiskerLeft (Presheaf.endpointSub _ true).mapElements
      (NativeIsoLine.unglue (sourceCode G Γ) (sourceCode G Γ) (sourceAut G Γ e) E)) ≫
        (carrierIso G Γ).hom = _
  rw [NativeIsoLine.unglue, Presheaf.SmallUniverse.NativeUnivalence.unglue_one]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem relative_zero :
    Functor.whiskerLeft (Cartesian.endpointSub _ false).mapElements (relativeIso G Γ e E).hom =
      (endpointZero G Γ e E).hom ≫ (targetAut G Γ e).hom := by
  change Functor.whiskerLeft (Cartesian.elements _)
    (Functor.whiskerLeft (Presheaf.endpointSub _ false).mapElements
      (NativeIsoLine.unglue (sourceCode G Γ) (sourceCode G Γ) (sourceAut G Γ e) E)) ≫
        (carrierIso G Γ).hom = _
  have h := Presheaf.SmallUniverse.NativeUnivalence.unglue_zero (sourceCode G Γ) (sourceCode G Γ) (sourceAut G Γ e).hom E
  have h' := congrArg (fun f => Functor.whiskerLeft (Cartesian.elements _) f ≫ (carrierIso G Γ).hom) h
  change _ = _ at h'
  calc
    _ = Functor.whiskerLeft (Cartesian.elements _)
        (eqToHom (Presheaf.SmallUniverse.NativeUnivalence.decode_zero (sourcePath G Γ e E)) ≫ (sourceAut G Γ e).hom) ≫ (carrierIso G Γ).hom := h'
    _ = (endpointZero G Γ e E).hom ≫ (targetAut G Γ e).hom := by
      rw [Functor.whiskerLeft_comp, Category.assoc, aut_conjugate]
      change _ = (Functor.whiskerLeft (Cartesian.elements _)
        (eqToHom (Presheaf.SmallUniverse.NativeUnivalence.decode_zero (sourcePath G Γ e E))) ≫
        (carrierIso G Γ).hom) ≫ (targetAut G Γ e).hom
      exact (Category.assoc _ _ _).symm
end Examples.RestrictedGroupNerveComparison

namespace Examples.RestrictedGroupNerveComparison.TransportObservation
open CategoryTheory SquareKit.Cubical.Cartesian
open StructureIdentity.Coherence
universe u
variable {Ξ : Context.{u+1}} {A : Family (total (interval Ξ))} {B : Family Ξ}
noncomputable def observation (e : A ≅ reindex B (projection (interval Ξ)))
    (F : Filling A) (hF : F.Lawful) :
    MapPath (Functor.whiskerLeft (endpointSub Ξ false).mapElements e.hom)
      (IntervalTransport.map F (endpoint Ξ false) (endpoint Ξ true) ≫
        Functor.whiskerLeft (endpointSub Ξ true).mapElements e.hom) := by
  let A₀ := reindex A (endpointSub Ξ false)
  let π := projection A₀
  let z := IntervalTransport.line F (endpoint Ξ false) π (generic A₀)
  let v := Term.map (Functor.whiskerLeft (intervalSub π).mapElements e.hom) z
  apply EquivalencePaths.mapPath
  apply pathLam v
  · apply Term.ext
    intro x
    exact congrArg (fun a => e.hom.app ((endpointSub Ξ false).mapElements.obj (π.mapElements.obj x)) a)
      (congrArg (fun t => t.val x) (IntervalTransport.line_source F hF (endpoint Ξ false) π (generic A₀)))
  · rfl
end Examples.RestrictedGroupNerveComparison.TransportObservation

namespace Examples.RestrictedGroupNerveComparison
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
variable (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom)
noncomputable def endpointCode (b : Bool) := Cartesian.endpointSub _ b ≫ (admittedLine G Γ e E).code
noncomputable def classifiedPath : Cartesian.Term (Cartesian.SmallUniverse.NativeUnivalence.paths
    (endpointCode G Γ e E false) (endpointCode G Γ e E true)) := (admittedLine G Γ e E).codePath
noncomputable def endpointIso (b : Bool) :
    Cartesian.SmallUniverse.liftedDecode (endpointCode G Γ e E b) ≅
      Cartesian.SmallUniverse.liftedDecode (targetCode G Γ) := by
  cases b
  · exact Functor.isoWhiskerLeft (Cartesian.endpointSub _ false).mapElements (admittedLine G Γ e E).decoding ≪≫ endpointZero G Γ e E
  · exact Functor.isoWhiskerLeft (Cartesian.endpointSub _ true).mapElements (admittedLine G Γ e E).decoding ≪≫ endpointOne G Γ e E
noncomputable def decodedPresentation := (admittedLine G Γ e E).decoding ≪≫ relativeIso G Γ e E
set_option backward.isDefEq.respectTransparency false in
theorem decoded_one :
    Functor.whiskerLeft (Cartesian.endpointSub _ true).mapElements (decodedPresentation G Γ e E).hom =
      (endpointIso G Γ e E true).hom := by
  change Functor.whiskerLeft (Cartesian.endpointSub _ true).mapElements (admittedLine G Γ e E).decoding.hom ≫
    Functor.whiskerLeft (Cartesian.endpointSub _ true).mapElements (relativeIso G Γ e E).hom = _
  rw [relative_one]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem decoded_zero :
    Functor.whiskerLeft (Cartesian.endpointSub _ false).mapElements (decodedPresentation G Γ e E).hom =
      (endpointIso G Γ e E false).hom ≫ (targetAut G Γ e).hom := by
  change Functor.whiskerLeft (Cartesian.endpointSub _ false).mapElements (admittedLine G Γ e E).decoding.hom ≫
    Functor.whiskerLeft (Cartesian.endpointSub _ false).mapElements (relativeIso G Γ e E).hom = _
  rw [relative_zero]
  exact (Category.assoc _ _ _).symm

open Cartesian Cartesian.SmallUniverse Cartesian.SmallUniverse.NativeUnivalence
open Cartesian.StructureIdentity.Coherence
noncomputable def classifiedTransport :
    MapPath ((endpointIso G Γ e E false).hom ≫ (targetAut G Γ e).hom)
      (pathToMap (classifiedPath G Γ e E) ≫ (endpointIso G Γ e E true).hom) := by
  have H := TransportObservation.observation (decodedPresentation G Γ e E)
    (NativeDecode.filling (admittedLine G Γ e E).code) (NativeDecode.filling_lawful _)
  have hm := (admittedLine G Γ e E).codePath_transport
  have hl := decoded_zero G Γ e E
  have hr : IntervalTransport.map (NativeDecode.filling (admittedLine G Γ e E).code)
      (endpoint _ false) (endpoint _ true) ≫
        Functor.whiskerLeft (endpointSub _ true).mapElements (decodedPresentation G Γ e E).hom =
      pathToMap (classifiedPath G Γ e E) ≫ (endpointIso G Γ e E true).hom := by
    rw [decoded_one]
    exact congrArg (fun f => f ≫ (endpointIso G Γ e E true).hom) hm.symm
  exact cast (congrArg₂ (fun f g => ↥(MapPath f g)) hl hr) H
def conjugateMapPath {Ξ : Context.{1}} {A B C : Family Ξ}
    (k : A ≅ C) (l : B ≅ C) (f : C ⟶ C) (g : A ⟶ B)
    (p : MapPath (k.hom ≫ f) (g ≫ l.hom)) : MapPath f ((k.inv ≫ g) ≫ l.hom) := by
  have H := MapPath.precompose p k.inv
  have h₀ : k.inv ≫ (k.hom ≫ f) = f := Iso.inv_hom_id_assoc _ _
  have h₁ : k.inv ≫ (g ≫ l.hom) = (k.inv ≫ g) ≫ l.hom := (Category.assoc _ _ _).symm
  exact cast (congrArg₂ (fun f g => ↥(MapPath f g)) h₀ h₁) H
noncomputable def conjugatedTransport :=
  conjugateMapPath (endpointIso G Γ e E false) (endpointIso G Γ e E true)
    (targetAut G Γ e).hom (pathToMap (classifiedPath G Γ e E)) (classifiedTransport G Γ e E)
end Examples.RestrictedGroupNerveComparison

namespace Examples.RestrictedGroupNerveComparison.EndpointHomotopy
open CategoryTheory SquareKit.Cubical.Cartesian SmallUniverse NativeUnivalence
open StructureIdentity.Coherence
open Examples.RestrictedIntegerComparison.EndpointAdjustment
universe u
variable {Ξ : Context.{u+1}}
noncomputable def rev {a b : Ξ ⟶ smallFamilyCodes.{u}}
    {f g : liftedDecode a ⟶ liftedDecode b} (H : MapPath f g) : MapPath g f :=
  homogeneousReverse (mapsFilling (NativeDecode.filling a) (NativeDecode.filling_lawful a)
    (NativeDecode.filling b))
    (mapsFilling_lawful (NativeDecode.filling a) (NativeDecode.filling_lawful a)
      (NativeDecode.filling b) (NativeDecode.filling_lawful b)) H
noncomputable def trans {a b : Ξ ⟶ smallFamilyCodes.{u}}
    {f g h : liftedDecode a ⟶ liftedDecode b} (H : MapPath f g) (K : MapPath g h) : MapPath f h :=
  MapPath.trans H K (NativeDecode.filling a) (NativeDecode.filling_lawful a)
    (NativeDecode.filling b) (NativeDecode.filling_lawful b)


set_option backward.isDefEq.respectTransparency false in
noncomputable def reversedTransport {a b : Ξ ⟶ smallFamilyCodes.{u}}
    (e : liftedDecode a ≅ liftedDecode b) (p : Term (paths a b))
    (U : MapPath e.hom (pathToMap p)) :
    MapPath (pathToMap (homogeneousReverse (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ) p)) e.inv := by
  have V := MapPath.precompose U (pathToMap (homogeneousReverse (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ) p))
  have R := Coded.reverseMapRight (a := a) (b := b) (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ) p
  have C := trans (a := b) (b := b) V R
  have D := MapPath.whisker C (𝟙 _) e.inv
  have h₀ : (𝟙 _) ≫ (pathToMap (homogeneousReverse (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ) p) ≫ e.hom) ≫ e.inv = pathToMap (homogeneousReverse (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ) p) := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  have h₁ : (𝟙 _) ≫ (𝟙 _) ≫ e.inv = e.inv := by simp only [Category.id_comp]
  exact cast (congrArg₂ (fun f g => ↥(MapPath f g)) h₀ h₁) D

def postcompose {A B C : Family Ξ} {f g : A ⟶ B} (H : MapPath f g) (r : B ⟶ C) :
    MapPath (f ≫ r) (g ≫ r) := MapPath.whisker H (𝟙 A) r

noncomputable def adjustedTransport {a b c : Ξ ⟶ smallFamilyCodes.{u}}
    (e : liftedDecode a ≅ liftedDecode c) (d : liftedDecode b ≅ liftedDecode c)
    (p : Term (paths a c)) (r : Term (paths b c))
    (U : MapPath e.hom (pathToMap p)) (V : MapPath d.hom (pathToMap r))
    (q : Term (paths a b)) :
    MapPath (pathToMap (a := c) (b := c) (homogeneousConcat (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ)
      (homogeneousConcat (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ)
        (homogeneousReverse (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ) p) q) r))
      ((e.inv ≫ pathToMap q) ≫ d.hom) := by
  have H₁ := Coded.concatMapPath c a b (homogeneousReverse (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ) p) q
  have H₂ := postcompose (reversedTransport (a := a) (b := c) e p U) (pathToMap q)
  have H₃ := trans (a := c) (b := b) H₁ H₂
  have H₄ := rev (a := b) (b := c) V
  have H₅ := MapPath.horizontal H₃ H₄ (NativeDecode.filling c) (NativeDecode.filling_lawful c)
    (NativeDecode.filling c) (NativeDecode.filling_lawful c)
  have result := trans (a := c) (b := c)
    (Coded.concatMapPath c b c (homogeneousConcat (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ)
      (homogeneousReverse (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ) p) q) r) H₅
  exact result
noncomputable def selectedComparisonOfPaths {a b c : Ξ ⟶ smallFamilyCodes.{u}}
    (e : liftedDecode a ≅ liftedDecode c) (d : liftedDecode b ≅ liftedDecode c)
    (p : Term (paths a c)) (r : Term (paths b c))
    (U : MapPath e.hom (pathToMap p)) (V : MapPath d.hom (pathToMap r))
    (q : Term (paths a b)) (f : liftedDecode c ⟶ liftedDecode c) (E : HomotopyEquivalence f)
    (H : MapPath f ((e.inv ≫ pathToMap q) ≫ d.hom)) :=
  uaOfTransportHomotopy c c f E
    (homogeneousConcat (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ)
      (homogeneousConcat (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ)
        (homogeneousReverse (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ) p) q) r)
    (MapPath.pointwise (trans (a := c) (b := c) H
      (rev (a := c) (b := c) (adjustedTransport e d p r U V q))))
noncomputable def selectedComparison {a b c : Ξ ⟶ smallFamilyCodes.{u}}
    (e : liftedDecode a ≅ liftedDecode c) (d : liftedDecode b ≅ liftedDecode c)
    (q : Term (paths a b)) (f : liftedDecode c ⟶ liftedDecode c) (E : HomotopyEquivalence f)
    (H : MapPath f ((e.inv ≫ pathToMap q) ≫ d.hom)) :=
  selectedComparisonOfPaths e d
    (ua a c e.hom (isoWitness e)) (ua b c d.hom (isoWitness d))
    (Coded.uaMapPath a c e.hom (isoWitness e)) (Coded.uaMapPath b c d.hom (isoWitness d))
    q f E H
end Examples.RestrictedGroupNerveComparison.EndpointHomotopy

namespace Examples.RestrictedGroupNerveComparison
open CategoryTheory SquareKit.Cubical
open Cartesian Cartesian.SmallUniverse Cartesian.SmallUniverse.NativeUnivalence
open Cartesian.StructureIdentity.Coherence
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
variable (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom)
noncomputable def wholeComparison (D : HomotopyEquivalence (targetAut G Γ e).hom) :=
  EndpointHomotopy.selectedComparison
    (endpointIso G Γ e E false) (endpointIso G Γ e E true)
    (classifiedPath G Γ e E) (targetAut G Γ e).hom D (conjugatedTransport G Γ e E)
noncomputable def transportedWitness :=
  (Examples.RestrictedIntegerComparison.toNative (restrictEquivalence E)).conjugateIso
    (carrierIso G Γ).symm (carrierIso G Γ)
set_option backward.isDefEq.respectTransparency false in
theorem transported_map :
    (carrierIso G Γ).inv ≫ restrictFamilyMap (sourceAut G Γ e).hom ≫ (carrierIso G Γ).hom =
      (targetAut G Γ e).hom := by
  exact (congrArg (fun f => (carrierIso G Γ).inv ≫ f) (aut_conjugate G Γ e)).trans
    (Iso.inv_hom_id_assoc _ _)
noncomputable def alignedWitness : HomotopyEquivalence (targetAut G Γ e).hom :=
  transported_map G Γ e ▸ transportedWitness G Γ e E
noncomputable def suppliedWitnessComparison := wholeComparison G Γ e E (alignedWitness G Γ e E)
end Examples.RestrictedGroupNerveComparison

namespace Examples.RestrictedGroupNerveComparison.IntegerLoops
open CategoryTheory SquareKit.Cubical Cartesian
abbrev G := Multiplicative Int
def negation : G ≃* G where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv

def edge (n : Int) : GroupSystem G (Fin 1 → Bool) :=
  (GroupNerve.loop (Multiplicative.ofAdd n)).reindex (fun v => v 0)

theorem edge_label (n : Int) : (edge n).arrow (fun _ => false) (fun _ => true) = Multiplicative.ofAdd n :=
  GroupNerve.loop_arrow _

theorem edges_distinct : edge 1 ≠ edge (-1) := by
  intro h
  have h' := congrArg (fun T => Multiplicative.toAdd (T.arrow (fun _ => false) (fun _ => true))) h
  simp only [edge_label] at h'
  contradiction

theorem negation_edge (n : Int) : GroupSystem.map negation.toMonoidHom (edge n) = edge (-n) := by
  ext v w
  simp only [GroupSystem.map, edge, GroupSystem.reindex, GroupNerve.loop, GroupSystem.ofPotential]
  cases hv : v 0 <;> cases hw : w 0 <;> simp_all [negation]

def cube : GroupNerve.point.{0}.Elements :=
  GroupNerve.point.elementsMk (.op (⟨1⟩ : Cartesian.Cube)) PUnit.unit

theorem automorphism_observation :
    (GroupNerve.autIso negation GroupNerve.point).hom.app cube (edge 1) = edge (-1) :=
  negation_edge 1

theorem automorphism_nonidentity :
    (GroupNerve.autIso negation GroupNerve.point).hom ≠ 𝟙 (GroupNerve.family G GroupNerve.point) := by
  intro h
  have hh := congrArg (fun f => f.app cube (edge 1)) h
  exact edges_distinct (automorphism_observation.symm.trans hh).symm
end Examples.RestrictedGroupNerveComparison.IntegerLoops

namespace Examples.RestrictedGroupNerveComparison.Pointed
open CategoryTheory SquareKit.Cubical
universe u
abbrev endpointChangeIso {Ξ : Cartesian.Context.{u}} {A : Cartesian.Family Ξ}
    {a b c d : Cartesian.Term A} (h : a = c) (k : b = d) :=
  Cartesian.PathMapCoherence.endpointIso h k

variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
def sourceUnit : Presheaf.Term (Presheaf.GroupNerve.family G Γ) where
  val _ := Cartesian.GroupSystem.ofPotential (fun _ => 1)
  property _ := rfl
def targetUnit : Cartesian.Term (Cartesian.GroupNerve.family G (Cartesian.restrict Γ)) where
  val _ := Cartesian.GroupSystem.ofPotential (fun _ => 1)
  property _ := rfl
noncomputable def sourcePoint := Presheaf.Term.map (sourceIso G Γ).inv
  (Presheaf.Raising.raiseTerm (sourceUnit G Γ))
noncomputable def targetPoint := Cartesian.Term.map (targetIso G Γ).inv
  (Cartesian.Raising.raiseTerm (targetUnit G Γ))
set_option backward.isDefEq.respectTransparency false in
theorem point_comparison :
    Cartesian.Term.map (carrierIso G Γ).hom (Cartesian.restrictTerm (sourcePoint G Γ)) = targetPoint G Γ := by
  apply Cartesian.Term.ext
  intro x
  change (targetIso G Γ).inv.app x
    ((sourceIso G Γ).hom.app ((Cartesian.elements _).obj x)
      ((sourceIso G Γ).inv.app ((Cartesian.elements _).obj x) _)) = _
  rw [Iso.inv_hom_id_app_apply]
  rfl
variable (e : G ≃* G)
theorem source_aut_point : Presheaf.Term.map (sourceAut G Γ e).hom (sourcePoint G Γ) = sourcePoint G Γ := by
  apply Presheaf.Term.ext
  intro x
  change (sourceIso G Γ).inv.app x
    (ULift.up (Cartesian.GroupSystem.map e.toMonoidHom
      (((sourceIso G Γ).hom.app x ((sourceIso G Γ).inv.app x _)).down))) = _
  rw [Iso.inv_hom_id_app_apply]
  congr 2
  apply Cartesian.GroupSystem.ext
  funext v w
  change e (1⁻¹ * 1) = 1⁻¹ * 1
  simpa only [inv_one, one_mul] using e.map_one

theorem target_aut_point : Cartesian.Term.map (targetAut G Γ e).hom (targetPoint G Γ) = targetPoint G Γ := by
  apply Cartesian.Term.ext
  intro x
  change (targetIso G Γ).inv.app x
    (ULift.up (Cartesian.GroupSystem.map e.toMonoidHom
      (((targetIso G Γ).hom.app x ((targetIso G Γ).inv.app x _)).down))) = _
  rw [Iso.inv_hom_id_app_apply]
  congr 2
  apply Cartesian.GroupSystem.ext
  funext v w
  change e (1⁻¹ * 1) = 1⁻¹ * 1
  simpa only [inv_one, one_mul] using e.map_one

noncomputable def sourcePreservation := Presheaf.StructureIdentity.Native.preserves (.carrier : SquareKit.StructureIdentity.Description.{0})
  (sourceAut G Γ e).hom (sourceAut G Γ e).inv (sourcePoint G Γ) (sourcePoint G Γ)
noncomputable def targetPreservation := Cartesian.StructureIdentity.Native.preserves (.carrier : SquareKit.StructureIdentity.Description.{0})
  (targetAut G Γ e).hom (targetAut G Γ e).inv (targetPoint G Γ) (targetPoint G Γ)
set_option backward.isDefEq.respectTransparency false in
theorem mapped_source_point :
    Cartesian.Term.map (carrierIso G Γ).hom (Cartesian.restrictTerm
      (Presheaf.Term.map (sourceAut G Γ e).hom (sourcePoint G Γ))) =
    Cartesian.Term.map (targetAut G Γ e).hom (targetPoint G Γ) := by
  rw [source_aut_point, target_aut_point]
  exact point_comparison G Γ
noncomputable def preservationIso : Cartesian.restrictFamily (sourcePreservation G Γ e) ≅ targetPreservation G Γ e :=
  Cartesian.homogeneousIso _ _ _ ≪≫
    Cartesian.homogeneousIsoMap (carrierIso G Γ) _ _ ≪≫
    endpointChangeIso (mapped_source_point G Γ e) (point_comparison G Γ)

end Examples.RestrictedGroupNerveComparison.Pointed

namespace Examples.RestrictedGroupNerveComparison.Pointed
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
variable (g : G)
def sourceLoopLine : Presheaf.Term (Presheaf.reindex (Presheaf.GroupNerve.family G Γ)
    (Presheaf.projection (Presheaf.interval Γ))) where
  val x := Cartesian.GroupSystem.ofPotential
    (fun v => if Cartesian.dmVertices x.val.2.down v 0 then g else 1)
  property {x y} f := by
    have hi : Cube.comp f.hom.unop x.val.2.down = y.val.2.down := by
      have h := (Sigma.mk.inj f.map_val).2
      exact congrArg ULift.down (eq_of_heq h)
    have hd (v : Cartesian.Vertex y.obj.unop.dimension) :
        Cartesian.dmVertices x.val.2.down (Cartesian.dmVertices f.hom.unop v) 0 =
          Cartesian.dmVertices y.val.2.down v 0 := by
      exact (congrArg (fun z => z 0) (Cartesian.dmVertices_comp f.hom.unop x.val.2.down v)).symm.trans
        (congrArg (fun z => Cartesian.dmVertices z v 0) hi)
    apply Cartesian.GroupSystem.ext
    funext v w
    change (if Cartesian.dmVertices x.val.2.down (Cartesian.dmVertices f.hom.unop v) 0 then g else 1)⁻¹ *
      (if Cartesian.dmVertices x.val.2.down (Cartesian.dmVertices f.hom.unop w) 0 then g else 1) = _
    rw [hd v, hd w]
    rfl

def targetLoopLine : Cartesian.Term (Cartesian.reindex (Cartesian.GroupNerve.family G (Cartesian.restrict Γ))
    (Cartesian.projection (Cartesian.interval (Cartesian.restrict Γ)))) where
  val x := Cartesian.GroupSystem.ofPotential (fun v => if (x.val.2.down 0).eval v then g else 1)
  property {x y} f := by
    have hi : Cartesian.Cube.comp f.hom.unop x.val.2.down = y.val.2.down := by
      have h := (Sigma.mk.inj f.map_val).2
      exact congrArg ULift.down (eq_of_heq h)
    have hd (v : Cartesian.Vertex y.obj.unop.dimension) :
        (x.val.2.down 0).eval (Cartesian.Cube.vertices f.hom.unop v) = (y.val.2.down 0).eval v :=
      (Cartesian.Dim.eval_subst f.hom.unop (x.val.2.down 0) v).symm.trans
        (congrArg (fun z => (z 0).eval v) hi)
    apply Cartesian.GroupSystem.ext
    funext v w
    change (if (x.val.2.down 0).eval (Cartesian.Cube.vertices f.hom.unop v) then g else 1)⁻¹ *
      (if (x.val.2.down 0).eval (Cartesian.Cube.vertices f.hom.unop w) then g else 1) = _
    rw [hd v, hd w]
    rfl

theorem sourceLoopLine_endpoint (b : Bool) :
    Presheaf.Term.reindex (sourceLoopLine G Γ g) (Presheaf.endpointSub Γ b) = sourceUnit G Γ := by
  apply Presheaf.Term.ext
  intro x
  apply Cartesian.GroupSystem.ext
  funext v w
  cases b
  · change (1 : G)⁻¹ * 1 = 1⁻¹ * 1
    rfl
  · change g⁻¹ * g = (1 : G)⁻¹ * 1
    simp only [inv_mul_cancel, inv_one, mul_one]

theorem targetLoopLine_endpoint (b : Bool) :
    Cartesian.Term.reindex (targetLoopLine G Γ g) (Cartesian.endpointSub (Cartesian.restrict Γ) b) = targetUnit G Γ := by
  apply Cartesian.Term.ext
  intro x
  apply Cartesian.GroupSystem.ext
  funext v w
  cases b
  · change (1 : G)⁻¹ * 1 = 1⁻¹ * 1
    rfl
  · change g⁻¹ * g = (1 : G)⁻¹ * 1
    simp only [inv_mul_cancel, inv_one, mul_one]

def sourceLoop := Presheaf.pathLam (sourceLoopLine G Γ g)
  (sourceLoopLine_endpoint G Γ g false) (sourceLoopLine_endpoint G Γ g true)
def targetLoop := Cartesian.pathLam (targetLoopLine G Γ g)
  (targetLoopLine_endpoint G Γ g false) (targetLoopLine_endpoint G Γ g true)

theorem raw_loop_comparison :
    Cartesian.Term.map (Cartesian.homogeneousIsoMap (Presheaf.GroupNerve.restrictionIso G Γ)
      (Cartesian.restrictTerm (sourceUnit G Γ)) (Cartesian.restrictTerm (sourceUnit G Γ))).hom
      (Cartesian.homogeneousTerm (sourceLoop G Γ g)) = targetLoop G Γ g := by
  apply Cartesian.Term.ext
  intro x
  apply Subtype.ext
  apply Cartesian.PiElement.ext
  intro y f r
  apply Cartesian.GroupSystem.ext
  funext v w
  change (if Cartesian.dmVertices (Cartesian.inclusion.map r.down) v (0 : Fin 1) then g else 1)⁻¹ *
    (if Cartesian.dmVertices (Cartesian.inclusion.map r.down) w (0 : Fin 1) then g else 1) = _
  exact congrArg₂ (fun a b : Bool => (if a then g else 1)⁻¹ * (if b then g else 1))
    (congrArg (fun z => z (0 : Fin 1)) (Cartesian.dmVertices_inclusion r.down v))
    (congrArg (fun z => z (0 : Fin 1)) (Cartesian.dmVertices_inclusion r.down w))
noncomputable def sourcePointLoop := Presheaf.homogeneousPathMap (sourceIso G Γ).inv
  (Presheaf.Raising.raisePath (sourceLoop G Γ g))
noncomputable def targetPointLoop := Cartesian.homogeneousPathMap (targetIso G Γ).inv
  (Cartesian.Raising.raisePath (targetLoop G Γ g))
variable (e : G ≃* G)
noncomputable def sourcePreservationTerm (g : G) : Presheaf.Term (sourcePreservation G Γ e) :=
  Presheaf.pathLam (Presheaf.pathApp (sourcePointLoop G Γ g))
    ((Presheaf.pathApp_zero (sourcePointLoop G Γ g)).trans (source_aut_point G Γ e).symm)
    (Presheaf.pathApp_one (sourcePointLoop G Γ g))
noncomputable def targetPreservationTerm (g : G) : Cartesian.Term (targetPreservation G Γ e) :=
  Cartesian.pathLam (Cartesian.pathApp (targetPointLoop G Γ g))
    ((Cartesian.pathApp_zero (targetPointLoop G Γ g)).trans (target_aut_point G Γ e).symm)
    (Cartesian.pathApp_one (targetPointLoop G Γ g))

set_option backward.isDefEq.respectTransparency false in
theorem preservation_term_comparison (g : G) :
    Cartesian.Term.map (preservationIso G Γ e).hom
      (Cartesian.restrictTerm (sourcePreservationTerm G Γ e g)) =
        targetPreservationTerm G Γ e g := by
  apply Cartesian.Term.ext
  intro x
  apply Subtype.ext
  apply Cartesian.PiElement.ext
  intro y f r
  change (targetIso G Γ).inv.app y
    ((sourceIso G Γ).hom.app ((Cartesian.elements _).obj y)
      ((sourceIso G Γ).inv.app ((Cartesian.elements _).obj y) _)) = _
  rw [Iso.inv_hom_id_app_apply]
  congr 2
  apply ULift.ext
  apply Cartesian.GroupSystem.ext
  funext v w
  exact congrArg₂ (fun a b : Bool => (if a then g else 1)⁻¹ * (if b then g else 1))
    (congrArg (fun z => z (0 : Fin 1)) (Cartesian.dmVertices_inclusion r.down v))
    (congrArg (fun z => z (0 : Fin 1)) (Cartesian.dmVertices_inclusion r.down w))
end Examples.RestrictedGroupNerveComparison.Pointed

namespace Examples.RestrictedGroupNerveComparison
open CategoryTheory SquareKit.Cubical
open Cartesian Cartesian.SmallUniverse Cartesian.SmallUniverse.NativeUnivalence
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
variable (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom)
noncomputable def fullWitnessComparison (D : HomotopyEquivalence (targetAut G Γ e).hom) :=
  EquivalencePaths.sameMapWitnessPath (targetAut G Γ e).hom
    (NativeDecode.filling (targetCode G Γ)) (NativeDecode.filling_lawful (targetCode G Γ))
    (NativeDecode.filling (targetCode G Γ)) (NativeDecode.filling_lawful (targetCode G Γ))
    (alignedWitness G Γ e E) D
end Examples.RestrictedGroupNerveComparison

namespace Examples.RestrictedGroupNerveComparison.Pointed.GenericField
open CategoryTheory SquareKit.Cubical.Presheaf
open StructureIdentity.Native
universe u
variable {Ξ : Context.{u+1}} (a b : Ξ ⟶ smallFamilyCodes.{u})
variable (s : Term (SmallUniverse.liftedDecode a)) (t : Term (SmallUniverse.liftedDecode b))
noncomputable def carrierPath
    (p : Term (homogeneousPath (objects .carrier Ξ) (objectOf .carrier a s) (objectOf .carrier b t))) :
    Term (SmallUniverse.NativeUnivalence.paths a b) :=
  Term.map (HomotopyLevels.pathMap (SIP.Exchange.first (SIP.objectFields (.carrier : SquareKit.StructureIdentity.Description.{u})))
    (objectOf .carrier a s) (objectOf .carrier b t)) p
noncomputable def pointAlong
    (p : Term (homogeneousPath (objects .carrier Ξ) (objectOf .carrier a s) (objectOf .carrier b t))) :
    Term (SmallUniverse.liftedDecode (SmallUniverse.codeOfPath (carrierPath a b s t p))) :=
  sigmaSnd (Term.map (objectsReindexIso .carrier (projection (interval Ξ))).hom (pathApp p))

theorem carrier_record (q : Term (equivalences .carrier s t)) :
    carrierPath a b s t (Term.map (StructuredIdentity.UaComparison.explicitMap .carrier a s b t) q) =
    SmallUniverse.NativeUnivalence.ua a b
      ((EquivalenceFamilies.equivSections _ _).symm (sigmaFst q)).1
      ((EquivalenceFamilies.equivSections _ _).symm (sigmaFst q)).2 :=
  StructuredIdentity.UaComparison.explicitMap_carrier_ua .carrier a s b t q

section TransportPoint
variable (p : Term (homogeneousPath (objects .carrier Ξ) (objectOf .carrier a s) (objectOf .carrier b t)))
variable (q : Term (SmallUniverse.NativeUnivalence.paths a b)) (h : carrierPath a b s t p = q)
noncomputable def transportPoint : Term (SmallUniverse.liftedDecode (SmallUniverse.codeOfPath q)) :=
  Term.convert (congrArg (fun r => SmallUniverse.liftedDecode (SmallUniverse.codeOfPath r)) h) (pointAlong a b s t p)
theorem transportPoint_zero_heq (x : Ξ.Elements) :
    HEq ((transportPoint a b s t p q h).val ((endpointSub Ξ false).mapElements.obj x)) (s.val x) := by
  have hp := (Sigma.mk.inj (congrArg (fun z => z.val x) (pathApp_zero p))).2
  exact (Term.convert_val_heq (congrArg (fun r => SmallUniverse.liftedDecode (SmallUniverse.codeOfPath r)) h)
    (pointAlong a b s t p) ((endpointSub Ξ false).mapElements.obj x)).trans hp
theorem transportPoint_one_heq (x : Ξ.Elements) :
    HEq ((transportPoint a b s t p q h).val ((endpointSub Ξ true).mapElements.obj x)) (t.val x) := by
  have hp := (Sigma.mk.inj (congrArg (fun z => z.val x) (pathApp_one p))).2
  exact (Term.convert_val_heq (congrArg (fun r => SmallUniverse.liftedDecode (SmallUniverse.codeOfPath r)) h)
    (pointAlong a b s t p) ((endpointSub Ξ true).mapElements.obj x)).trans hp
theorem eqToHom_val_heq {A B : Family Ξ} (h : A = B) (x : Ξ.Elements) (z : A.obj x) :
    HEq ((eqToHom h).app x z) z := by
  cases h
  rfl
theorem transportPoint_zero :
    Term.map (eqToHom (SmallUniverse.NativeUnivalence.decode_zero q))
      (Term.reindex (transportPoint a b s t p q h) (endpointSub Ξ false)) = s := by
  apply Term.ext
  intro x
  exact eq_of_heq ((eqToHom_val_heq _ _ _).trans (transportPoint_zero_heq a b s t p q h x))
theorem transportPoint_one :
    Term.map (eqToHom (SmallUniverse.NativeUnivalence.decode_one q))
      (Term.reindex (transportPoint a b s t p q h) (endpointSub Ξ true)) = t := by
  apply Term.ext
  intro x
  exact eq_of_heq ((eqToHom_val_heq _ _ _).trans (transportPoint_one_heq a b s t p q h x))
end TransportPoint

section SuppliedPoint
variable (q : Term (equivalences .carrier s t))
variable (R : Σ f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode b, HomotopyEquivalence f)
variable (hR : (EquivalenceFamilies.equivSections _ _).symm (sigmaFst q) = R)
noncomputable def suppliedPoint :=
  let h := (carrier_record a b s t q).trans
    (congrArg (fun R : Σ f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode b, HomotopyEquivalence f =>
      SmallUniverse.NativeUnivalence.ua a b R.1 R.2) hR)
  transportPoint a b s t (Term.map (StructuredIdentity.UaComparison.explicitMap .carrier a s b t) q)
    (SmallUniverse.NativeUnivalence.ua a b R.1 R.2) h
theorem suppliedPoint_zero :
    Term.map (eqToHom (SmallUniverse.NativeUnivalence.decode_zero (SmallUniverse.NativeUnivalence.ua a b R.1 R.2)))
      (Term.reindex (suppliedPoint a b s t q R hR) (endpointSub Ξ false)) = s :=
by
  have hc := (carrier_record a b s t q).trans
    (congrArg (fun R : Σ f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode b, HomotopyEquivalence f =>
      SmallUniverse.NativeUnivalence.ua a b R.1 R.2) hR)
  exact transportPoint_zero a b s t (Term.map (StructuredIdentity.UaComparison.explicitMap .carrier a s b t) q)
    (SmallUniverse.NativeUnivalence.ua a b R.1 R.2) hc
theorem suppliedPoint_one :
    Term.map (eqToHom (SmallUniverse.NativeUnivalence.decode_one (SmallUniverse.NativeUnivalence.ua a b R.1 R.2)))
      (Term.reindex (suppliedPoint a b s t q R hR) (endpointSub Ξ true)) = t :=
by
  have hc := (carrier_record a b s t q).trans
    (congrArg (fun R : Σ f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode b, HomotopyEquivalence f =>
      SmallUniverse.NativeUnivalence.ua a b R.1 R.2) hR)
  exact transportPoint_one a b s t (Term.map (StructuredIdentity.UaComparison.explicitMap .carrier a s b t) q)
    (SmallUniverse.NativeUnivalence.ua a b R.1 R.2) hc
end SuppliedPoint

variable (f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode b) (E : HomotopyEquivalence f)
variable (P : Term (preserves .carrier f E.selectedInverse s t))
noncomputable def structured := sigmaIntro (EquivalenceFamilies.equivSections _ _ ⟨f,E⟩)
  (Term.map (suppliedEquivalenceFiberIso .carrier f E s t).inv P)
noncomputable def structuredPath := Term.map
  (StructuredIdentity.UaComparison.explicitMap .carrier a s b t) (structured a b s t f E P)
theorem structured_record : (EquivalenceFamilies.equivSections _ _).symm
    (sigmaFst (structured a b s t f E P)) = ⟨f,E⟩ := by
  simp only [structured, sigmaFst_intro, Equiv.symm_apply_apply]
noncomputable def actualPoint := suppliedPoint a b s t (structured a b s t f E P) ⟨f,E⟩
  (structured_record a b s t f E P)
theorem actualPoint_zero :
    Term.map (eqToHom (SmallUniverse.NativeUnivalence.decode_zero (SmallUniverse.NativeUnivalence.ua a b f E)))
      (Term.reindex (actualPoint a b s t f E P) (endpointSub Ξ false)) = s :=
  suppliedPoint_zero a b s t (structured a b s t f E P) ⟨f,E⟩ (structured_record a b s t f E P)
theorem actualPoint_one :
    Term.map (eqToHom (SmallUniverse.NativeUnivalence.decode_one (SmallUniverse.NativeUnivalence.ua a b f E)))
      (Term.reindex (actualPoint a b s t f E P) (endpointSub Ξ true)) = t :=
  suppliedPoint_one a b s t (structured a b s t f E P) ⟨f,E⟩ (structured_record a b s t f E P)
end Examples.RestrictedGroupNerveComparison.Pointed.GenericField

namespace Examples.RestrictedGroupNerveComparison.Pointed
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
variable (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom)
variable (D : Cartesian.HomotopyEquivalence (targetAut G Γ e).hom)
variable (g : G)
noncomputable def sourceStructured := GenericField.structured
  (sourceCode G Γ) (sourceCode G Γ) (sourcePoint G Γ) (sourcePoint G Γ)
  (sourceAut G Γ e).hom E (sourcePreservationTerm G Γ e g)
noncomputable def targetStructured :
    Cartesian.Term (Cartesian.StructureIdentity.Native.equivalences .carrier (targetPoint G Γ) (targetPoint G Γ)) :=
  Cartesian.sigmaIntro (Cartesian.EquivalenceFamilies.equivSections _ _ ⟨(targetAut G Γ e).hom,D⟩)
    (Cartesian.Term.map (Cartesian.StructureIdentity.Native.suppliedEquivalenceFiberIso .carrier
      (targetAut G Γ e).hom D (targetPoint G Γ) (targetPoint G Γ)).inv (targetPreservationTerm G Γ e g))
noncomputable def sourceStructuredPath := GenericField.structuredPath
  (sourceCode G Γ) (sourceCode G Γ) (sourcePoint G Γ) (sourcePoint G Γ)
  (sourceAut G Γ e).hom E (sourcePreservationTerm G Γ e g)
noncomputable def sourceActualLinePoint := GenericField.actualPoint
  (sourceCode G Γ) (sourceCode G Γ) (sourcePoint G Γ) (sourcePoint G Γ)
  (sourceAut G Γ e).hom E (sourcePreservationTerm G Γ e g)
noncomputable def classifiedLinePoint :=
  Cartesian.Term.map (admittedLine G Γ e E).decoding.inv
    (Cartesian.relativeTerm (sourceActualLinePoint G Γ e E g))
noncomputable def targetStructuredPath :=
  Cartesian.Term.map (Cartesian.StructuredIdentity.UaComparison.explicitMap .carrier
    (targetCode G Γ) (targetPoint G Γ) (targetCode G Γ) (targetPoint G Γ)) (targetStructured G Γ e D g)
noncomputable def sourceLeftRecovery :=
  Presheaf.StructuredIdentity.UaComparison.explicitLeftInverseAt .carrier
    (sourceCode G Γ) (sourcePoint G Γ) (sourceCode G Γ) (sourcePoint G Γ) (sourceStructured G Γ e E g)
noncomputable def sourceRightRecovery :=
  Presheaf.StructuredIdentity.UaComparison.explicitRightInverseAt .carrier
    (sourceCode G Γ) (sourcePoint G Γ) (sourceCode G Γ) (sourcePoint G Γ) (sourceStructuredPath G Γ e E g)
noncomputable def targetLeftRecovery :=
  Cartesian.StructuredIdentity.UaComparison.explicitLeftInverseAt .carrier
    (targetCode G Γ) (targetPoint G Γ) (targetCode G Γ) (targetPoint G Γ) (targetStructured G Γ e D g)
noncomputable def targetRightRecovery :=
  Cartesian.StructuredIdentity.UaComparison.explicitRightInverseAt .carrier
    (targetCode G Γ) (targetPoint G Γ) (targetCode G Γ) (targetPoint G Γ) (targetStructuredPath G Γ e D g)
end Examples.RestrictedGroupNerveComparison.Pointed

namespace Examples.RestrictedGroupNerveComparison.Pointed
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (g : G)
theorem targetLoop_label (x : (Cartesian.restrict Γ).Elements) :
    (((targetLoop G Γ g).val x).val.val (Cartesian.freshBaseHom x)
      ⟨Cartesian.Cube.fresh x.obj.unop⟩).arrow (fun _ => false) (Fin.cases true (fun _ => false)) = g := by
  change (1 : G)⁻¹ * g = g
  simp only [inv_one, one_mul]

set_option backward.isDefEq.respectTransparency false in
theorem targetPointLoop_label (x : (Cartesian.raisedContext (Cartesian.restrict Γ)).Elements) :
    ((targetIso G Γ).hom.app (Cartesian.freshBase x)
      (((targetPointLoop G Γ g).val x).val.val (Cartesian.freshBaseHom x)
        ⟨Cartesian.Cube.fresh x.obj.unop⟩)).down.arrow
          (fun _ => false) (Fin.cases true (fun _ => false)) = g := by
  change ((targetIso G Γ).hom.app (Cartesian.freshBase x)
    ((targetIso G Γ).inv.app (Cartesian.freshBase x) _)).down.arrow _ _ = g
  rw [Iso.inv_hom_id_app_apply]
  change (1 : G)⁻¹ * g = g
  simp only [inv_one, one_mul]
end Examples.RestrictedGroupNerveComparison.Pointed
namespace Examples.RestrictedGroupNerveComparison.IntegerLoops
open CategoryTheory SquareKit.Cubical

def sourceCube : Presheaf.terminal.{0}.Elements :=
  Presheaf.terminal.elementsMk (.op (⟨1⟩ : Cube)) PUnit.unit
def reversal : sourceCube ⟶ sourceCube := Functor.Elements.homMk (Quiver.Hom.op Cube.reversal) rfl

theorem original_reversal_observation (n : Int) :
    ((Presheaf.GroupNerve.family G Presheaf.terminal).map reversal (edge n)).arrow
      (fun _ => false) (fun _ => true) = Multiplicative.ofAdd (-n) := by
  change (Multiplicative.ofAdd n)⁻¹ * 1 = Multiplicative.ofAdd (-n)
  exact mul_one _

theorem preservation_loops_distinct :
    Pointed.targetPointLoop G Presheaf.terminal (Multiplicative.ofAdd 1) ≠
      Pointed.targetPointLoop G Presheaf.terminal (Multiplicative.ofAdd (-1)) := by
  intro h
  let x : (Cartesian.raisedContext (Cartesian.restrict Presheaf.terminal.{0})).Elements :=
    (Cartesian.raisedContext (Cartesian.restrict Presheaf.terminal.{0})).elementsMk (.op ⟨0⟩) ⟨PUnit.unit⟩
  have hh := congrArg (fun p => ((targetIso G Presheaf.terminal).hom.app (Cartesian.freshBase x)
      ((p.val x).val.val (Cartesian.freshBaseHom x) ⟨Cartesian.Cube.fresh x.obj.unop⟩)).down.arrow
        (fun _ => false) (Fin.cases true (fun _ => false))) h
  rw [Pointed.targetPointLoop_label, Pointed.targetPointLoop_label] at hh
  have hi := congrArg Multiplicative.toAdd hh
  contradiction
end Examples.RestrictedGroupNerveComparison.IntegerLoops

namespace Examples.RestrictedGroupNerveComparison.Pointed
open CategoryTheory SquareKit.Cubical
namespace TargetLine
open Cartesian Cartesian.StructureIdentity.Native
universe u
variable {Ξ : Context.{u+1}} (p : total (interval Ξ) ⟶ smallFamilyCodes.{u})
variable (s : Term (SmallUniverse.liftedDecode p))
noncomputable def line := Term.map (objectsReindexIso .carrier (projection (interval Ξ))).inv (objectOf .carrier p s)
noncomputable def path := pathLam (line p s)
  (a₀ := objectOf .carrier (endpointSub Ξ false ≫ p) (Term.reindex s (endpointSub Ξ false)))
  (a₁ := objectOf .carrier (endpointSub Ξ true ≫ p) (Term.reindex s (endpointSub Ξ true))) rfl rfl
end TargetLine
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
variable (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
noncomputable def classifiedEndpointPoint (b : Bool) :=
  Cartesian.Term.reindex (classifiedLinePoint G Γ e E g) (Cartesian.endpointSub _ b)
noncomputable def classifiedStructuredPath :=
  TargetLine.path (admittedLine G Γ e E).code (classifiedLinePoint G Γ e E g)
end Examples.RestrictedGroupNerveComparison.Pointed

namespace Examples.RestrictedGroupNerveComparison.Pointed
open CategoryTheory SquareKit.Cubical
universe u
private theorem decoded_endpoint_roundtrip {Ξ : Cartesian.Context.{u}} {A B : Cartesian.Family (Cartesian.total (Cartesian.interval Ξ))}
    (d : A ≅ B) (s : Cartesian.Term B) (b : Bool) {C : Cartesian.Family Ξ}
    (e : Cartesian.reindex B (Cartesian.endpointSub Ξ b) ≅ C) :
    Cartesian.Term.map ((Functor.isoWhiskerLeft (Cartesian.endpointSub Ξ b).mapElements d ≪≫ e).hom)
      (Cartesian.Term.reindex (Cartesian.Term.map d.inv s) (Cartesian.endpointSub Ξ b)) =
      Cartesian.Term.map e.hom (Cartesian.Term.reindex s (Cartesian.endpointSub Ξ b)) := by
  apply Cartesian.Term.ext
  intro x
  exact congrArg (e.hom.app x) (d.inv_hom_id_app_apply ((Cartesian.endpointSub Ξ b).mapElements.obj x) _)
private theorem restricted_endpoint_zero {Ξ : Presheaf.Context.{u}}
    {A : Presheaf.Family (Presheaf.total (Presheaf.interval Ξ))} {B : Presheaf.Family Ξ}
    (s : Presheaf.Term A) (e : Presheaf.reindex A (Presheaf.endpointSub Ξ false) ≅ B)
    {C : Cartesian.Family (Cartesian.restrict Ξ)} (k : Cartesian.restrictFamily B ≅ C) :
    Cartesian.Term.map ((Functor.isoWhiskerLeft (Cartesian.elements Ξ) e ≪≫ k).hom)
      (Cartesian.Term.reindex (Cartesian.relativeTerm s) (Cartesian.endpointSub _ false)) =
    Cartesian.Term.map k.hom (Cartesian.restrictTerm (Presheaf.Term.map e.hom
      (Presheaf.Term.reindex s (Presheaf.endpointSub Ξ false)))) := rfl
private theorem restricted_endpoint_one {Ξ : Presheaf.Context.{u}}
    {A : Presheaf.Family (Presheaf.total (Presheaf.interval Ξ))} {B : Presheaf.Family Ξ}
    (s : Presheaf.Term A) (e : Presheaf.reindex A (Presheaf.endpointSub Ξ true) ≅ B)
    {C : Cartesian.Family (Cartesian.restrict Ξ)} (k : Cartesian.restrictFamily B ≅ C) :
    Cartesian.Term.map ((Functor.isoWhiskerLeft (Cartesian.elements Ξ) e ≪≫ k).hom)
      (Cartesian.Term.reindex (Cartesian.relativeTerm s) (Cartesian.endpointSub _ true)) =
    Cartesian.Term.map k.hom (Cartesian.restrictTerm (Presheaf.Term.map e.hom
      (Presheaf.Term.reindex s (Presheaf.endpointSub Ξ true)))) := rfl
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
variable (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
set_option backward.isDefEq.respectTransparency false in
theorem classified_point_zero :
    Cartesian.Term.map (endpointIso G Γ e E false).hom (classifiedEndpointPoint G Γ e E g false) =
      targetPoint G Γ := by
  have hc := decoded_endpoint_roundtrip (admittedLine G Γ e E).decoding
    (Cartesian.relativeTerm (sourceActualLinePoint G Γ e E g)) false (endpointZero G Γ e E)
  have hs := GenericField.actualPoint_zero (sourceCode G Γ) (sourceCode G Γ) (sourcePoint G Γ) (sourcePoint G Γ)
    (sourceAut G Γ e).hom E (sourcePreservationTerm G Γ e g)
  have hh := congrArg (fun z => Cartesian.Term.map (carrierIso G Γ).hom (Cartesian.restrictTerm z)) hs
  have hb := restricted_endpoint_zero (sourceActualLinePoint G Γ e E g)
    (eqToIso (Presheaf.SmallUniverse.NativeUnivalence.decode_zero (sourcePath G Γ e E))) (carrierIso G Γ)
  exact hc.trans (hb.trans (hh.trans (point_comparison G Γ)))
set_option backward.isDefEq.respectTransparency false in
theorem classified_point_one :
    Cartesian.Term.map (endpointIso G Γ e E true).hom (classifiedEndpointPoint G Γ e E g true) =
      targetPoint G Γ := by
  have hc := decoded_endpoint_roundtrip (admittedLine G Γ e E).decoding
    (Cartesian.relativeTerm (sourceActualLinePoint G Γ e E g)) true (endpointOne G Γ e E)
  have hs := GenericField.actualPoint_one (sourceCode G Γ) (sourceCode G Γ) (sourcePoint G Γ) (sourcePoint G Γ)
    (sourceAut G Γ e).hom E (sourcePreservationTerm G Γ e g)
  have hh := congrArg (fun z => Cartesian.Term.map (carrierIso G Γ).hom (Cartesian.restrictTerm z)) hs
  have hb := restricted_endpoint_one (sourceActualLinePoint G Γ e E g)
    (eqToIso (Presheaf.SmallUniverse.NativeUnivalence.decode_one (sourcePath G Γ e E))) (carrierIso G Γ)
  exact hc.trans (hb.trans (hh.trans (point_comparison G Γ)))
end Examples.RestrictedGroupNerveComparison.Pointed

namespace Examples.RestrictedGroupNerveComparison.Pointed.Adjustment
open CategoryTheory SquareKit.Cubical.Cartesian
open StructureIdentity.Native
open Examples.RestrictedIntegerComparison.EndpointAdjustment
universe u
variable {Ξ : Context.{u+1}} {a b : Ξ ⟶ smallFamilyCodes.{u}}
noncomputable def isoPointPath (e : SmallUniverse.liftedDecode a ≅ SmallUniverse.liftedDecode b)
    (s : Term (SmallUniverse.liftedDecode a)) (t : Term (SmallUniverse.liftedDecode b))
    (h : Term.map e.hom s = t) :
    Term (homogeneousPath (objects .carrier Ξ) (objectOf .carrier a s) (objectOf .carrier b t)) := by
  let E := isoWitness e
  let P : Term (preserves .carrier e.hom E.selectedInverse s t) :=
    pathLam (pathApp (homogeneousRefl t)) ((pathApp_zero (homogeneousRefl t)).trans h.symm)
      (pathApp_one (homogeneousRefl t))
  let q := sigmaIntro (EquivalenceFamilies.equivSections _ _ ⟨e.hom,E⟩)
    (Term.map (suppliedEquivalenceFiberIso .carrier e.hom E s t).inv P)
  exact Term.map (StructuredIdentity.UaComparison.explicitMap .carrier a s b t) q
noncomputable def adjust {A B C : Term (objects (.carrier : SquareKit.StructureIdentity.Description.{u}) Ξ)}
    (l : Term (homogeneousPath _ A C)) (q : Term (homogeneousPath _ A B))
    (r : Term (homogeneousPath _ B C)) :=
  homogeneousConcat (objectsFilling .carrier Ξ).1 (objectsFilling .carrier Ξ).2
    (homogeneousConcat (objectsFilling .carrier Ξ).1 (objectsFilling .carrier Ξ).2
      (homogeneousReverse (objectsFilling .carrier Ξ).1 (objectsFilling .carrier Ξ).2 l) q) r
end Examples.RestrictedGroupNerveComparison.Pointed.Adjustment

namespace Examples.RestrictedGroupNerveComparison.Pointed
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
variable (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
noncomputable def endpointZeroStructuredPath :=
  Adjustment.isoPointPath (endpointIso G Γ e E false)
    (classifiedEndpointPoint G Γ e E g false) (targetPoint G Γ) (classified_point_zero G Γ e E g)
noncomputable def endpointOneStructuredPath :=
  Adjustment.isoPointPath (endpointIso G Γ e E true)
    (classifiedEndpointPoint G Γ e E g true) (targetPoint G Γ) (classified_point_one G Γ e E g)
noncomputable def adjustedStructuredPath :=
  Adjustment.adjust (endpointZeroStructuredPath G Γ e E g) (classifiedStructuredPath G Γ e E g)
    (endpointOneStructuredPath G Γ e E g)
end Examples.RestrictedGroupNerveComparison.Pointed

namespace Examples.RestrictedGroupNerveComparison.Pointed.Correction
open CategoryTheory SquareKit.Cubical
universe u v
structure Malcev {Ξ : Cartesian.Context.{u}} (B : Cartesian.Family Ξ) where
  op : ∀ x, B.obj x → B.obj x → B.obj x → B.obj x
  natural : ∀ {x y} (f : x ⟶ y) a b c,
    B.map f (op x a b c) = op y (B.map f a) (B.map f b) (B.map f c)
  cancel_right : ∀ x a b, op x a b b = a
  cancel_left : ∀ x a b, op x a a b = b
namespace Malcev
variable {Ξ Δ : Cartesian.Context.{u}} {B : Cartesian.Family Ξ}
def reindex (M : Malcev B) (σ : Δ ⟶ Ξ) : Malcev (Cartesian.reindex B σ) where
  op x := M.op (σ.mapElements.obj x)
  natural f := M.natural (σ.mapElements.map f)
  cancel_right x := M.cancel_right (σ.mapElements.obj x)
  cancel_left x := M.cancel_left (σ.mapElements.obj x)
def term (M : Malcev B) (a b c : Cartesian.Term B) : Cartesian.Term B where
  val x := M.op x (a.val x) (b.val x) (c.val x)
  property f := by
    rw [M.natural, a.property, b.property, c.property]
theorem term_right (M : Malcev B) (a b : Cartesian.Term B) : M.term a b b = a := by
  apply Cartesian.Term.ext
  intro x
  exact M.cancel_right x _ _
theorem term_left (M : Malcev B) (a b : Cartesian.Term B) : M.term a a b = b := by
  apply Cartesian.Term.ext
  intro x
  exact M.cancel_left x _ _
def transport {C : Cartesian.Family Ξ} (M : Malcev B) (e : B ≅ C) : Malcev C where
  op x a b c := e.hom.app x (M.op x (e.inv.app x a) (e.inv.app x b) (e.inv.app x c))
  natural {x y} f a b c := by
    rw [← e.hom.naturality_apply, M.natural, ← e.inv.naturality_apply,
      ← e.inv.naturality_apply, ← e.inv.naturality_apply]
  cancel_right x a b := by
    rw [M.cancel_right]
    exact e.inv_hom_id_app_apply x a
  cancel_left x a b := by
    rw [M.cancel_left]
    exact e.inv_hom_id_app_apply x b
def raise (M : Malcev B) : Malcev (Cartesian.Raising.family B) where
  op x a b c := ⟨M.op ((Cartesian.Raising.lowerElements Ξ).obj x) a.down b.down c.down⟩
  natural f a b c := congrArg ULift.up (M.natural ((Cartesian.Raising.lowerElements Ξ).map f) a.down b.down c.down)
  cancel_right x a b := congrArg ULift.up (M.cancel_right ((Cartesian.Raising.lowerElements Ξ).obj x) a.down b.down)
  cancel_left x a b := congrArg ULift.up (M.cancel_left ((Cartesian.Raising.lowerElements Ξ).obj x) a.down b.down)
end Malcev
open Cartesian
variable {G : Type u} [CommGroup G] {V : Type v}
def groupSystemOp (T U W : GroupSystem G V) : GroupSystem G V where
  arrow v w := T.arrow v w * (U.arrow v w)⁻¹ * W.arrow v w
  identity v := by simp [T.identity, U.identity, W.identity]
  composition v w z := by
    calc
      _ = (T.arrow v w * T.arrow w z) * (U.arrow v w * U.arrow w z)⁻¹ * (W.arrow v w * W.arrow w z) := by
        simp only [mul_inv]
        ac_rfl
      _ = _ := by rw [T.composition, U.composition, W.composition]
def groupNerveMalcev (Γ : Context.{u}) : Malcev (GroupNerve.family G Γ) where
  op _ := groupSystemOp
  natural _ _ _ _ := rfl
  cancel_right _ T U := by
    apply GroupSystem.ext
    funext v w
    change T.arrow v w * (U.arrow v w)⁻¹ * U.arrow v w = T.arrow v w
    simp [mul_assoc]
  cancel_left _ T U := by
    apply GroupSystem.ext
    funext v w
    change T.arrow v w * (T.arrow v w)⁻¹ * U.arrow v w = U.arrow v w
    simp
noncomputable def decodedGroupMalcev (G : Type) [CommGroup G] (Γ : Presheaf.Context.{0}) :
    Malcev (Cartesian.SmallUniverse.liftedDecode (targetCode G Γ)) :=
  ((groupNerveMalcev (G := G) (Cartesian.restrict Γ)).raise).transport (targetIso G Γ).symm
end Examples.RestrictedGroupNerveComparison.Pointed.Correction

namespace Examples.RestrictedGroupNerveComparison.Pointed.Correction.HomotopyCorrection
open CategoryTheory SquareKit.Cubical.Cartesian
universe u
variable {Ξ : Context.{u+1}} {A B : Family Ξ}
variable (M : Malcev B) (s : Term A) (f k : A ⟶ B)
abbrev genericValue (f : A ⟶ B) := Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A)
variable (H : Term (homogeneousPath (reindex B (projection A)) (genericValue f) (genericValue k)))
variable (L : Term (homogeneousPath B (Term.map f s) (Term.map k s)))
def correctedLine : Term (reindex (reindex B (projection A)) (projection (interval (total A)))) :=
  ((M.reindex (projection A)).reindex (projection (interval (total A)))).term
    (pathApp H)
    (Term.reindex (Term.reindex (pathApp H) (intervalSub (pair (𝟙 Ξ) s))) (intervalSub (projection A)))
    (Term.reindex (pathApp L) (intervalSub (projection A)))
set_option backward.isDefEq.respectTransparency false in
theorem correctedLine_zero :
    Term.reindex (correctedLine M s f k H L) (endpointSub (total A) false) = genericValue f := by
  apply Term.ext
  intro x
  let y := (projection A).mapElements.obj x
  change M.op y
    ((pathApp H).val ((endpointSub (total A) false).mapElements.obj x))
    ((pathApp H).val ((endpointSub (total A) false).mapElements.obj ((pair (𝟙 Ξ) s).mapElements.obj y)))
    ((pathApp L).val ((endpointSub Ξ false).mapElements.obj y)) = _
  have h₁ : (pathApp H).val ((endpointSub (total A) false).mapElements.obj x) =
      (genericValue f).val x := congrArg (fun t => t.val x) (pathApp_zero H)
  have h₂ : (pathApp H).val ((endpointSub (total A) false).mapElements.obj
      ((pair (𝟙 Ξ) s).mapElements.obj y)) = (Term.map f s).val y :=
    congrArg (fun t => t.val ((pair (𝟙 Ξ) s).mapElements.obj y)) (pathApp_zero H)
  have h₃ : (pathApp L).val ((endpointSub Ξ false).mapElements.obj y) =
      (Term.map f s).val y := congrArg (fun t => t.val y) (pathApp_zero L)
  exact (congrArg₂ (fun a b => M.op y a b _) h₁ h₂ |>.trans (congrArg (M.op y _ _) h₃)).trans (M.cancel_right y _ _)
set_option backward.isDefEq.respectTransparency false in
theorem correctedLine_one :
    Term.reindex (correctedLine M s f k H L) (endpointSub (total A) true) = genericValue k := by
  apply Term.ext
  intro x
  let y := (projection A).mapElements.obj x
  change M.op y
    ((pathApp H).val ((endpointSub (total A) true).mapElements.obj x))
    ((pathApp H).val ((endpointSub (total A) true).mapElements.obj ((pair (𝟙 Ξ) s).mapElements.obj y)))
    ((pathApp L).val ((endpointSub Ξ true).mapElements.obj y)) = _
  have h₁ : (pathApp H).val ((endpointSub (total A) true).mapElements.obj x) =
      (genericValue k).val x := congrArg (fun t => t.val x) (pathApp_one H)
  have h₂ : (pathApp H).val ((endpointSub (total A) true).mapElements.obj
      ((pair (𝟙 Ξ) s).mapElements.obj y)) = (Term.map k s).val y :=
    congrArg (fun t => t.val ((pair (𝟙 Ξ) s).mapElements.obj y)) (pathApp_one H)
  have h₃ : (pathApp L).val ((endpointSub Ξ true).mapElements.obj y) =
      (Term.map k s).val y := congrArg (fun t => t.val y) (pathApp_one L)
  exact (congrArg₂ (fun a b => M.op y a b _) h₁ h₂ |>.trans (congrArg (M.op y _ _) h₃)).trans (M.cancel_right y _ _)
def corrected := pathLam (correctedLine M s f k H L)
  (correctedLine_zero M s f k H L) (correctedLine_one M s f k H L)
theorem corrected_at_point :
    Term.reindex (pathApp (corrected M s f k H L)) (intervalSub (pair (𝟙 Ξ) s)) = pathApp L := by
  apply Term.ext
  intro x
  exact M.cancel_left ((projection (interval Ξ)).mapElements.obj x) _ _
end Examples.RestrictedGroupNerveComparison.Pointed.Correction.HomotopyCorrection

namespace Examples.RestrictedGroupNerveComparison.Pointed.Correction.BasedPoint
open CategoryTheory SquareKit.Cubical.Cartesian
universe u
variable {Ξ : Context.{u+1}} {B : Family Ξ}
variable (F : Filling B) (hF : F.Lawful) (a b t : Term B)
variable (P : Term (homogeneousPath B a t)) (Q : Term (homogeneousPath B b t))
noncomputable def pairPath := HomotopyLevels.pathOfContractible
  (identityFiberContractible F hF t)
  (Homotopy.fiberFilling F hF F hF (𝟙 B) t)
  (Homotopy.fiberFilling_lawful F hF F hF (𝟙 B) t)
  (Homotopy.fiberIntro (𝟙 B) t a P) (Homotopy.fiberIntro (𝟙 B) t b Q)
noncomputable def pointLine := Homotopy.fiberFstOver (𝟙 B) t (projection (interval Ξ)) (pathApp (pairPath F hF a b t P Q))
theorem pointLine_zero : Term.reindex (pointLine F hF a b t P Q) (endpointSub Ξ false) = a := by
  exact congrArg sigmaFst (pathApp_zero (pairPath F hF a b t P Q))
theorem pointLine_one : Term.reindex (pointLine F hF a b t P Q) (endpointSub Ξ true) = b := by
  exact congrArg sigmaFst (pathApp_one (pairPath F hF a b t P Q))
noncomputable def pointPath := pathLam (pointLine F hF a b t P Q)
  (pointLine_zero F hF a b t P Q) (pointLine_one F hF a b t P Q)
noncomputable def fieldSquare := Homotopy.fiberPathOver (𝟙 B) t
  (projection (interval Ξ)) (pathApp (pairPath F hF a b t P Q))

set_option backward.isDefEq.respectTransparency false in
theorem field_reindex {Δ Θ : Context.{u+1}} (σ : Δ ⟶ Ξ) (τ : Θ ⟶ Δ)
    (z : Term (reindex (Homotopy.fiber (𝟙 B) t) σ)) :
    homogeneousReindex (Homotopy.fiberPathOver (𝟙 B) t σ z) τ =
      Homotopy.fiberPathOver (𝟙 B) t (τ ≫ σ) (Term.reindex z τ) := by
  apply Term.ext
  intro x
  apply Subtype.ext
  apply PiElement.ext
  intro y k r
  rfl

def fieldBody {Δ : Context.{u+1}} (σ : Δ ⟶ Ξ)
    (z : Term (reindex (Homotopy.fiber (𝟙 B) t) σ)) :=
  pathApp (Homotopy.fiberPathOver (𝟙 B) t σ z)
theorem fieldBody_reindex {Δ Θ : Context.{u+1}} (σ : Δ ⟶ Ξ) (τ : Θ ⟶ Δ)
    (z : Term (reindex (Homotopy.fiber (𝟙 B) t) σ)) :
    Term.reindex (fieldBody t σ z) (intervalSub τ) =
      fieldBody t (τ ≫ σ) (Term.reindex z τ) := by
  apply Term.ext
  intro x
  rfl
theorem fieldBody_intro : fieldBody t (𝟙 Ξ) (Homotopy.fiberIntro (𝟙 B) t a P) = pathApp P := by
  apply congrArg pathApp
  exact Term.map_iso_roundtrip (pathReindexIso (intervalCoefficient (reindex B (projection B)))
    (Term.map (Functor.whiskerLeft (projection B).mapElements (𝟙 B)) (generic B))
    (Term.reindex t (projection B)) (pair (𝟙 Ξ) a)).symm P

theorem fieldSquare_zero :
    Term.reindex (pathApp (fieldSquare F hF a b t P Q)) (intervalSub (endpointSub Ξ false)) = pathApp P := by
  exact (fieldBody_reindex t (projection (interval Ξ)) (endpointSub Ξ false)
    (pathApp (pairPath F hF a b t P Q))).trans
      ((congrArg (fieldBody t (𝟙 Ξ)) (pathApp_zero (pairPath F hF a b t P Q))).trans
        (fieldBody_intro a t P))
theorem fieldSquare_one :
    Term.reindex (pathApp (fieldSquare F hF a b t P Q)) (intervalSub (endpointSub Ξ true)) = pathApp Q := by
  exact (fieldBody_reindex t (projection (interval Ξ)) (endpointSub Ξ true)
    (pathApp (pairPath F hF a b t P Q))).trans
      ((congrArg (fieldBody t (𝟙 Ξ)) (pathApp_one (pairPath F hF a b t P Q))).trans
        (fieldBody_intro b t Q))
end Examples.RestrictedGroupNerveComparison.Pointed.Correction.BasedPoint

namespace Examples.RestrictedGroupNerveComparison.Pointed.Correction.FullPointed
open CategoryTheory SquareKit.Cubical.Cartesian
open StructureIdentity.Native
universe u
variable {Ξ : Context.{u+1}} {A B : Family Ξ}
variable (M : Malcev B) (s : Term A) (t : Term B) (f k : A ⟶ B)
variable (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
variable (E : HomotopyEquivalence f) (D : HomotopyEquivalence k)
variable (H : Term (homogeneousPath (reindex B (projection A))
  (HomotopyCorrection.genericValue f) (HomotopyCorrection.genericValue k)))
variable (P : Term (homogeneousPath B (Term.map f s) t))
  (Q : Term (homogeneousPath B (Term.map k s) t))
noncomputable def corrected := HomotopyCorrection.corrected M s f k H
  (BasedPoint.pointPath FB hFB (Term.map f s) (Term.map k s) t P Q)
noncomputable def line := EquivalencePaths.equivalenceLine f k (corrected M s t f k FB hFB H P Q)
  FA hFA FB hFB E D
noncomputable def linePoint := Term.map
  (Functor.whiskerLeft (pair (projection (interval Ξ))
    (line M s t f k FA hFA FB hFB E D H P Q)).mapElements (genericEquivalence A B).1)
  (Term.reindex s (projection (interval Ξ)))
theorem linePoint_eq : linePoint M s t f k FA hFA FB hFB E D H P Q =
    BasedPoint.pointLine FB hFB (Term.map f s) (Term.map k s) t P Q := by
  apply Term.ext
  intro x
  change (HomotopyCorrection.correctedLine M s f k H
    (BasedPoint.pointPath FB hFB (Term.map f s) (Term.map k s) t P Q)).val
      (extendObj (interval (total A))
        (extendObj A ((projection (interval Ξ)).mapElements.obj x)
          (s.val ((projection (interval Ξ)).mapElements.obj x)))
        ((interval Ξ).map (𝟙 _) x.val.2)) = _
  rw [(interval Ξ).map_id]
  exact congrArg (fun z => z.val x) (HomotopyCorrection.corrected_at_point M s f k H
    (BasedPoint.pointPath FB hFB (Term.map f s) (Term.map k s) t P Q))

noncomputable def fieldIso :=
  preservesReindexIso .carrier (genericEquivalence A B).1 (genericEquivalence A B).2.selectedInverse
    (reindexTerm .carrier s (projection (EquivalenceFamilies.equiv A B)))
    (reindexTerm .carrier t (projection (EquivalenceFamilies.equiv A B)))
    (pair (projection (interval Ξ)) (line M s t f k FA hFA FB hFB E D H P Q)) ≪≫
  endpointChangeIso (linePoint_eq M s t f k FA hFA FB hFB E D H P Q) rfl
noncomputable def field := Term.map (fieldIso M s t f k FA hFA FB hFB E D H P Q).inv
  (BasedPoint.fieldSquare FB hFB (Term.map f s) (Term.map k s) t P Q)
noncomputable def wholeLine := sigmaIntro
  (B := reindex (equivalenceFields .carrier s t)
    (liftSub (EquivalenceFamilies.equiv A B) (projection (interval Ξ))))
  (line M s t f k FA hFA FB hFB E D H P Q)
  (field M s t f k FA hFA FB hFB E D H P Q)

theorem element_ext {x : Ξ.Elements} {z w : (equivalences .carrier s t).obj x}
    (ha : z.1 = w.1)
    (hp : ∀ {y : Ξ.Elements} (g : x ⟶ y) (r : (interval Ξ).obj y),
      z.2.val.val (extendHom (EquivalenceFamilies.equiv A B) g z.1) r =
      w.2.val.val (extendHom (EquivalenceFamilies.equiv A B) g w.1) r) : z = w := by
  rcases z with ⟨a,p⟩
  rcases w with ⟨a',q⟩
  dsimp at ha
  subst a'
  apply congrArg (Sigma.mk a)
  apply Subtype.ext
  apply PiElement.ext
  intro y g r
  rcases x with @⟨I,γ⟩
  rcases y with @⟨J,y⟩
  rcases g with ⟨g,h⟩
  change I ⟶ J at g
  change totalMap (EquivalenceFamilies.equiv A B) g ⟨γ,a⟩ = y at h
  subst y
  exact hp (show Ξ.elementsMk I γ ⟶ Ξ.elementsMk J (Ξ.map g γ) from Functor.Elements.homMk g rfl) r

noncomputable def endpoint (f : A ⟶ B) (E : HomotopyEquivalence f)
    (P : Term (homogeneousPath B (Term.map f s) t)) :=
  sigmaIntro (EquivalenceFamilies.equivSections A B ⟨f,E⟩)
    (Term.map (suppliedEquivalenceFiberIso .carrier f E s t).inv P)
theorem path_value {Δ : Context.{u+1}} {C : Family Δ} {a b : Term C}
    (p : Term (homogeneousPath C a b)) {x y : Δ.Elements} (g : x ⟶ y) (r : (interval Δ).obj y) :
    (p.val x).val.val g r = (pathApp p).val (extendObj (interval Δ) y r) := by
  rcases x with @⟨I,γ⟩
  rcases y with @⟨J,δ⟩
  change (p.val (Δ.elementsMk I γ)).val.val g r = (p.val (Δ.elementsMk J δ)).val.val (𝟙 _) r
  have h := congrArg (fun z => z.val.val (𝟙 _) r) (p.property g)
  change (p.val (Δ.elementsMk I γ)).val.val (g ≫ 𝟙 _) r = _ at h
  simpa only [Category.comp_id] using h
theorem wholeLine_eval {x y : (total (interval Ξ)).Elements} (g : x ⟶ y)
    (r : (interval (total (interval Ξ))).obj y) :
    ((wholeLine M s t f k FA hFA FB hFB E D H P Q).val x).2.val.val
      (extendHom (EquivalenceFamilies.equiv A B) ((projection (interval Ξ)).mapElements.map g)
        ((line M s t f k FA hFA FB hFB E D H P Q).val x)) r =
      ((BasedPoint.fieldSquare FB hFB (Term.map f s) (Term.map k s) t P Q).val x).val.val g r := by
  refine (Homotopy.homogeneous_eval_extend (A := EquivalenceFamilies.equiv A B) (B := B)
    ((projection (interval Ξ)).mapElements.map g)
    ((line M s t f k FA hFA FB hFB E D H P Q).val x)
    ((line M s t f k FA hFA FB hFB E D H P Q).val y)
    ((line M s t f k FA hFA FB hFB E D H P Q).property g)
    ((wholeLine M s t f k FA hFA FB hFB E D H P Q).val x).2.val r).trans ?_
  exact piInverseValue_map
    (A := interval (total (EquivalenceFamilies.equiv A B)))
    (B := intervalCoefficient (reindex B (projection (EquivalenceFamilies.equiv A B))))
    (pair (projection (interval Ξ)) (line M s t f k FA hFA FB hFB E D H P Q))
    _ g r

theorem endpoint_eval {x y : Ξ.Elements} (g : x ⟶ y) (r : (interval Ξ).obj y) :
    ((endpoint s t f E P).val x).2.val.val
      (extendHom (EquivalenceFamilies.equiv A B) g ((endpoint s t f E P).val x).1) r =
      (P.val x).val.val g r := by
  refine (Homotopy.homogeneous_eval_extend (A := EquivalenceFamilies.equiv A B) (B := B) g _ _
    ((EquivalenceFamilies.equivSections A B ⟨f,E⟩).property g)
    ((endpoint s t f E P).val x).2.val r).trans ?_
  exact piInverseValue_map
    (A := interval (total (EquivalenceFamilies.equiv A B)))
    (B := intervalCoefficient (reindex B (projection (EquivalenceFamilies.equiv A B))))
    (pair (𝟙 Ξ) (EquivalenceFamilies.equivSections A B ⟨f,E⟩)) _ g r
theorem wholeLine_zero : Term.reindex (wholeLine M s t f k FA hFA FB hFB E D H P Q)
    (endpointSub Ξ false) = endpoint s t f E P := by
  apply Term.ext
  intro x
  apply element_ext s t
  · exact congrArg (fun z => z.val x)
      (EquivalencePaths.equivalenceLine_zero f k (corrected M s t f k FB hFB H P Q)
        FA hFA FB hFB E D)
  · intro y g r
    refine (wholeLine_eval M s t f k FA hFA FB hFB E D H P Q
      ((endpointSub Ξ false).mapElements.map g) r).trans ?_
    refine Eq.trans ?_ (endpoint_eval s t f E P g r).symm
    exact (path_value _ _ _).trans ((congrArg (fun z => z.val (extendObj (interval Ξ) y r))
      (BasedPoint.fieldSquare_zero FB hFB (Term.map f s) (Term.map k s) t P Q)).trans
        (path_value P g r).symm)
theorem wholeLine_one : Term.reindex (wholeLine M s t f k FA hFA FB hFB E D H P Q)
    (endpointSub Ξ true) = endpoint s t k D Q := by
  apply Term.ext
  intro x
  apply element_ext s t
  · exact congrArg (fun z => z.val x)
      (EquivalencePaths.equivalenceLine_one f k (corrected M s t f k FB hFB H P Q)
        FA hFA FB hFB E D)
  · intro y g r
    refine (wholeLine_eval M s t f k FA hFA FB hFB E D H P Q
      ((endpointSub Ξ true).mapElements.map g) r).trans ?_
    refine Eq.trans ?_ (endpoint_eval s t k D Q g r).symm
    exact (path_value _ _ _).trans ((congrArg (fun z => z.val (extendObj (interval Ξ) y r))
      (BasedPoint.fieldSquare_one FB hFB (Term.map f s) (Term.map k s) t P Q)).trans
        (path_value Q g r).symm)

noncomputable def wholePath := pathLam (wholeLine M s t f k FA hFA FB hFB E D H P Q)
  (wholeLine_zero M s t f k FA hFA FB hFB E D H P Q)
  (wholeLine_one M s t f k FA hFA FB hFB E D H P Q)
end Examples.RestrictedGroupNerveComparison.Pointed.Correction.FullPointed


set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.Pointed.Correction.MalcevWhole
open CategoryTheory SquareKit.Cubical.Cartesian
open StructureIdentity.Native StructureIdentity.Coherence
universe u
variable {Ξ : Context.{u+1}} {A B : Family Ξ}
variable (M : Malcev B) (s : Term A) (t : Term B)
theorem sigmaCongr_sections_apply {X : Type*} {D : X → Type*}
    {Γ : Context.{u+1}} (C : Family Γ) (D' : Family (total C))
    (e : X ≃ Term C)
    (k : ∀ x, D x ≃ Term (reindex D' (pair (𝟙 Γ) (e x))))
    (x : X) (p : D x) :
    ((Equiv.sigmaCongr e k).trans (EquivalenceFamilies.sigmaSections C D')) ⟨x,p⟩ =
      sigmaIntro (e x) (k x p) := rfl
noncomputable def records :
    (Σ R : Σ f : A ⟶ B, HomotopyEquivalence f,
      Term (homogeneousPath B (Term.map R.1 s) t)) ≃ Term (equivalences .carrier s t) :=
  (Equiv.sigmaCongr (EquivalenceFamilies.equivSections A B) (fun R => (show Term (homogeneousPath B (Term.map R.1 s) t) ≃
    Term (reindex (equivalenceFields .carrier s t) (pair (𝟙 Ξ) ((EquivalenceFamilies.equivSections A B) R))) from {
    toFun := Term.map (suppliedEquivalenceFiberIso .carrier R.1 R.2 s t).inv
    invFun := Term.map (suppliedEquivalenceFiberIso .carrier R.1 R.2 s t).hom
    left_inv := Term.map_iso_roundtrip (suppliedEquivalenceFiberIso .carrier R.1 R.2 s t).symm
    right_inv := Term.map_iso_roundtrip (suppliedEquivalenceFiberIso .carrier R.1 R.2 s t) }))).trans
      (EquivalenceFamilies.sigmaSections (EquivalenceFamilies.equiv A B) (equivalenceFields .carrier s t))
variable (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
theorem records_fst (f : A ⟶ B) (E : HomotopyEquivalence f)
    (P : Term (homogeneousPath B (Term.map f s) t)) :
    sigmaFst (B := equivalenceFields .carrier s t) (records s t ⟨⟨f,E⟩,P⟩) = (EquivalenceFamilies.equivSections A B) ⟨f,E⟩ := rfl
theorem records_endpoint (f : A ⟶ B) (E : HomotopyEquivalence f)
    (P : Term (homogeneousPath B (Term.map f s) t)) :
    FullPointed.endpoint s t f E P = records s t ⟨⟨f,E⟩,P⟩ := by
  unfold records
  erw [sigmaCongr_sections_apply]
  rfl
noncomputable def recordsPath
    (R S : Σ R : Σ f : A ⟶ B, HomotopyEquivalence f,
      Term (homogeneousPath B (Term.map R.1 s) t))
    (h : Term (homogeneousPath (EquivalenceFamilies.equiv A B)
      ((EquivalenceFamilies.equivSections A B) R.1) ((EquivalenceFamilies.equivSections A B) S.1))) := by
  let H : MapPath R.1.1 S.1.1 := homogeneousPathMap
    (PropositionExtension.first (EquivalencePaths.witnessFamily (A := A) (B := B))) h
  exact FullPointed.wholePath M s t R.1.1 S.1.1 FA hFA FB hFB R.1.2 S.1.2 (MapPath.pointwise H) R.2 S.2
noncomputable def withRecords (q r : Term (equivalences .carrier s t))
    (R S : Σ R : Σ f : A ⟶ B, HomotopyEquivalence f,
      Term (homogeneousPath B (Term.map R.1 s) t))
    (hq : records s t R = q) (hr : records s t S = r)
    (h : Term (homogeneousPath (EquivalenceFamilies.equiv A B) (sigmaFst q) (sigmaFst r))) :
    Term (homogeneousPath (equivalences .carrier s t) q r) := by
  let h' := Term.map (endpointChangeIso
    ((congrArg sigmaFst hq).symm.trans (records_fst s t R.1.1 R.1.2 R.2))
    ((congrArg sigmaFst hr).symm.trans (records_fst s t S.1.1 S.1.2 S.2))).hom h
  let p := recordsPath M s t FA hFA FB hFB R S h'
  exact Term.map (endpointChangeIso ((records_endpoint s t R.1.1 R.1.2 R.2).trans hq)
    ((records_endpoint s t S.1.1 S.1.2 S.2).trans hr)).hom p

noncomputable def equivalencePath (q r : Term (equivalences .carrier s t))
    (h : Term (homogeneousPath (EquivalenceFamilies.equiv A B) (sigmaFst q) (sigmaFst r))) :=
  withRecords M s t FA hFA FB hFB q r ((records s t).symm q) ((records s t).symm r)
    ((records s t).apply_symm_apply q) ((records s t).apply_symm_apply r) h
section Coded
open StructuredIdentity.UaComparison SmallUniverse
variable (a b : Ξ ⟶ smallFamilyCodes.{u})
  (s : Term (SmallUniverse.liftedDecode a)) (t : Term (SmallUniverse.liftedDecode b))
  (M : Malcev (SmallUniverse.liftedDecode b))
noncomputable def uaEquivalencePath (q r : Term (equivalences .carrier s t))
    (h : Term (homogeneousPath (SmallUniverse.NativeUnivalence.paths a b)
      (Term.map (SmallUniverse.NativeUnivalence.equivToPath a b) (sigmaFst q))
      (Term.map (SmallUniverse.NativeUnivalence.equivToPath a b) (sigmaFst r)))) :
    Term (homogeneousPath (equivalences .carrier s t) q r) := by
  let F := EquivalenceFamilies.equivFilling (NativeDecode.filling a) (NativeDecode.filling_lawful a)
    (NativeDecode.filling b) (NativeDecode.filling_lawful b)
  let hF := EquivalenceFamilies.equivFilling_lawful (NativeDecode.filling a) (NativeDecode.filling_lawful a)
    (NativeDecode.filling b) (NativeDecode.filling_lawful b)
  exact equivalencePath M s t (NativeDecode.filling a) (NativeDecode.filling_lawful a)
    (NativeDecode.filling b) (NativeDecode.filling_lawful b) q r
    (reflectPath (SmallUniverse.NativeUnivalence.equivToPath a b)
      (SmallUniverse.NativeUnivalence.uaEquivalence a b) F hF (sigmaFst q) (sigmaFst r) h)
noncomputable def withRecoveries
    (ep eq : Term (equivalences .carrier s t))
    (p q : Term (homogeneousPath (objects .carrier Ξ) (objectOf .carrier a s) (objectOf .carrier b t)))
    (rp : Term (homogeneousPath _ (Term.map (explicitMap .carrier a s b t) ep) p))
    (rq : Term (homogeneousPath _ (Term.map (explicitMap .carrier a s b t) eq) q))
    (h : Term (homogeneousPath (SmallUniverse.NativeUnivalence.paths a b)
      (Term.map (carrierProjection .carrier a b s t) p)
      (Term.map (carrierProjection .carrier a b s t) q))) :
    Term (homogeneousPath
      (homogeneousPath (objects .carrier Ξ) (objectOf .carrier a s) (objectOf .carrier b t)) p q) := by
  let cp := homogeneousPathMap (carrierProjection .carrier a b s t) rp
  let cq := homogeneousPathMap (carrierProjection .carrier a b s t) rq
  let cp' := pathLam (pathApp cp)
    ((pathApp_zero cp).trans (carrier_explicit .carrier a b s t ep)) (pathApp_one cp)
  let cq' := pathLam (pathApp cq)
    ((pathApp_zero cq).trans (carrier_explicit .carrier a b s t eq)) (pathApp_one cq)
  let H := homogeneousConcat (SmallUniverse.NativeUnivalence.pathsFilling a b)
    (SmallUniverse.NativeUnivalence.pathsFilling_lawful a b) cp'
    (homogeneousConcat (SmallUniverse.NativeUnivalence.pathsFilling a b)
      (SmallUniverse.NativeUnivalence.pathsFilling_lawful a b) h (homogeneousReverse (SmallUniverse.NativeUnivalence.pathsFilling a b)
        (SmallUniverse.NativeUnivalence.pathsFilling_lawful a b) cq'))
  let K := homogeneousPathMap (explicitMap .carrier a s b t)
    (uaEquivalencePath a b s t M ep eq H)
  let O := objectsFilling .carrier Ξ
  let F := pathFilling (O.1.reindex (projection (interval Ξ))) (O.2.reindex _)
    (objectOf .carrier a s) (objectOf .carrier b t)
  let hF := pathFilling_lawful (O.1.reindex (projection (interval Ξ))) (O.2.reindex _)
    (objectOf .carrier a s) (objectOf .carrier b t)
  exact homogeneousConcat F hF (homogeneousReverse F hF rp) (homogeneousConcat F hF K rq)
noncomputable def recovered
    (p : Term (homogeneousPath (objects .carrier Ξ) (objectOf .carrier a s) (objectOf .carrier b t))) :
    Term (equivalences .carrier s t) :=
  Term.map (explicitInverse .carrier a s b t) p
noncomputable def recovery
    (p : Term (homogeneousPath (objects .carrier Ξ) (objectOf .carrier a s) (objectOf .carrier b t))) :
    Term (homogeneousPath _ (Term.map (explicitMap .carrier a s b t) (recovered a b s t p)) p) :=
  explicitRightInverseAt .carrier a s b t p
noncomputable def wholeComparison
    (p q : Term (homogeneousPath (objects .carrier Ξ) (objectOf .carrier a s) (objectOf .carrier b t)))
    (h : Term (homogeneousPath (SmallUniverse.NativeUnivalence.paths a b)
      (Term.map (carrierProjection .carrier a b s t) p)
      (Term.map (carrierProjection .carrier a b s t) q))) :
    Term (homogeneousPath
      (homogeneousPath (objects .carrier Ξ) (objectOf .carrier a s) (objectOf .carrier b t)) p q) :=
  withRecoveries a b s t M (recovered a b s t p) (recovered a b s t q)
    p q (recovery a b s t p) (recovery a b s t q) h
end Coded
end Examples.RestrictedGroupNerveComparison.Pointed.Correction.MalcevWhole

set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.Pointed.CarrierProjection
open CategoryTheory SquareKit.Cubical.Cartesian
open StructureIdentity.Native StructureIdentity.Coherence SmallUniverse
universe u
variable {Ξ : Context.{u+1}} {a b : Ξ ⟶ smallFamilyCodes.{u}}
theorem endpoint_fst {Γ : Context.{u+1}} {A B : Family Γ}
    (s : Term A) (t : Term B) (f : A ⟶ B) (E : HomotopyEquivalence f)
    (P : Term (homogeneousPath B (Term.map f s) t)) :
    sigmaFst (B := equivalenceFields .carrier s t) (Correction.FullPointed.endpoint s t f E P) =
      EquivalenceFamilies.equivSections A B ⟨f,E⟩ := rfl
variable (e : SmallUniverse.liftedDecode a ≅ SmallUniverse.liftedDecode b)
  (s : Term (SmallUniverse.liftedDecode a)) (t : Term (SmallUniverse.liftedDecode b))
  (h : Term.map e.hom s = t)
theorem record_carrier (f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode b)
    (E : HomotopyEquivalence f) (P : Term (homogeneousPath (SmallUniverse.liftedDecode b) (Term.map f s) t)) :
    Term.map (carrierProjection .carrier a b s t)
      (Term.map (StructuredIdentity.UaComparison.explicitMap .carrier a s b t)
        (Correction.FullPointed.endpoint s t f E P)) = SmallUniverse.NativeUnivalence.ua a b f E := by
  erw [carrier_explicit]
  erw [endpoint_fst]
  exact SmallUniverse.NativeUnivalence.equivToPath_beta f E
theorem iso_carrier : Term.map (carrierProjection .carrier a b s t) (Adjustment.isoPointPath e s t h) =
    SmallUniverse.NativeUnivalence.ua a b e.hom
      (Examples.RestrictedIntegerComparison.EndpointAdjustment.isoWitness e) := by
  let E := Examples.RestrictedIntegerComparison.EndpointAdjustment.isoWitness e
  let P : Term (preserves .carrier e.hom E.selectedInverse s t) :=
    pathLam (pathApp (homogeneousRefl t)) ((pathApp_zero (homogeneousRefl t)).trans h.symm)
      (pathApp_one (homogeneousRefl t))
  exact record_carrier s t e.hom E P

set_option backward.isDefEq.respectTransparency false in
theorem adjust_carrier {A B C : Term (objects (.carrier : SquareKit.StructureIdentity.Description.{u}) Ξ)}
    (l : Term (homogeneousPath _ A C)) (q : Term (homogeneousPath _ A B))
    (r : Term (homogeneousPath _ B C)) :
    homogeneousPathMap (SIP.Exchange.first (SIP.objectFields .carrier)) (Adjustment.adjust l q r) =
    homogeneousConcat (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ)
      (homogeneousConcat (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ)
        (homogeneousReverse (SmallUniverse.filling Ξ) (SmallUniverse.filling_lawful Ξ)
          (homogeneousPathMap (SIP.Exchange.first (SIP.objectFields .carrier)) l))
        (homogeneousPathMap (SIP.Exchange.first (SIP.objectFields .carrier)) q))
      (homogeneousPathMap (SIP.Exchange.first (SIP.objectFields .carrier)) r) := by
  let F := SmallUniverse.filling Ξ
  let hF := SmallUniverse.filling_lawful Ξ
  let c := SmallUniverse.code (generic (SmallUniverse.family Ξ))
  let G := filling (.carrier : SquareKit.StructureIdentity.Description.{u})
    (NativeDecode.filling c) (NativeDecode.filling_lawful c)
  let rev := homogeneousReverse (objectsFilling .carrier Ξ).1 (objectsFilling .carrier Ξ).2 l
  have h₁ := SigmaFillingPaths.reverse_first F hF G.1 G.2 l
  have h₂ := SigmaFillingPaths.concat_first F hF G.1 G.2 rev q
  have h₃ := SigmaFillingPaths.concat_first F hF G.1 G.2
    (homogeneousConcat (objectsFilling .carrier Ξ).1 (objectsFilling .carrier Ξ).2 rev q) r
  exact h₃.trans (congrArg₂ (homogeneousConcat F hF)
    (h₂.trans (congrArg₂ (homogeneousConcat F hF) h₁ rfl)) rfl)

end Examples.RestrictedGroupNerveComparison.Pointed.CarrierProjection

set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.Pointed.TargetLine
open CategoryTheory SquareKit.Cubical.Cartesian StructureIdentity.Native SmallUniverse
universe u
variable {Ξ : Context.{u+1}} (p : total (interval Ξ) ⟶ smallFamilyCodes.{u})
variable (s : Term (SmallUniverse.liftedDecode p))
theorem carrier_path :
    homogeneousPathMap (SIP.Exchange.first (SIP.objectFields .carrier)) (path p s) =
      pathLam (term p) (a₀ := term (endpointSub Ξ false ≫ p))
        (a₁ := term (endpointSub Ξ true ≫ p)) rfl rfl := rfl
end Examples.RestrictedGroupNerveComparison.Pointed.TargetLine


set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.Pointed
open CategoryTheory SquareKit.Cubical.Cartesian StructureIdentity.Native StructureIdentity.Coherence SmallUniverse
universe u
namespace TargetLine
variable {Ξ : Context.{u+1}} (p : total (interval Ξ) ⟶ smallFamilyCodes.{u})
variable (s : Term (SmallUniverse.liftedDecode p))
theorem carrier_path_map :
    Term.map (carrierProjection .carrier (endpointSub Ξ false ≫ p) (endpointSub Ξ true ≫ p)
      (Term.reindex s (endpointSub Ξ false)) (Term.reindex s (endpointSub Ξ true))) (path p s) =
      pathLam (term p) (a₀ := term (endpointSub Ξ false ≫ p))
        (a₁ := term (endpointSub Ξ true ≫ p)) rfl rfl :=
  (Coded.pathMap_eq _ _).trans (carrier_path p s)
end TargetLine
namespace CarrierProjection
variable {Ξ : Context.{u+1}} {a b : Ξ ⟶ smallFamilyCodes.{u}}
variable (e : SmallUniverse.liftedDecode a ≅ SmallUniverse.liftedDecode b)
  (s : Term (SmallUniverse.liftedDecode a)) (t : Term (SmallUniverse.liftedDecode b))
  (h : Term.map e.hom s = t)
theorem iso_carrier_path :
    homogeneousPathMap (SIP.Exchange.first (SIP.objectFields .carrier)) (Adjustment.isoPointPath e s t h) =
      NativeUnivalence.ua a b e.hom (Examples.RestrictedIntegerComparison.EndpointAdjustment.isoWitness e) :=
  (Coded.pathMap_eq _ _).symm.trans (iso_carrier e s t h)
theorem adjust_iso_carrier {Ξ : Context.{u+1}} {a b c : Ξ ⟶ smallFamilyCodes.{u}}
    (e : liftedDecode a ≅ liftedDecode c) (d : liftedDecode b ≅ liftedDecode c)
    (s : Term (liftedDecode a)) (t : Term (liftedDecode b)) (z : Term (liftedDecode c))
    (hs : Term.map e.hom s = z) (ht : Term.map d.hom t = z)
    (q : Term (homogeneousPath (objects .carrier Ξ) (objectOf .carrier a s) (objectOf .carrier b t))) :
    Term.map (carrierProjection .carrier c c z z)
      (Adjustment.adjust (Adjustment.isoPointPath e s z hs) q (Adjustment.isoPointPath d t z ht)) =
      Examples.RestrictedIntegerComparison.EndpointAdjustment.adjusted e d
        (Term.map (carrierProjection .carrier a b s t) q) := by
  let F := SmallUniverse.filling Ξ
  let hF := SmallUniverse.filling_lawful Ξ
  have hl := iso_carrier_path e s z hs
  have hr := iso_carrier_path d t z ht
  have hm := (Coded.pathMap_eq (SIP.Exchange.first (SIP.objectFields .carrier)) q).symm
  exact (Coded.pathMap_eq _ _).trans
    ((adjust_carrier (Adjustment.isoPointPath e s z hs) q (Adjustment.isoPointPath d t z ht)).trans
      (congrArg₂ (homogeneousConcat F hF)
        (congrArg₂ (homogeneousConcat F hF) (congrArg (homogeneousReverse F hF) hl) hm) hr))
end CarrierProjection
end Examples.RestrictedGroupNerveComparison.Pointed
namespace Examples.RestrictedGroupNerveComparison.Pointed.FinalComparison
open CategoryTheory SquareKit.Cubical Cartesian Cartesian.StructureIdentity.Native
open Cartesian.StructureIdentity.Coherence Cartesian.SmallUniverse
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
variable (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
theorem classified_carrier :
    Term.map (carrierProjection .carrier (endpointCode G Γ e E false) (endpointCode G Γ e E true)
      (classifiedEndpointPoint G Γ e E g false) (classifiedEndpointPoint G Γ e E g true))
      (classifiedStructuredPath G Γ e E g) = classifiedPath G Γ e E :=
  TargetLine.carrier_path_map (admittedLine G Γ e E).code (classifiedLinePoint G Γ e E g)
theorem target_carrier (D : HomotopyEquivalence (targetAut G Γ e).hom) :
    Term.map (carrierProjection .carrier (targetCode G Γ) (targetCode G Γ)
      (targetPoint G Γ) (targetPoint G Γ)) (targetStructuredPath G Γ e D g) =
      NativeUnivalence.ua (targetCode G Γ) (targetCode G Γ) (targetAut G Γ e).hom D :=
  CarrierProjection.record_carrier (targetPoint G Γ) (targetPoint G Γ)
    (targetAut G Γ e).hom D (targetPreservationTerm G Γ e g)
theorem adjusted_carrier :
    Term.map (carrierProjection .carrier (targetCode G Γ) (targetCode G Γ)
      (targetPoint G Γ) (targetPoint G Γ)) (adjustedStructuredPath G Γ e E g) =
      Examples.RestrictedIntegerComparison.EndpointAdjustment.adjusted
        (endpointIso G Γ e E false) (endpointIso G Γ e E true) (classifiedPath G Γ e E) := by
  exact (CarrierProjection.adjust_iso_carrier
    (endpointIso G Γ e E false) (endpointIso G Γ e E true)
    (classifiedEndpointPoint G Γ e E g false) (classifiedEndpointPoint G Γ e E g true)
    (targetPoint G Γ) (classified_point_zero G Γ e E g) (classified_point_one G Γ e E g)
    (classifiedStructuredPath G Γ e E g)).trans
      (congrArg (Examples.RestrictedIntegerComparison.EndpointAdjustment.adjusted
        (endpointIso G Γ e E false) (endpointIso G Γ e E true)) (classified_carrier G Γ e E g))
end Examples.RestrictedGroupNerveComparison.Pointed.FinalComparison

namespace Examples.RestrictedGroupNerveComparison.Pointed.CrossModel
open CategoryTheory SquareKit.Cubical Cartesian Cartesian.StructureIdentity.Native
open Cartesian.StructureIdentity.Coherence Cartesian.SmallUniverse
variable (G : Type) [CommGroup G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
variable (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom)
variable (D : HomotopyEquivalence (targetAut G Γ e).hom) (g : G)
noncomputable def carrierComparison :=
  Term.map (endpointChangeIso (FinalComparison.target_carrier G Γ e g D).symm
    (FinalComparison.adjusted_carrier G Γ e E g).symm).hom
      (Examples.RestrictedGroupNerveComparison.wholeComparison G Γ e E D)
noncomputable def wholeStructured :=
  Correction.MalcevWhole.wholeComparison (targetCode G Γ) (targetCode G Γ)
    (targetPoint G Γ) (targetPoint G Γ) (Correction.decodedGroupMalcev G Γ)
    (targetStructuredPath G Γ e D g) (adjustedStructuredPath G Γ e E g)
    (carrierComparison G Γ e E D g)
end Examples.RestrictedGroupNerveComparison.Pointed.CrossModel

namespace Examples.RestrictedGroupNerveComparison.RestrictionNaturality
open CategoryTheory SquareKit.Cubical
universe u
variable {Γ Δ : Presheaf.Context.{u}} {A B : Presheaf.Family Γ}
theorem contractible_reindex (c : Presheaf.HomotopyContractible A) (σ : Δ ⟶ Γ) :
    Cartesian.restrictContractible (c.reindex σ) =
      (Cartesian.restrictContractible c).reindex (Cartesian.restrictMap σ) := by
  apply Cartesian.Contractible.ext
  · rfl
  · intro x a y f r
    rfl
theorem contractible_transport (c : Presheaf.HomotopyContractible A) (e : A ≅ B) :
    Cartesian.restrictContractible (c.transport e) =
      (Cartesian.restrictContractible c).map (Functor.isoWhiskerLeft (Cartesian.elements Γ) e) := by
  apply Cartesian.Contractible.ext
  · rfl
  · intro x a y f r
    change e.hom.app _ _ = e.hom.app _ _
    congr 2
    let x₀ := (Cartesian.elements Γ).obj x
    let y₀ := (Cartesian.elements Γ).obj y
    let f₀ := (Cartesian.elements Γ).map f
    let b := e.inv.app x₀ a
    let ev (v : A.obj y₀) : A.obj y₀ :=
      (c.contraction.val (Presheaf.extendObj A y₀ v)).val.val
        (𝟙 (Presheaf.extendObj A y₀ v)) (ULift.up (Cartesian.inclusion.map r.down))
    have h : ev (A.map f₀ b) =
        ((Cartesian.restrictContractible c).contraction x b).val.val f r := by
      have hh := (congrArg (fun p => p.val.val (𝟙 (Presheaf.extendObj A y₀ (A.map f₀ b)))
        (ULift.up (Cartesian.inclusion.map r.down)))
        (c.contraction.property (Presheaf.extendHom A f₀ b))).symm
      change ev (A.map f₀ b) =
        (c.contraction.val (Presheaf.extendObj A x₀ b)).val.val
          (Presheaf.extendHom A f₀ b ≫ 𝟙 _) (ULift.up (Cartesian.inclusion.map r.down)) at hh
      rw [Category.comp_id] at hh
      dsimp only [Cartesian.restrictContractible]
      exact hh
    change ev (e.inv.app y₀ (B.map f₀ a)) = _
    have he : ev (e.inv.app y₀ (B.map f₀ a)) = ev (A.map f₀ b) :=
      congrArg ev (e.inv.naturality_apply f₀ a)
    exact he.trans h
def sourceFiber {Γ : Presheaf.Context.{u}} {A B : Presheaf.Family Γ} (f : A ⟶ B) :=
  Presheaf.homotopyFiber (Functor.whiskerLeft (Presheaf.projection B).mapElements f)
    (Presheaf.generic B)
def fiberComparison {Γ : Presheaf.Context.{u}} {A B : Presheaf.Family Γ} (f : A ⟶ B) :
    Cartesian.reindex (Cartesian.restrictFamily (sourceFiber f)) (Cartesian.totalComparison B).inv ≅
      Cartesian.Homotopy.genericFiber (Cartesian.restrictFamilyMap f) :=
  Functor.isoWhiskerLeft (Cartesian.totalComparison B).inv.mapElements
    (Cartesian.fiberIso (Functor.whiskerLeft (Presheaf.projection B).mapElements f)
      (Presheaf.generic B))
theorem fiberComparison_reindex {Γ Δ : Presheaf.Context.{u}} {A B : Presheaf.Family Γ}
    (f : A ⟶ B) (σ : Δ ⟶ Γ) :
    Functor.isoWhiskerLeft
        (Cartesian.liftSub (Cartesian.restrictFamily B) (Cartesian.restrictMap σ)).mapElements
        (fiberComparison f) ≪≫
      Cartesian.Homotopy.fiberReindexIso
        (Functor.whiskerLeft (Cartesian.projection (Cartesian.restrictFamily B)).mapElements
          (Cartesian.restrictFamilyMap f)) (Cartesian.generic (Cartesian.restrictFamily B))
          (Cartesian.liftSub (Cartesian.restrictFamily B) (Cartesian.restrictMap σ)) =
    Functor.isoWhiskerLeft (Cartesian.totalComparison (Presheaf.reindex B σ)).inv.mapElements
      (Functor.isoWhiskerLeft (Cartesian.elements (Presheaf.total (Presheaf.reindex B σ)))
        (Presheaf.genericFiberReindexIso f σ)) ≪≫
      fiberComparison (Functor.whiskerLeft σ.mapElements f) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro z
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Subtype.ext
    apply Cartesian.PiElement.ext
    intro y k r
    rfl
theorem map_reindex {Ξ Ω : Cartesian.Context.{u}} {C D : Cartesian.Family Ξ}
    (c : Cartesian.Contractible C) (e : C ≅ D) (σ : Ω ⟶ Ξ) :
    (c.map e).reindex σ = (c.reindex σ).map (Functor.isoWhiskerLeft σ.mapElements e) := by
  apply Cartesian.Contractible.ext rfl
  intro x a y f r
  rfl
theorem converted_fibers {Γ : Presheaf.Context.{1}} {A B : Presheaf.Family Γ}
    {f : A ⟶ B} (E : Presheaf.HomotopyEquivalence f) :
    (Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence E)).fibers =
    ((Cartesian.restrictContractible E.fibers).reindex (Cartesian.totalComparison B).inv).map
      (fiberComparison f) :=
  map_reindex _ _ _
theorem restricted_fibers_reindex {Γ Δ : Presheaf.Context.{u}} {A B : Presheaf.Family Γ}
    {f : A ⟶ B} (E : Presheaf.HomotopyEquivalence f) (σ : Δ ⟶ Γ) :
    Cartesian.restrictContractible (E.reindex σ).fibers =
    ((Cartesian.restrictContractible E.fibers).reindex (Cartesian.restrictMap (Presheaf.liftSub B σ))).map
      (Functor.isoWhiskerLeft (Cartesian.elements (Presheaf.total (Presheaf.reindex B σ)))
        (Presheaf.genericFiberReindexIso f σ)) :=
  (contractible_transport (E.fibers.reindex (Presheaf.liftSub B σ))
    (Presheaf.genericFiberReindexIso f σ)).trans
      (congrArg (fun c => c.map (Functor.isoWhiskerLeft
        (Cartesian.elements (Presheaf.total (Presheaf.reindex B σ)))
        (Presheaf.genericFiberReindexIso f σ)))
        (contractible_reindex E.fibers (Presheaf.liftSub B σ)))
def comparisonBase {Γ Δ : Presheaf.Context.{1}} (B : Presheaf.Family Γ) (σ : Δ ⟶ Γ) :=
  Cartesian.liftSub (Cartesian.restrictFamily B) (Cartesian.restrictMap σ) ≫ (Cartesian.totalComparison B).inv
def leftComparison {Γ Δ : Presheaf.Context.{1}} {A B : Presheaf.Family Γ}
    (f : A ⟶ B) (σ : Δ ⟶ Γ) :=
  Functor.isoWhiskerLeft
    (Cartesian.liftSub (Cartesian.restrictFamily B) (Cartesian.restrictMap σ)).mapElements
    (fiberComparison f) ≪≫
  Cartesian.Homotopy.fiberReindexIso
    (Functor.whiskerLeft (Cartesian.projection (Cartesian.restrictFamily B)).mapElements
      (Cartesian.restrictFamilyMap f)) (Cartesian.generic (Cartesian.restrictFamily B))
      (Cartesian.liftSub (Cartesian.restrictFamily B) (Cartesian.restrictMap σ))
def rightComparison {Γ Δ : Presheaf.Context.{1}} {A B : Presheaf.Family Γ}
    (f : A ⟶ B) (σ : Δ ⟶ Γ) :=
  Functor.isoWhiskerLeft (Cartesian.totalComparison (Presheaf.reindex B σ)).inv.mapElements
    (Functor.isoWhiskerLeft (Cartesian.elements (Presheaf.total (Presheaf.reindex B σ)))
      (Presheaf.genericFiberReindexIso f σ)) ≪≫
  fiberComparison (Functor.whiskerLeft σ.mapElements f)
theorem converted_left {Γ Δ : Presheaf.Context.{1}} {A B : Presheaf.Family Γ}
    {f : A ⟶ B} (E : Presheaf.HomotopyEquivalence f) (σ : Δ ⟶ Γ) :
    ((Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence E)).reindex
      (Cartesian.restrictMap σ)).fibers =
    ((Cartesian.restrictContractible E.fibers).reindex (comparisonBase B σ)).map (leftComparison f σ) := by
  let τ := Cartesian.liftSub (Cartesian.restrictFamily B) (Cartesian.restrictMap σ)
  let k := Cartesian.Homotopy.fiberReindexIso
    (Functor.whiskerLeft (Cartesian.projection (Cartesian.restrictFamily B)).mapElements
      (Cartesian.restrictFamilyMap f)) (Cartesian.generic (Cartesian.restrictFamily B)) τ
  exact (congrArg (fun d => Cartesian.Contractible.map k (d.reindex τ))
    (converted_fibers E)).trans ((Cartesian.restrictContractible E.fibers).reindex_map_comp
      (Cartesian.totalComparison B).inv (fiberComparison f) τ k)
theorem converted_right_step {Γ Δ : Presheaf.Context.{1}} {A B : Presheaf.Family Γ}
    {f : A ⟶ B} (E : Presheaf.HomotopyEquivalence f) (σ : Δ ⟶ Γ) :
    (Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence (E.reindex σ))).fibers =
    Cartesian.Contractible.map (fiberComparison (Functor.whiskerLeft σ.mapElements f))
    ((((Cartesian.restrictContractible E.fibers).reindex (Cartesian.restrictMap (Presheaf.liftSub B σ))).map
      (Functor.isoWhiskerLeft (Cartesian.elements (Presheaf.total (Presheaf.reindex B σ)))
        (Presheaf.genericFiberReindexIso f σ))).reindex (Cartesian.totalComparison (Presheaf.reindex B σ)).inv) :=
  (converted_fibers (f := Functor.whiskerLeft σ.mapElements f) (E.reindex σ)).trans
    (congrArg (fun (d : Cartesian.Contractible
        (Cartesian.restrictFamily (sourceFiber (Functor.whiskerLeft σ.mapElements f)))) =>
      Cartesian.Contractible.map (fiberComparison (Functor.whiskerLeft σ.mapElements f))
      (d.reindex (Cartesian.totalComparison (Presheaf.reindex B σ)).inv))
      (restricted_fibers_reindex E σ))
theorem converted_right {Γ Δ : Presheaf.Context.{1}} {A B : Presheaf.Family Γ}
    {f : A ⟶ B} (E : Presheaf.HomotopyEquivalence f) (σ : Δ ⟶ Γ) :
    (Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence (E.reindex σ))).fibers =
    ((Cartesian.restrictContractible E.fibers).reindex (comparisonBase B σ)).map (rightComparison f σ) :=
  (converted_right_step E σ).trans
    ((Cartesian.restrictContractible E.fibers).reindex_map_comp
      (Cartesian.restrictMap (Presheaf.liftSub B σ))
      (Functor.isoWhiskerLeft (Cartesian.elements (Presheaf.total (Presheaf.reindex B σ)))
        (Presheaf.genericFiberReindexIso f σ))
      (Cartesian.totalComparison (Presheaf.reindex B σ)).inv
      (fiberComparison (Functor.whiskerLeft σ.mapElements f)))
theorem converted_reindex {Γ Δ : Presheaf.Context.{1}} {A B : Presheaf.Family Γ}
    {f : A ⟶ B} (E : Presheaf.HomotopyEquivalence f) (σ : Δ ⟶ Γ) :
    (Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence E)).reindex
      (Cartesian.restrictMap σ) =
    Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence (E.reindex σ)) := by
  apply congrArg Cartesian.HomotopyEquivalence.mk
  exact (converted_left E σ).trans ((congrArg (fun i => Cartesian.Contractible.map i
    ((Cartesian.restrictContractible E.fibers).reindex (comparisonBase B σ)))
    (fiberComparison_reindex f σ)).trans (converted_right E σ).symm)
end Examples.RestrictedGroupNerveComparison.RestrictionNaturality

namespace Examples.RestrictedGroupNerveComparison.RestrictionFamily
open CategoryTheory SquareKit.Cubical
variable {Γ : Presheaf.Context.{1}} (A B : Presheaf.Family Γ)
noncomputable def originalGeneric :=
  (Presheaf.EquivalenceFamilies.equivReindexSections A B
    (Presheaf.projection (Presheaf.EquivalenceFamilies.equiv A B))).symm
      (Presheaf.generic (Presheaf.EquivalenceFamilies.equiv A B))
noncomputable def restrictedSection :=
  (Cartesian.EquivalenceFamilies.equivReindexSections (Cartesian.restrictFamily A)
    (Cartesian.restrictFamily B)
    (Cartesian.restrictMap (Presheaf.projection (Presheaf.EquivalenceFamilies.equiv A B))))
    ⟨Cartesian.restrictFamilyMap (originalGeneric A B).1,
      Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence (originalGeneric A B).2)⟩
noncomputable def comparison :
    Cartesian.restrictFamily (Presheaf.EquivalenceFamilies.equiv A B) ⟶
      Cartesian.EquivalenceFamilies.equiv (Cartesian.restrictFamily A) (Cartesian.restrictFamily B) :=
  Cartesian.EquivalenceFamilies.decodeMap (Cartesian.lam
    (Cartesian.Term.reindex (restrictedSection A B)
      (Cartesian.totalComparison (Presheaf.EquivalenceFamilies.equiv A B)).inv))
theorem originalGeneric_pair (f : A ⟶ B) (E : Presheaf.HomotopyEquivalence f) :
    (⟨Functor.whiskerLeft (Presheaf.pair (A := Presheaf.EquivalenceFamilies.equiv A B) (𝟙 Γ)
        (Presheaf.EquivalenceFamilies.equivSections A B ⟨f,E⟩)).mapElements (originalGeneric A B).1,
      (originalGeneric A B).2.reindex (Presheaf.pair (A := Presheaf.EquivalenceFamilies.equiv A B) (𝟙 Γ)
        (Presheaf.EquivalenceFamilies.equivSections A B ⟨f,E⟩))⟩ :
      Σ k : A ⟶ B, Presheaf.HomotopyEquivalence k) = ⟨f,E⟩ := by
  let q := Presheaf.pair (A := Presheaf.EquivalenceFamilies.equiv A B) (𝟙 Γ) (Presheaf.EquivalenceFamilies.equivSections A B ⟨f,E⟩)
  let S := Presheaf.EquivalenceFamilies.equivReindexSections A B (𝟙 Γ)
  apply S.injective
  have h := Presheaf.EquivalenceFamilies.equivReindexSections_comp A B
    (Presheaf.projection (Presheaf.EquivalenceFamilies.equiv A B)) q
    (originalGeneric A B).1 (originalGeneric A B).2
  have hr := (Presheaf.EquivalenceFamilies.equivReindexSections A B
    (Presheaf.projection (Presheaf.EquivalenceFamilies.equiv A B))).apply_symm_apply
      (Presheaf.generic (Presheaf.EquivalenceFamilies.equiv A B))
  exact (h.trans (congrArg (fun t => Presheaf.Term.reindex t q) hr)).trans
    (Presheaf.EquivalenceFamilies.equivReindexSections_id A B f E).symm
noncomputable def convertData {Ξ : Presheaf.Context.{1}} (A B : Presheaf.Family Ξ)
    (w : Σ k : A ⟶ B, Presheaf.HomotopyEquivalence k) :
    Σ k : Cartesian.restrictFamily A ⟶ Cartesian.restrictFamily B, Cartesian.HomotopyEquivalence k :=
  ⟨Cartesian.restrictFamilyMap w.1,
    Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence w.2)⟩
theorem convertData_reindex {Ξ Ω : Presheaf.Context.{1}} {A B : Presheaf.Family Ξ}
    (f : A ⟶ B) (E : Presheaf.HomotopyEquivalence f) (σ : Ω ⟶ Ξ) :
    (⟨Functor.whiskerLeft (Cartesian.restrictMap σ).mapElements (Cartesian.restrictFamilyMap f),
      (Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence E)).reindex
        (Cartesian.restrictMap σ)⟩ :
      Σ k : Cartesian.restrictFamily (Presheaf.reindex A σ) ⟶ Cartesian.restrictFamily (Presheaf.reindex B σ),
        Cartesian.HomotopyEquivalence k) =
    convertData (Presheaf.reindex A σ) (Presheaf.reindex B σ)
      ⟨Functor.whiskerLeft σ.mapElements f,E.reindex σ⟩ :=
  Sigma.ext rfl (heq_of_eq (RestrictionNaturality.converted_reindex E σ))
theorem comparison_sections (f : A ⟶ B) (E : Presheaf.HomotopyEquivalence f) :
    Cartesian.Term.map (comparison A B)
      (Cartesian.restrictTerm (Presheaf.EquivalenceFamilies.equivSections A B ⟨f,E⟩)) =
      Cartesian.EquivalenceFamilies.equivSections (Cartesian.restrictFamily A) (Cartesian.restrictFamily B)
        ⟨Cartesian.restrictFamilyMap f,
          Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence E)⟩ := by
  let s := Presheaf.EquivalenceFamilies.equivSections A B ⟨f,E⟩
  let q := Presheaf.pair (A := Presheaf.EquivalenceFamilies.equiv A B) (𝟙 Γ) s
  let P := originalGeneric A B
  let D := Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence P.2)
  have hb : Cartesian.Term.map (comparison A B) (Cartesian.restrictTerm s) =
      Cartesian.Term.reindex (restrictedSection A B) (Cartesian.restrictMap q) := by
    apply Cartesian.Term.ext
    intro x
    rfl
  have hc := Cartesian.EquivalenceFamilies.equivReindexSections_comp
    (Cartesian.restrictFamily A) (Cartesian.restrictFamily B)
    (Cartesian.restrictMap (Presheaf.projection (Presheaf.EquivalenceFamilies.equiv A B)))
    (Cartesian.restrictMap q) (Cartesian.restrictFamilyMap P.1) D
  have hd : (⟨Functor.whiskerLeft (Cartesian.restrictMap q).mapElements (Cartesian.restrictFamilyMap P.1),
      D.reindex (Cartesian.restrictMap q)⟩ :
      Σ k : Cartesian.restrictFamily A ⟶ Cartesian.restrictFamily B, Cartesian.HomotopyEquivalence k) =
      convertData A B ⟨f,E⟩ := by
    exact (convertData_reindex P.1 P.2 q).trans
      (congrArg (convertData A B) (originalGeneric_pair A B f E))
  exact hb.trans (hc.trans ((congrArg
    (Cartesian.EquivalenceFamilies.equivReindexSections (Cartesian.restrictFamily A)
      (Cartesian.restrictFamily B) (𝟙 (Cartesian.restrict Γ))) hd).trans
      (Cartesian.EquivalenceFamilies.equivReindexSections_id (Cartesian.restrictFamily A)
        (Cartesian.restrictFamily B) (Cartesian.restrictFamilyMap f)
        (Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence E)))))
end Examples.RestrictedGroupNerveComparison.RestrictionFamily

namespace Examples.RestrictedGroupNerveComparison.RestrictionPointed
open CategoryTheory SquareKit.Cubical
variable {Γ : Presheaf.Context.{1}} {A B : Presheaf.Family Γ}
theorem generic_over {Ξ Ω : Cartesian.Context.{1}} (C D : Cartesian.Family Ξ)
    (σ : Ω ⟶ Ξ) (R : Σ f : Cartesian.reindex C σ ⟶ Cartesian.reindex D σ,
      Cartesian.HomotopyEquivalence f) :
    let q := Cartesian.pair (A := Cartesian.EquivalenceFamilies.equiv C D) σ
      (Cartesian.EquivalenceFamilies.equivReindexSections C D σ R)
    (⟨Functor.whiskerLeft q.mapElements
        (Cartesian.StructureIdentity.Native.genericEquivalence C D).1,
      (Cartesian.StructureIdentity.Native.genericEquivalence C D).2.reindex q⟩ :
      Σ f : Cartesian.reindex C σ ⟶ Cartesian.reindex D σ,
        Cartesian.HomotopyEquivalence f) = R := by
  let q := Cartesian.pair (A := Cartesian.EquivalenceFamilies.equiv C D) σ
    (Cartesian.EquivalenceFamilies.equivReindexSections C D σ R)
  have h := Cartesian.StructureIdentity.Native.equivReindexSections_symm_reindex C D
    (Cartesian.projection (Cartesian.EquivalenceFamilies.equiv C D)) q
    (Cartesian.generic (Cartesian.EquivalenceFamilies.equiv C D))
  exact h.symm.trans (Equiv.symm_apply_apply _ R)
theorem forward (x : (Cartesian.restrict Γ).Elements)
    (z : (Cartesian.restrictFamily (Presheaf.EquivalenceFamilies.equiv A B)).obj x)
    (a : (Cartesian.restrictFamily A).obj x) :
    (Cartesian.StructureIdentity.Native.genericEquivalence
      (Cartesian.restrictFamily A) (Cartesian.restrictFamily B)).1.app
        (Cartesian.extendObj _ x ((RestrictionFamily.comparison A B).app x z)) a =
    (Presheaf.StructureIdentity.Native.genericEquivalence A B).1.app
      (Presheaf.extendObj _ ((Cartesian.elements Γ).obj x) z) a := by
  let π := Presheaf.projection (Presheaf.EquivalenceFamilies.equiv A B)
  let P := RestrictionFamily.originalGeneric A B
  let R := RestrictionFamily.convertData (Presheaf.reindex A π) (Presheaf.reindex B π) P
  have h := generic_over (Cartesian.restrictFamily A) (Cartesian.restrictFamily B)
    (Cartesian.restrictMap π) R
  have hf := congrArg Sigma.fst h
  exact congrArg (fun k => k.app
    ((Cartesian.totalComparison (Presheaf.EquivalenceFamilies.equiv A B)).inv.mapElements.obj
      (Cartesian.extendObj _ x z)) a) hf

variable (s : Presheaf.Term A) (t : Presheaf.Term B)
noncomputable def fieldsIso :
    Cartesian.reindex
      (Cartesian.restrictFamily (Presheaf.StructureIdentity.Native.equivalenceFields .carrier s t))
      (Cartesian.totalComparison (Presheaf.EquivalenceFamilies.equiv A B)).inv ≅
    Cartesian.reindex
      (Cartesian.StructureIdentity.Native.equivalenceFields .carrier
        (Cartesian.restrictTerm s) (Cartesian.restrictTerm t))
      (Cartesian.PiDomain.baseMap (RestrictionFamily.comparison A B)) := by
  let C := Presheaf.EquivalenceFamilies.equiv A B
  let π := Presheaf.projection C
  let ρ := (Cartesian.totalComparison C).inv
  let C' := Cartesian.EquivalenceFamilies.equiv (Cartesian.restrictFamily A) (Cartesian.restrictFamily B)
  let κ := Cartesian.PiDomain.baseMap (RestrictionFamily.comparison A B)
  let π' := Cartesian.projection C'
  let a := Presheaf.Term.map (Presheaf.StructureIdentity.Native.genericEquivalence A B).1
    (Presheaf.StructureIdentity.Native.reindexTerm .carrier s π)
  let b := Presheaf.StructureIdentity.Native.reindexTerm .carrier t π
  let a' := Cartesian.Term.map (Cartesian.StructureIdentity.Native.genericEquivalence
    (Cartesian.restrictFamily A) (Cartesian.restrictFamily B)).1
    (Cartesian.StructureIdentity.Native.reindexTerm .carrier (Cartesian.restrictTerm s) π')
  let b' := Cartesian.StructureIdentity.Native.reindexTerm .carrier (Cartesian.restrictTerm t) π'
  let i := Functor.isoWhiskerLeft ρ.mapElements
    (Cartesian.homogeneousIso (Presheaf.reindex B π) a b)
  let j := Cartesian.EquivalenceFamilies.homogeneousReindexIso
    (Cartesian.restrictFamily (Presheaf.reindex B π))
    (Cartesian.restrictTerm a) (Cartesian.restrictTerm b) ρ
  let k := Cartesian.EquivalenceFamilies.homogeneousReindexIso
    (Cartesian.reindex (Cartesian.restrictFamily B) π') a' b' κ
  have ha : Cartesian.Term.reindex (Cartesian.restrictTerm a) ρ =
      Cartesian.Term.reindex a' κ := by
    apply Cartesian.Term.ext
    intro x
    exact (forward ((Cartesian.projection (Cartesian.restrictFamily C)).mapElements.obj x)
      x.val.2 (s.val ((Cartesian.elements Γ).obj
        ((Cartesian.projection (Cartesian.restrictFamily C)).mapElements.obj x)))).symm
  have hb : Cartesian.Term.reindex (Cartesian.restrictTerm b) ρ =
      Cartesian.Term.reindex b' κ := rfl
  exact i ≪≫ j ≪≫ eqToIso (congrArg₂ (Cartesian.homogeneousPath _) ha hb) ≪≫ k.symm
noncomputable def comparison :
    Cartesian.restrictFamily (Presheaf.StructureIdentity.Native.equivalences .carrier s t) ⟶
      Cartesian.StructureIdentity.Native.equivalences .carrier
        (Cartesian.restrictTerm s) (Cartesian.restrictTerm t) :=
  (Cartesian.sigmaComparison (Presheaf.EquivalenceFamilies.equiv A B)
    (Presheaf.StructureIdentity.Native.equivalenceFields .carrier s t)).hom ≫
  (Cartesian.Homotopy.sigmaSecondIso _ (fieldsIso s t)).hom ≫
  Cartesian.PiDomain.sigmaMap (RestrictionFamily.comparison A B)
    (Cartesian.StructureIdentity.Native.equivalenceFields .carrier
      (Cartesian.restrictTerm s) (Cartesian.restrictTerm t))
end Examples.RestrictedGroupNerveComparison.RestrictionPointed

namespace Examples.RestrictedGroupNerveComparison.RestrictionPointed
open CategoryTheory SquareKit.Cubical
variable {Γ : Presheaf.Context.{1}} {A B : Presheaf.Family Γ}
variable (s : Presheaf.Term A) (t : Presheaf.Term B)
theorem cast_path_val {Ξ : Cartesian.Context.{1}} {C : Cartesian.Family Ξ}
    {a b c d : Cartesian.Term C} (ha : a = c) (hb : b = d)
    (x : Ξ.Elements) (p : (Cartesian.homogeneousPath C a b).obj x) :
    ((eqToIso (congrArg₂ (Cartesian.homogeneousPath C) ha hb)).hom.app x p).val = p.val := by
  cases ha
  cases hb
  rfl
def targetValue {x y : (Cartesian.restrict Γ).Elements}
    (q : (Cartesian.StructureIdentity.Native.equivalences .carrier
      (Cartesian.restrictTerm s) (Cartesian.restrictTerm t)).obj x)
    (g : x ⟶ y) (r : (Cartesian.interval (Cartesian.restrict Γ)).obj y) :
    (Cartesian.restrictFamily B).obj y :=
  q.2.val.val (Cartesian.extendHom _ g q.1) r
theorem comparison_fst {x : (Cartesian.restrict Γ).Elements}
    (z : (Cartesian.restrictFamily (Presheaf.StructureIdentity.Native.equivalences .carrier s t)).obj x) :
    ((comparison s t).app x z).1 = (RestrictionFamily.comparison A B).app x z.1 := rfl
theorem targetValue_extend {x y : (Cartesian.restrict Γ).Elements}
    (q : (Cartesian.StructureIdentity.Native.equivalences .carrier
      (Cartesian.restrictTerm s) (Cartesian.restrictTerm t)).obj x)
    (g : x ⟶ y) (r : (Cartesian.interval (Cartesian.restrict Γ)).obj y)
    (c : (Cartesian.EquivalenceFamilies.equiv (Cartesian.restrictFamily A)
      (Cartesian.restrictFamily B)).obj y)
    (h : (Cartesian.EquivalenceFamilies.equiv (Cartesian.restrictFamily A)
      (Cartesian.restrictFamily B)).map g q.1 = c) :
    targetValue s t q g r = q.2.val.val
      (Cartesian.extendAlong _ g h) r :=
  Cartesian.Homotopy.homogeneous_eval_extend (B := Cartesian.restrictFamily B) g q.1 c h q.2.val r
theorem sigma_value {C : Cartesian.Family (Cartesian.restrict Γ)}
    (f : C ⟶ Cartesian.EquivalenceFamilies.equiv (Cartesian.restrictFamily A) (Cartesian.restrictFamily B))
    {x y : (Cartesian.restrict Γ).Elements} (z : C.obj x)
    (p : (Cartesian.StructureIdentity.Native.equivalenceFields .carrier
      (Cartesian.restrictTerm s) (Cartesian.restrictTerm t)).obj
        (Cartesian.extendObj _ x (f.app x z)))
    (g : x ⟶ y) (r : (Cartesian.interval (Cartesian.restrict Γ)).obj y) :
    targetValue s t ⟨f.app x z,p⟩ g r =
      p.val.val ((Cartesian.PiDomain.baseMap f).mapElements.map (Cartesian.extendHom C g z)) r := by
  exact Cartesian.Homotopy.homogeneous_eval_extend (B := Cartesian.restrictFamily B)
    g (f.app x z) (f.app y (C.map g z)) (f.naturality_apply g z).symm p.val r
set_option backward.isDefEq.respectTransparency false in
theorem comparison_value {x y : (Cartesian.restrict Γ).Elements}
    (z : (Cartesian.restrictFamily (Presheaf.StructureIdentity.Native.equivalences .carrier s t)).obj x)
    (g : x ⟶ y) (r : (Cartesian.interval (Cartesian.restrict Γ)).obj y) :
    targetValue s t ((comparison s t).app x z) g r =
    z.2.val.val (Presheaf.extendHom (Presheaf.EquivalenceFamilies.equiv A B)
      ((Cartesian.elements Γ).map g) z.1) (ULift.up (Cartesian.inclusion.map r.down)) := by
  let C := Cartesian.restrictFamily (Presheaf.EquivalenceFamilies.equiv A B)
  let C' := Cartesian.EquivalenceFamilies.equiv (Cartesian.restrictFamily A) (Cartesian.restrictFamily B)
  let f := RestrictionFamily.comparison A B
  let κ := Cartesian.PiDomain.baseMap f
  let h := Cartesian.extendHom C g z.1
  have step := sigma_value s t f z.1
    ((fieldsIso s t).hom.app (Cartesian.extendObj C x z.1) z.2) g r
  refine step.trans ?_
  change (((fieldsIso s t).hom.app (Cartesian.extendObj C x z.1) z.2).val.val
    (κ.mapElements.map h) r) = _
  dsimp only [fieldsIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  change Cartesian.piInverseValue
    (A := Cartesian.interval (Cartesian.total C'))
    (B := Cartesian.intervalCoefficient (Cartesian.reindex (Cartesian.restrictFamily B)
      (Cartesian.projection C'))) κ _ (κ.mapElements.map h) r = _
  erw [Cartesian.piInverseValue_map]
  erw [cast_path_val]
  rfl
  all_goals first
    | rfl
    | apply Cartesian.Term.ext
      intro w
      exact (forward ((Cartesian.projection C).mapElements.obj w) w.val.2
        (s.val ((Cartesian.elements Γ).obj ((Cartesian.projection C).mapElements.obj w)))).symm

noncomputable def sourceEndpoint (f : A ⟶ B) (E : Presheaf.HomotopyEquivalence f)
    (P : Presheaf.Term (Presheaf.homogeneousPath B (Presheaf.Term.map f s) t)) :=
  Presheaf.sigmaIntro (Presheaf.EquivalenceFamilies.equivSections A B ⟨f,E⟩)
    (Presheaf.Term.map (Presheaf.StructureIdentity.Native.suppliedEquivalenceFiberIso
      .carrier f E s t).inv P)
theorem source_eval_extend {Ξ : Presheaf.Context.{1}} {C D : Presheaf.Family Ξ}
    {x y : Ξ.Elements} (g : x ⟶ y) (a : C.obj x) (a' : C.obj y)
    (ha : C.map g a = a')
    (p : Presheaf.PiElement (Presheaf.interval (Presheaf.total C))
      (Presheaf.reindex (Presheaf.reindex D (Presheaf.projection C))
        (Presheaf.projection (Presheaf.interval (Presheaf.total C))))
      (Presheaf.extendObj C x a)) (r : (Presheaf.interval Ξ).obj y) :
    p.val (Presheaf.extendHom C g a) r = p.val (Presheaf.extendAlong C g ha) r := by
  subst a'
  rfl
theorem sourceEndpoint_eval (f : A ⟶ B) (E : Presheaf.HomotopyEquivalence f)
    (P : Presheaf.Term (Presheaf.homogeneousPath B (Presheaf.Term.map f s) t))
    {x y : Γ.Elements} (g : x ⟶ y) (r : (Presheaf.interval Γ).obj y) :
    ((sourceEndpoint s t f E P).val x).2.val.val
      (Presheaf.extendHom (Presheaf.EquivalenceFamilies.equiv A B) g
        ((sourceEndpoint s t f E P).val x).1) r = (P.val x).val.val g r := by
  refine (source_eval_extend (D := B) g _ _
    ((Presheaf.EquivalenceFamilies.equivSections A B ⟨f,E⟩).property g)
    ((sourceEndpoint s t f E P).val x).2.val r).trans ?_
  exact Presheaf.piInverseValue_map
    (A := Presheaf.interval (Presheaf.total (Presheaf.EquivalenceFamilies.equiv A B)))
    (B := Presheaf.reindex (Presheaf.reindex B (Presheaf.projection (Presheaf.EquivalenceFamilies.equiv A B)))
      (Presheaf.projection (Presheaf.interval (Presheaf.total (Presheaf.EquivalenceFamilies.equiv A B)))))
    (Presheaf.pair (𝟙 Γ) (Presheaf.EquivalenceFamilies.equivSections A B ⟨f,E⟩)) _ g r

theorem comparison_sections (f : A ⟶ B) (E : Presheaf.HomotopyEquivalence f)
    (P : Presheaf.Term (Presheaf.homogeneousPath B (Presheaf.Term.map f s) t)) :
    Cartesian.Term.map (comparison s t) (Cartesian.restrictTerm (sourceEndpoint s t f E P)) =
      Pointed.Correction.FullPointed.endpoint (Cartesian.restrictTerm s) (Cartesian.restrictTerm t)
        (Cartesian.restrictFamilyMap f)
        (Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence E))
        (Cartesian.homogeneousTerm P) := by
  apply Cartesian.Term.ext
  intro x
  apply Pointed.Correction.FullPointed.element_ext (Cartesian.restrictTerm s) (Cartesian.restrictTerm t)
  · exact congrArg (fun v => v.val x) (RestrictionFamily.comparison_sections A B f E)
  · intro y g r
    exact (comparison_value s t ((Cartesian.restrictTerm (sourceEndpoint s t f E P)).val x) g r).trans
      ((sourceEndpoint_eval s t f E P ((Cartesian.elements Γ).map g)
        (ULift.up (Cartesian.inclusion.map r.down))).trans
        (Pointed.Correction.FullPointed.endpoint_eval (Cartesian.restrictTerm s) (Cartesian.restrictTerm t)
          (Cartesian.restrictFamilyMap f)
          (Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence E))
          (Cartesian.homogeneousTerm P) g r).symm)
end Examples.RestrictedGroupNerveComparison.RestrictionPointed

namespace Examples.RestrictedGroupNerveComparison.NativeConjugation
open CategoryTheory SquareKit.Cubical.Cartesian SquareKit.Cubical.Cartesian.Glue
universe u
theorem genericFiberIntro_input_reindex {Γ Δ Θ : Context.{u}} {A B : Family Γ}
    (f : A ⟶ B) (σ : Δ ⟶ Γ) (ρ : Θ ⟶ total (reindex B σ))
    (a : Term (reindex A (ρ ≫ liftSub B σ ≫ projection B)))
    (p : Term (homogeneousPath (reindex B (ρ ≫ liftSub B σ ≫ projection B))
      (Term.map (Functor.whiskerLeft (ρ ≫ liftSub B σ ≫ projection B).mapElements f) a)
      (Term.reindex (generic B) (ρ ≫ liftSub B σ)))) :
    Term.map (Functor.whiskerLeft ρ.mapElements (genericFiberReindexIso f σ).hom)
      (genericFiberIntro f (ρ ≫ liftSub B σ) a p) =
    genericFiberIntro (A := reindex A σ) (B := reindex B σ)
      (Functor.whiskerLeft σ.mapElements f) ρ a p := by
  let z := genericFiberIntro f (ρ ≫ liftSub B σ) a p
  let w := Term.map (Functor.whiskerLeft ρ.mapElements (genericFiberReindexIso f σ).hom) z
  have hp : genericFiberPath (A := reindex A σ) (B := reindex B σ)
      (Functor.whiskerLeft σ.mapElements f) ρ w = p :=
    (genericFiberPath_input_reindex f σ ρ z).trans (genericFiberPath_intro (A := A) (B := B) f (ρ ≫ liftSub B σ) a p)
  let g := Functor.whiskerLeft σ.mapElements f
  have hq := genericFiberPath_intro (A := reindex A σ) (B := reindex B σ) g ρ a p
  exact generic_fiber_term_ext (A := reindex A σ) (B := reindex B σ) g ρ w
    (genericFiberIntro g ρ a p) rfl (heq_of_eq (hp.trans hq.symm))

open EquivalenceIsoTransport
variable {Γ Δ Θ : Context.{u}} {A A' B B' : Family Γ}
  (i : A' ≅ A) (j : B ≅ B') (f : A ⟶ B)
private theorem fiberIso_apply (ρ : Δ ⟶ total B') (z : Term (reindex (oldFiber j f) ρ)) :
    Term.map (Functor.whiskerLeft ρ.mapElements (fiberIso i j f).hom) z = forward i j f ρ z :=
  (forward_natural i j f (projection (oldFiber j f)) (pair ρ z) (generic (oldFiber j f))).symm

private theorem forward_input_reindex (σ : Δ ⟶ Γ) (ρ : Θ ⟶ total (reindex B' σ))
    (z : Term (reindex (oldFiber j f) (ρ ≫ liftSub B' σ))) :
    forward (Functor.isoWhiskerLeft σ.mapElements i) (Functor.isoWhiskerLeft σ.mapElements j)
      (Functor.whiskerLeft σ.mapElements f) ρ
      (Term.map (Functor.whiskerLeft (ρ ≫ targetSub (Functor.isoWhiskerLeft σ.mapElements j)).mapElements
        (genericFiberReindexIso f σ).hom) z) =
    Term.map (Functor.whiskerLeft ρ.mapElements (genericFiberReindexIso (conjugate i j f) σ).hom)
      (forward i j f (ρ ≫ liftSub B' σ) z) := by
  let a := Term.map (Functor.whiskerLeft (ρ ≫ liftSub B' σ ≫ projection B').mapElements i.inv)
    (genericFiberFst f (ρ ≫ liftSub B' σ ≫ targetSub j) z)
  let p := forwardPath i j f (ρ ≫ liftSub B' σ) z
  have h := genericFiberIntro_input_reindex (conjugate i j f) σ ρ a p
  apply Eq.trans ?_ h.symm
  apply genericFiberIntro_congr
  · rfl
  · apply heq_of_pathApp_eq
    apply Term.ext
    intro x
    rfl

/-- The fiber presentation used for conjugation commutes with input substitution. -/
theorem fiberIso_reindex (σ : Δ ⟶ Γ) :
    Functor.isoWhiskerLeft (liftSub B' σ).mapElements (fiberIso i j f) ≪≫
      genericFiberReindexIso (conjugate i j f) σ =
    Functor.isoWhiskerLeft (targetSub (Functor.isoWhiskerLeft σ.mapElements j)).mapElements
      (genericFiberReindexIso f σ) ≪≫
      fiberIso (Functor.isoWhiskerLeft σ.mapElements i) (Functor.isoWhiskerLeft σ.mapElements j)
        (Functor.whiskerLeft σ.mapElements f) := by
  let C := reindex (oldFiber j f) (liftSub B' σ)
  let ρ := projection C
  let z := generic C
  let m := Functor.whiskerLeft ρ.mapElements (genericFiberReindexIso (conjugate i j f) σ).hom
  let n := Functor.whiskerLeft (ρ ≫ targetSub (Functor.isoWhiskerLeft σ.mapElements j)).mapElements
    (genericFiberReindexIso f σ).hom
  have h₀ := congrArg (Term.map m) (fiberIso_apply i j f (ρ ≫ liftSub B' σ) z)
  have h₁ := forward_input_reindex i j f σ ρ z
  have h₂ := fiberIso_apply (Functor.isoWhiskerLeft σ.mapElements i)
    (Functor.isoWhiskerLeft σ.mapElements j) (Functor.whiskerLeft σ.mapElements f) ρ
    (Term.map n z)
  have h := h₀.trans (h₁.symm.trans h₂.symm)
  apply Iso.ext
  ext x c
  exact congrArg (fun t => t.val (extendObj C x c)) h


theorem map_trans {Ξ : Context.{u}} {C D F : Family Ξ}
    (c : Contractible C) (e : C ≅ D) (d : D ≅ F) :
    Contractible.map d (Contractible.map e c) = Contractible.map (e ≪≫ d) c := by
  apply Contractible.ext rfl
  intro x a y k r
  rfl

theorem reindex_map_comp {Ξ Ω Λ : Context.{u}} {C : Family Ξ} {D : Family Ω} {F : Family Λ}
    (c : Contractible C) (σ : Ω ⟶ Ξ) (e : reindex C σ ≅ D)
    (τ : Λ ⟶ Ω) (d : reindex D τ ≅ F) :
    Contractible.map d ((Contractible.map e (c.reindex σ)).reindex τ) =
    Contractible.map (Functor.isoWhiskerLeft τ.mapElements e ≪≫ d) (c.reindex (τ ≫ σ)) := by
  rw [RestrictionNaturality.map_reindex, map_trans]
  rfl

theorem conjugateIso_reindex {f : A ⟶ B} (E : HomotopyEquivalence f)
    (i : A' ≅ A) (j : B ≅ B') (σ : Δ ⟶ Γ) :
    (E.conjugateIso i j).reindex σ =
      (E.reindex σ).conjugateIso (Functor.isoWhiskerLeft σ.mapElements i)
        (Functor.isoWhiskerLeft σ.mapElements j) := by
  apply congrArg HomotopyEquivalence.mk
  have hl := reindex_map_comp E.fibers (targetSub j)
    (fiberIso i j f) (liftSub B' σ)
    (genericFiberReindexIso (i.hom ≫ f ≫ j.hom) σ)
  have hr := reindex_map_comp E.fibers (liftSub B σ) (genericFiberReindexIso f σ)
    (targetSub (Functor.isoWhiskerLeft σ.mapElements j))
    (fiberIso (Functor.isoWhiskerLeft σ.mapElements i)
      (Functor.isoWhiskerLeft σ.mapElements j) (Functor.whiskerLeft σ.mapElements f))
  exact hl.trans ((congrArg (fun e =>
    Contractible.map e (E.fibers.reindex (liftSub B' σ ≫ targetSub j)))
      (fiberIso_reindex i j f σ)).trans hr.symm)

end Examples.RestrictedGroupNerveComparison.NativeConjugation

namespace Examples.RestrictedGroupNerveComparison.NativeConjugationFamily
open CategoryTheory SquareKit.Cubical.Cartesian
universe u
variable {Γ : Context.{u+1}} {A A' B B' : Family Γ}
  (i : A' ≅ A) (j : B ≅ B')
noncomputable def mappedSection :=
  let π := projection (EquivalenceFamilies.equiv A B)
  let P := StructureIdentity.Native.genericEquivalence A B
  EquivalenceFamilies.equivReindexSections A' B' π
    ⟨_,P.2.conjugateIso (Functor.isoWhiskerLeft π.mapElements i)
      (Functor.isoWhiskerLeft π.mapElements j)⟩
noncomputable def comparison : EquivalenceFamilies.equiv A B ⟶ EquivalenceFamilies.equiv A' B' :=
  EquivalenceFamilies.decodeMap (lam (mappedSection i j))
noncomputable def conjugateData (P : Σ f : A ⟶ B, HomotopyEquivalence f) :
    Σ f : A' ⟶ B', HomotopyEquivalence f := ⟨_,P.2.conjugateIso i j⟩
theorem generic_pair (f : A ⟶ B) (E : HomotopyEquivalence f) :
    let q := pair (A := EquivalenceFamilies.equiv A B) (𝟙 Γ)
      (EquivalenceFamilies.equivSections A B ⟨f,E⟩)
    (⟨Functor.whiskerLeft q.mapElements (StructureIdentity.Native.genericEquivalence A B).1,
      (StructureIdentity.Native.genericEquivalence A B).2.reindex q⟩ :
      Σ f : A ⟶ B, HomotopyEquivalence f) = ⟨f,E⟩ :=
  StructureIdentity.Native.genericEquivalence_at A B f E
theorem comparison_sections (f : A ⟶ B) (E : HomotopyEquivalence f) :
    Term.map (comparison i j) (EquivalenceFamilies.equivSections A B ⟨f,E⟩) =
      EquivalenceFamilies.equivSections A' B' (conjugateData i j ⟨f,E⟩) := by
  let C := EquivalenceFamilies.equiv A B
  let π := projection C
  let q := pair (A := C) (𝟙 Γ) (EquivalenceFamilies.equivSections A B ⟨f,E⟩)
  let P := StructureIdentity.Native.genericEquivalence A B
  let i' := Functor.isoWhiskerLeft π.mapElements i
  let j' := Functor.isoWhiskerLeft π.mapElements j
  have hc := EquivalenceFamilies.equivReindexSections_comp A' B' π q
    (i'.hom ≫ P.1 ≫ j'.hom) (P.2.conjugateIso i' j')
  have hd : (⟨Functor.whiskerLeft q.mapElements (i'.hom ≫ P.1 ≫ j'.hom),
      (P.2.conjugateIso i' j').reindex q⟩ : Σ k : A' ⟶ B', HomotopyEquivalence k) =
      conjugateData i j ⟨f,E⟩ := by
    have he : (⟨Functor.whiskerLeft q.mapElements (i'.hom ≫ P.1 ≫ j'.hom),
        (P.2.conjugateIso i' j').reindex q⟩ : Σ k : A' ⟶ B', HomotopyEquivalence k) =
        conjugateData i j ⟨Functor.whiskerLeft q.mapElements P.1,P.2.reindex q⟩ :=
      Sigma.ext rfl (heq_of_eq (NativeConjugation.conjugateIso_reindex P.2 i' j' q))
    exact he.trans (congrArg (conjugateData i j) (generic_pair f E))
  exact hc.trans ((congrArg (EquivalenceFamilies.equivReindexSections A' B' (𝟙 Γ)) hd).trans
    (EquivalenceFamilies.equivReindexSections_id A' B' _ _))
theorem generic_forward :
    Functor.whiskerLeft (PiDomain.baseMap (comparison i j)).mapElements
      (StructureIdentity.Native.genericEquivalence A' B').1 =
    (Functor.isoWhiskerLeft (projection (EquivalenceFamilies.equiv A B)).mapElements i).hom ≫
      (StructureIdentity.Native.genericEquivalence A B).1 ≫
      (Functor.isoWhiskerLeft (projection (EquivalenceFamilies.equiv A B)).mapElements j).hom := by
  let C := EquivalenceFamilies.equiv A B
  let C' := EquivalenceFamilies.equiv A' B'
  let κ := PiDomain.baseMap (comparison i j)
  let π := projection C
  let P := StructureIdentity.Native.genericEquivalence A B
  let R := conjugateData (Functor.isoWhiskerLeft π.mapElements i)
    (Functor.isoWhiskerLeft π.mapElements j) P
  have h := StructureIdentity.Native.equivReindexSections_symm_reindex A' B'
    (projection C') κ (generic C')
  have hb : (⟨Functor.whiskerLeft κ.mapElements (StructureIdentity.Native.genericEquivalence A' B').1,
      (StructureIdentity.Native.genericEquivalence A' B').2.reindex κ⟩ :
      Σ f : reindex A' π ⟶ reindex B' π, HomotopyEquivalence f) = R := by
    exact h.symm.trans (Equiv.symm_apply_apply (EquivalenceFamilies.equivReindexSections A' B' π) R)
  exact congrArg Sigma.fst hb

variable (s : Term A) (t : Term B)
noncomputable def fieldsIso :
    StructureIdentity.Native.equivalenceFields .carrier s t ≅
    reindex (StructureIdentity.Native.equivalenceFields .carrier
      (Term.map i.inv s) (Term.map j.hom t)) (PiDomain.baseMap (comparison i j)) := by
  let C := EquivalenceFamilies.equiv A B
  let C' := EquivalenceFamilies.equiv A' B'
  let π := projection C
  let π' := projection C'
  let κ := PiDomain.baseMap (comparison i j)
  let P := StructureIdentity.Native.genericEquivalence A B
  let Q := StructureIdentity.Native.genericEquivalence A' B'
  let a := Term.map P.1 (Term.reindex s π)
  let b := Term.reindex t π
  let a' := Term.map Q.1 (Term.reindex (Term.map i.inv s) π')
  let b' := Term.reindex (Term.map j.hom t) π'
  let e := Functor.isoWhiskerLeft π.mapElements j
  let k := EquivalenceFamilies.homogeneousReindexIso (reindex B' π') a' b' κ
  have ha : Term.map e.hom a = Term.reindex a' κ := by
    apply Term.ext
    intro x
    have h := congrArg (fun f => f.app x ((Term.reindex (Term.map i.inv s) π).val x))
      (generic_forward i j)
    exact (h.trans (congrArg (fun z => j.hom.app (π.mapElements.obj x) (P.1.app x z))
      (i.inv_hom_id_app_apply (π.mapElements.obj x) (s.val (π.mapElements.obj x))))).symm
  exact homogeneousIsoMap e a b ≪≫ Pointed.endpointChangeIso ha rfl ≪≫ k.symm

noncomputable def pointedComparison :
    StructureIdentity.Native.equivalences .carrier s t ⟶
    StructureIdentity.Native.equivalences .carrier (Term.map i.inv s) (Term.map j.hom t) :=
  (Homotopy.sigmaSecondIso _ (fieldsIso i j s t)).hom ≫
    PiDomain.sigmaMap (comparison i j)
      (StructureIdentity.Native.equivalenceFields .carrier (Term.map i.inv s) (Term.map j.hom t))
theorem point_left (f : A ⟶ B) :
    Term.map (i.hom ≫ f ≫ j.hom) (Term.map i.inv s) = Term.map j.hom (Term.map f s) := by
  apply Term.ext
  intro x
  exact congrArg (fun a => j.hom.app x (f.app x a)) (i.inv_hom_id_app_apply x (s.val x))
noncomputable def preservation (f : A ⟶ B)
    (P : Term (homogeneousPath B (Term.map f s) t)) :
    Term (homogeneousPath B' (Term.map (i.hom ≫ f ≫ j.hom) (Term.map i.inv s)) (Term.map j.hom t)) :=
  Term.map (Pointed.endpointChangeIso (point_left i j s f).symm rfl).hom
    (homogeneousPathMap j.hom P)

theorem sigma_value {C : Family Γ} (f : C ⟶ EquivalenceFamilies.equiv A' B')
    {x y : Γ.Elements} (z : C.obj x)
    (p : (StructureIdentity.Native.equivalenceFields .carrier
      (Term.map i.inv s) (Term.map j.hom t)).obj (extendObj _ x (f.app x z)))
    (g : x ⟶ y) (r : (interval Γ).obj y) :
    p.val.val (extendHom _ g (f.app x z)) r =
      p.val.val ((PiDomain.baseMap f).mapElements.map (extendHom C g z)) r :=
  Homotopy.homogeneous_eval_extend (B := B') g (f.app x z)
    (f.app y (C.map g z)) (f.naturality_apply g z).symm p.val r

set_option backward.isDefEq.respectTransparency false in
theorem pointed_value {x y : Γ.Elements}
    (z : (StructureIdentity.Native.equivalences .carrier s t).obj x)
    (g : x ⟶ y) (r : (interval Γ).obj y) :
    (((pointedComparison i j s t).app x z).2).val.val
      (extendHom _ g ((pointedComparison i j s t).app x z).1) r =
    j.hom.app y (z.2.val.val (extendHom _ g z.1) r) := by
  let C := EquivalenceFamilies.equiv A B
  let C' := EquivalenceFamilies.equiv A' B'
  let κ := PiDomain.baseMap (comparison i j)
  let h := extendHom C g z.1
  have step := sigma_value i j s t (comparison i j) z.1
    ((fieldsIso i j s t).hom.app (extendObj C x z.1) z.2) g r
  refine step.trans ?_
  change (((fieldsIso i j s t).hom.app (extendObj C x z.1) z.2).val.val
    (κ.mapElements.map h) r) = _
  dsimp only [fieldsIso, Iso.trans_hom]
  change piInverseValue (A := interval (total C'))
    (B := intervalCoefficient (reindex B' (projection C'))) κ _ (κ.mapElements.map h) r = _
  erw [piInverseValue_map]
  rfl

theorem preservation_value (f : A ⟶ B) (P : Term (homogeneousPath B (Term.map f s) t))
    {x y : Γ.Elements} (g : x ⟶ y) (r : (interval Γ).obj y) :
    ((preservation i j s t f P).val x).val.val g r = j.hom.app y ((P.val x).val.val g r) := by
  change j.hom.app y ((pathApp P).val (extendObj (interval Γ) y r)) = _
  exact congrArg (j.hom.app y) (Pointed.Correction.FullPointed.path_value P g r).symm

set_option backward.isDefEq.respectTransparency false in
theorem pointed_sections (f : A ⟶ B) (E : HomotopyEquivalence f)
    (P : Term (homogeneousPath B (Term.map f s) t)) :
    Term.map (pointedComparison i j s t) (Pointed.Correction.FullPointed.endpoint s t f E P) =
      Pointed.Correction.FullPointed.endpoint (Term.map i.inv s) (Term.map j.hom t)
        (i.hom ≫ f ≫ j.hom) (E.conjugateIso i j) (preservation i j s t f P) := by
  apply Term.ext
  intro x
  apply Pointed.Correction.FullPointed.element_ext
  · exact congrArg (fun t => t.val x) (comparison_sections i j f E)
  · intro y g r
    exact (pointed_value i j s t _ g r).trans
      ((congrArg (j.hom.app y) (Pointed.Correction.FullPointed.endpoint_eval s t f E P g r)).trans
        ((preservation_value i j s t f P g r).symm.trans
          (Pointed.Correction.FullPointed.endpoint_eval (Term.map i.inv s) (Term.map j.hom t)
            (i.hom ≫ f ≫ j.hom) (E.conjugateIso i j) (preservation i j s t f P) g r).symm))
end Examples.RestrictedGroupNerveComparison.NativeConjugationFamily

namespace Examples.RestrictedGroupNerveComparison.PointedAlignment
open CategoryTheory SquareKit.Cubical.Cartesian StructureIdentity.Native
universe u
variable {Γ : Context.{u+1}} {A B : Family Γ}
    (s s' : Term A) (t t' : Term B)
    (f : A ⟶ B) (E : HomotopyEquivalence f)
    (P : Term (homogeneousPath B (Term.map f s) t))
noncomputable def repoint (hs : s = s') (ht : t = t') : equivalences .carrier s t ⟶ equivalences .carrier s' t' :=
  eqToHom (congrArg₂ (equivalences .carrier) hs ht)
theorem endpoint_repoint (hs : s = s') (ht : t = t') :
    Term.map (repoint s s' t t' hs ht) (Pointed.Correction.FullPointed.endpoint s t f E P) =
      Pointed.Correction.FullPointed.endpoint s' t' f E
        (Term.map (Pointed.endpointChangeIso (congrArg (Term.map f) hs) ht).hom P) := by
  subst s'
  subst t'
  rfl

theorem endpoint_map {f' : A ⟶ B} (h : f = f') :
    Pointed.Correction.FullPointed.endpoint s t f E P =
      Pointed.Correction.FullPointed.endpoint s t f' (h ▸ E)
        (Term.map (Pointed.endpointChangeIso (congrArg (fun f => Term.map f s) h) rfl).hom P) := by
  subst f'
  rfl
end Examples.RestrictedGroupNerveComparison.PointedAlignment

namespace Examples.RestrictedGroupNerveComparison.AlignedConjugation
open CategoryTheory SquareKit.Cubical.Cartesian StructureIdentity.Native
universe u
variable {Γ : Context.{u+1}} {A A' B B' : Family Γ}
    (i : A' ≅ A) (j : B ≅ B') (s : Term A) (t : Term B)
    (s' : Term A') (t' : Term B')
    (hs : Term.map i.inv s = s') (ht : Term.map j.hom t = t')
noncomputable def comparison : equivalences .carrier s t ⟶ equivalences .carrier s' t' :=
  NativeConjugationFamily.pointedComparison i j s t ≫ PointedAlignment.repoint _ _ _ _ hs ht
variable (f : A ⟶ B) (f' : A' ⟶ B') (hf : i.hom ≫ f ≫ j.hom = f')
noncomputable def preservation (P : Term (homogeneousPath B (Term.map f s) t)) :
    Term (homogeneousPath B' (Term.map f' s') t') :=
  Term.map (Pointed.endpointChangeIso (congrArg (fun k => Term.map k s') hf) rfl).hom
    (Term.map (Pointed.endpointChangeIso (congrArg (Term.map (i.hom ≫ f ≫ j.hom)) hs) ht).hom
      (NativeConjugationFamily.preservation i j s t f P))
theorem sections (E : HomotopyEquivalence f) (P : Term (homogeneousPath B (Term.map f s) t)) :
    Term.map (comparison i j s t s' t' hs ht) (Pointed.Correction.FullPointed.endpoint s t f E P) =
      Pointed.Correction.FullPointed.endpoint s' t' f' (hf ▸ E.conjugateIso i j)
        (preservation i j s t s' t' hs ht f f' hf P) := by
  let r := PointedAlignment.repoint _ _ _ _ hs ht
  let Q := NativeConjugationFamily.preservation i j s t f P
  let Q' := Term.map (Pointed.endpointChangeIso (congrArg (Term.map (i.hom ≫ f ≫ j.hom)) hs) ht).hom Q
  have h₁ := NativeConjugationFamily.pointed_sections i j s t f E P
  have h₂ := PointedAlignment.endpoint_repoint (Term.map i.inv s) s' (Term.map j.hom t) t'
    (i.hom ≫ f ≫ j.hom) (E.conjugateIso i j) Q hs ht
  have h₃ := PointedAlignment.endpoint_map s' t' (i.hom ≫ f ≫ j.hom) (E.conjugateIso i j) Q' hf
  exact (congrArg (Term.map r) h₁).trans (h₂.trans h₃)
end Examples.RestrictedGroupNerveComparison.AlignedConjugation

namespace Examples.RestrictedGroupNerveComparison.FullRestriction
open CategoryTheory SquareKit.Cubical
variable {Γ : Presheaf.Context.{1}} {A B : Presheaf.Family Γ}
    {C D : Cartesian.Family (Cartesian.restrict Γ)}
    (i : C ≅ Cartesian.restrictFamily A) (j : Cartesian.restrictFamily B ≅ D)
    (s : Presheaf.Term A) (t : Presheaf.Term B) (s' : Cartesian.Term C) (t' : Cartesian.Term D)
    (hs : Cartesian.Term.map i.inv (Cartesian.restrictTerm s) = s')
    (ht : Cartesian.Term.map j.hom (Cartesian.restrictTerm t) = t')
noncomputable def comparison :
    Cartesian.restrictFamily (Presheaf.StructureIdentity.Native.equivalences .carrier s t) ⟶
      Cartesian.StructureIdentity.Native.equivalences .carrier s' t' :=
  RestrictionPointed.comparison s t ≫ AlignedConjugation.comparison i j
    (Cartesian.restrictTerm s) (Cartesian.restrictTerm t) s' t' hs ht
variable (f : A ⟶ B) (f' : C ⟶ D)
    (hf : i.hom ≫ Cartesian.restrictFamilyMap f ≫ j.hom = f')
theorem sections (E : Presheaf.HomotopyEquivalence f)
    (P : Presheaf.Term (Presheaf.homogeneousPath B (Presheaf.Term.map f s) t)) :
    Cartesian.Term.map (comparison i j s t s' t' hs ht)
      (Cartesian.restrictTerm (RestrictionPointed.sourceEndpoint s t f E P)) =
    Pointed.Correction.FullPointed.endpoint s' t' f'
      (hf ▸ (Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence E)).conjugateIso i j)
      (AlignedConjugation.preservation i j (Cartesian.restrictTerm s) (Cartesian.restrictTerm t)
        s' t' hs ht (Cartesian.restrictFamilyMap f) f' hf (Cartesian.homogeneousTerm P)) := by
  let k := AlignedConjugation.comparison i j (Cartesian.restrictTerm s) (Cartesian.restrictTerm t) s' t' hs ht
  exact (congrArg (Cartesian.Term.map k) (RestrictionPointed.comparison_sections s t f E P)).trans
    (AlignedConjugation.sections i j (Cartesian.restrictTerm s) (Cartesian.restrictTerm t) s' t' hs ht
      (Cartesian.restrictFamilyMap f) f' hf
      (Examples.RestrictedIntegerComparison.toNative (Cartesian.restrictEquivalence E)) (Cartesian.homogeneousTerm P))
end Examples.RestrictedGroupNerveComparison.FullRestriction

namespace Examples.RestrictedGroupNerveComparison.PointedRecordComparison
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
noncomputable def comparison :
    Cartesian.restrictFamily (Presheaf.StructureIdentity.Native.equivalences .carrier
      (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ)) ⟶
    Cartesian.StructureIdentity.Native.equivalences .carrier
      (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ) :=
  RestrictionPointed.comparison (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ) ≫
    NativeConjugationFamily.pointedComparison (carrierIso G Γ).symm (carrierIso G Γ)
      (Cartesian.restrictTerm (Pointed.sourcePoint G Γ))
      (Cartesian.restrictTerm (Pointed.sourcePoint G Γ)) ≫
    PointedAlignment.repoint _ _ _ _ (Pointed.point_comparison G Γ) (Pointed.point_comparison G Γ)
variable (e : G ≃* G) (g : G)
noncomputable def preservation : Cartesian.Term (Pointed.targetPreservation G Γ e) :=
  let c := carrierIso G Γ
  let s := Cartesian.restrictTerm (Pointed.sourcePoint G Γ)
  let f := Cartesian.restrictFamilyMap (sourceAut G Γ e).hom
  let f' := c.inv ≫ f ≫ c.hom
  let P := Cartesian.homogeneousTerm (Pointed.sourcePreservationTerm G Γ e g)
  let p₀ := NativeConjugationFamily.preservation c.symm c s s f P
  let h := Pointed.point_comparison G Γ
  let p₁ := Cartesian.Term.map (Pointed.endpointChangeIso
    (congrArg (Cartesian.Term.map f') h) h).hom p₀
  Cartesian.Term.map (Pointed.endpointChangeIso
    (congrArg (fun k => Cartesian.Term.map k (Pointed.targetPoint G Γ)) (transported_map G Γ e)) rfl).hom p₁

theorem preservation_eq : preservation G Γ e g = Pointed.targetPreservationTerm G Γ e g := by
  apply Cartesian.pathApp_injective
  have h := congrArg Cartesian.pathApp (Pointed.preservation_term_comparison G Γ e g)
  refine Eq.trans ?_ h
  apply Cartesian.Term.ext
  intro x
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem record (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom) :
    Cartesian.Term.map (comparison G Γ)
      (Cartesian.restrictTerm (Pointed.sourceStructured G Γ e E g)) =
    Pointed.targetStructured G Γ e (alignedWitness G Γ e E) g := by
  have h := FullRestriction.sections (carrierIso G Γ).symm (carrierIso G Γ)
    (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ)
    (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ)
    (Pointed.point_comparison G Γ) (Pointed.point_comparison G Γ)
    (sourceAut G Γ e).hom (targetAut G Γ e).hom (transported_map G Γ e) E
    (Pointed.sourcePreservationTerm G Γ e g)
  exact h.trans (congrArg (fun q => Pointed.Correction.FullPointed.endpoint
    (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ)
    (targetAut G Γ e).hom (alignedWitness G Γ e E) q) (preservation_eq G Γ e g))
end Examples.RestrictedGroupNerveComparison.PointedRecordComparison

set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.GenericRecoveryMap
open CategoryTheory SquareKit.Cubical
universe u
variable {Γ : Presheaf.Context.{u}} {A B : Presheaf.Family Γ}
    {C : Cartesian.Family (Cartesian.restrict Γ)}
    (f : A ⟶ B) (g : B ⟶ A) (h : Cartesian.restrictFamily A ⟶ C)
    (q : Presheaf.Term A)
noncomputable def fromLeft
    (L : Presheaf.Term (Presheaf.homogeneousPath A (Presheaf.Term.map g (Presheaf.Term.map f q)) q)) :
    Cartesian.Term (Cartesian.homogeneousPath C
      (Cartesian.Term.map (Cartesian.restrictFamilyMap g ≫ h)
        (Cartesian.restrictTerm (Presheaf.Term.map f q)))
      (Cartesian.Term.map h (Cartesian.restrictTerm q))) :=
  Cartesian.homogeneousPathMap h (Cartesian.homogeneousTerm L)
noncomputable def fromLeftAligned
    {D : Cartesian.Family (Cartesian.restrict Γ)} (k : C ⟶ D)
    (q' : Cartesian.Term C) (hq : Cartesian.Term.map h (Cartesian.restrictTerm q) = q')
    (L : Presheaf.Term (Presheaf.homogeneousPath A (Presheaf.Term.map g (Presheaf.Term.map f q)) q)) :
    Cartesian.Term (Cartesian.homogeneousPath D
      (Cartesian.Term.map (Cartesian.restrictFamilyMap g ≫ h ≫ k)
        (Cartesian.restrictTerm (Presheaf.Term.map f q)))
      (Cartesian.Term.map k q')) :=
  Cartesian.Term.map (Pointed.endpointChangeIso rfl
    (congrArg (Cartesian.Term.map k) hq)).hom
      (fromLeft f g (h ≫ k) q L)
end Examples.RestrictedGroupNerveComparison.GenericRecoveryMap

namespace Examples.RestrictedGroupNerveComparison.StructuredPathComparison
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
noncomputable def sourceForward := Presheaf.StructuredIdentity.UaComparison.explicitMap .carrier
  (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ)
noncomputable def targetForward := Cartesian.StructuredIdentity.UaComparison.explicitMap .carrier
  (targetCode G Γ) (Pointed.targetPoint G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ)
noncomputable def comparison :=
  Cartesian.restrictFamilyMap (Presheaf.StructuredIdentity.UaComparison.explicitInverse .carrier
    (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ)) ≫
  PointedRecordComparison.comparison G Γ ≫ targetForward G Γ
noncomputable def forward
    (q : Presheaf.Term (Presheaf.StructureIdentity.Native.equivalences .carrier
      (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ))) :=
  GenericRecoveryMap.fromLeft (sourceForward G Γ)
    (Presheaf.StructuredIdentity.UaComparison.explicitInverse .carrier
      (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ))
    (PointedRecordComparison.comparison G Γ ≫ targetForward G Γ) q
    (Presheaf.StructuredIdentity.UaComparison.explicitLeftInverseAt .carrier
      (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ) q)
variable (e : G ≃* G) (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
noncomputable def selectedForward :=
  GenericRecoveryMap.fromLeftAligned (sourceForward G Γ)
    (Presheaf.StructuredIdentity.UaComparison.explicitInverse .carrier
      (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ))
    (PointedRecordComparison.comparison G Γ) (Pointed.sourceStructured G Γ e E g)
    (targetForward G Γ) (Pointed.targetStructured G Γ e (alignedWitness G Γ e E) g)
    (PointedRecordComparison.record G Γ e g E)
    (Presheaf.StructuredIdentity.UaComparison.explicitLeftInverseAt .carrier
      (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ)
      (Pointed.sourceStructured G Γ e E g))
theorem source_path_eq :
    Presheaf.Term.map (sourceForward G Γ) (Pointed.sourceStructured G Γ e E g) =
      Pointed.sourceStructuredPath G Γ e E g := rfl
theorem target_path_eq :
    Cartesian.Term.map (targetForward G Γ) (Pointed.targetStructured G Γ e (alignedWitness G Γ e E) g) =
      Pointed.targetStructuredPath G Γ e (alignedWitness G Γ e E) g := rfl
noncomputable def selectedForwardNamed :=
  Cartesian.Term.map (Pointed.endpointChangeIso
    (congrArg (fun p => Cartesian.Term.map (comparison G Γ) (Cartesian.restrictTerm p))
      (source_path_eq G Γ e E g)) (target_path_eq G Γ e E g)).hom
    (selectedForward G Γ e E g)

end Examples.RestrictedGroupNerveComparison.StructuredPathComparison

namespace Examples.RestrictedGroupNerveComparison.GenericStructuredCells
open CategoryTheory SquareKit.Cubical.Cartesian SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
noncomputable def vertical
    {p q r : Term (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))}
    (H : Term (homogeneousPath _ p q)) (K : Term (homogeneousPath _ q r)) :=
  let O := objectsFilling D Γ
  let F := pathFilling (O.1.reindex (projection (interval Γ))) (O.2.reindex _)
    (objectOf D a s) (objectOf D b t)
  let hF := pathFilling_lawful (O.1.reindex (projection (interval Γ))) (O.2.reindex _)
    (objectOf D a s) (objectOf D b t)
  homogeneousConcat F hF H K
end Examples.RestrictedGroupNerveComparison.GenericStructuredCells
namespace Examples.RestrictedGroupNerveComparison.StructuredPathComparison
open CategoryTheory SquareKit.Cubical
variable (G : Type) [CommGroup G] (Γ : Presheaf.Context.{0})
    (e : G ≃* G) (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
noncomputable def classified := GenericStructuredCells.vertical .carrier
  (targetCode G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ)
  (selectedForwardNamed G Γ e E g)
  (Pointed.CrossModel.wholeStructured G Γ e E (alignedWitness G Γ e E) g)
end Examples.RestrictedGroupNerveComparison.StructuredPathComparison

set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.RecoveryNaturality
open CategoryTheory SquareKit.Cubical.Cartesian
open EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f g : A ⟶ B)
variable (H : Term (homogeneousPath (reindex B (projection A))
  (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
  (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
def evaluate (a : Term A) := homogeneousReindex H (pair (𝟙 Γ) a)
def square {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term (reindex B (NativeSquare.squareBase Γ)) :=
  pathApp (homogeneousReindex H (pair (projection (interval Γ)) (pathApp p)))
theorem square_zero {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term.reindex (square f g H p) (endpointSub (total (interval Γ)) false) =
      pathApp (homogeneousPathMap f p) := by
  exact pathApp_zero (homogeneousReindex H (pair (projection (interval Γ)) (pathApp p)))
theorem square_one {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term.reindex (square f g H p) (endpointSub (total (interval Γ)) true) =
      pathApp (homogeneousPathMap g p) := by
  exact pathApp_one (homogeneousReindex H (pair (projection (interval Γ)) (pathApp p)))
theorem square_left {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term.reindex (square f g H p) (intervalSub (endpointSub Γ false)) = pathApp (evaluate f g H a) := by
  have hb : square f g H p = Term.reindex (pathApp H)
      (intervalSub (pair (projection (interval Γ)) (pathApp p))) := pathApp_reindex H _
  have ha : pathApp (evaluate f g H a) = Term.reindex (pathApp H)
      (intervalSub (pair (𝟙 Γ) a)) := pathApp_reindex H _
  rw [hb, ha]
  exact congrArg (fun z : Term A => (show Term (intervalCoefficient B) from Term.reindex (pathApp H) (intervalSub (pair (𝟙 Γ) z))))
    (pathApp_zero p)
theorem square_right {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term.reindex (square f g H p) (intervalSub (endpointSub Γ true)) = pathApp (evaluate f g H b) := by
  have hb : square f g H p = Term.reindex (pathApp H)
      (intervalSub (pair (projection (interval Γ)) (pathApp p))) := pathApp_reindex H _
  have ha : pathApp (evaluate f g H b) = Term.reindex (pathApp H)
      (intervalSub (pair (𝟙 Γ) b)) := pathApp_reindex H _
  rw [hb, ha]
  exact congrArg (fun z : Term A => (show Term (intervalCoefficient B) from Term.reindex (pathApp H) (intervalSub (pair (𝟙 Γ) z))))
    (pathApp_one p)
end Examples.RestrictedGroupNerveComparison.RecoveryNaturality

namespace Examples.RestrictedGroupNerveComparison.RecoveryNaturality
open CategoryTheory SquareKit.Cubical
universe u
variable {Γ : Presheaf.Context.{u}} {A : Presheaf.Family Γ}
    {B : Cartesian.Family (Cartesian.restrict Γ)}
    (h : Cartesian.restrictFamily A ⟶ B)
    {a b : Presheaf.Term A} (L : Presheaf.Term (Presheaf.homogeneousPath A a b))
def mappedOriginal := Cartesian.homogeneousPathMap h (Cartesian.homogeneousTerm L)
variable (f g : B ⟶ B)
    (H : Cartesian.Term (Cartesian.homogeneousPath (Cartesian.reindex B (Cartesian.projection B))
      (Cartesian.Term.map (Functor.whiskerLeft (Cartesian.projection B).mapElements f) (Cartesian.generic B))
      (Cartesian.Term.map (Functor.whiskerLeft (Cartesian.projection B).mapElements g) (Cartesian.generic B))))
def comparison := square f g H (mappedOriginal h L)
theorem comparison_zero :
    Cartesian.Term.reindex (comparison h L f g H)
      (Cartesian.endpointSub (Cartesian.total (Cartesian.interval (Cartesian.restrict Γ))) false) =
    Cartesian.pathApp (Cartesian.homogeneousPathMap f (mappedOriginal h L)) :=
  square_zero f g H (mappedOriginal h L)
theorem comparison_one :
    Cartesian.Term.reindex (comparison h L f g H)
      (Cartesian.endpointSub (Cartesian.total (Cartesian.interval (Cartesian.restrict Γ))) true) =
    Cartesian.pathApp (Cartesian.homogeneousPathMap g (mappedOriginal h L)) :=
  square_one f g H (mappedOriginal h L)
theorem comparison_left :
    Cartesian.Term.reindex (comparison h L f g H)
      (Cartesian.intervalSub (Cartesian.endpointSub (Cartesian.restrict Γ) false)) =
    Cartesian.pathApp (evaluate f g H (Cartesian.Term.map h (Cartesian.restrictTerm a))) :=
  square_left f g H (mappedOriginal h L)
theorem comparison_right :
    Cartesian.Term.reindex (comparison h L f g H)
      (Cartesian.intervalSub (Cartesian.endpointSub (Cartesian.restrict Γ) true)) =
    Cartesian.pathApp (evaluate f g H (Cartesian.Term.map h (Cartesian.restrictTerm b))) :=
  square_right f g H (mappedOriginal h L)
end Examples.RestrictedGroupNerveComparison.RecoveryNaturality

namespace Examples.RestrictedGroupNerveComparison.NativeRecoverySquares
open CategoryTheory SquareKit.Cubical.Cartesian SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
noncomputable def left {p q : Term (StructureIdentity.Native.equivalences D s t)}
    (L : Term (homogeneousPath (StructureIdentity.Native.equivalences D s t) p q)) :=
  RecoveryNaturality.square (explicitMap D a s b t ≫ explicitInverse D a s b t) (𝟙 _)
    (explicitLeftInverse D a s b t) L
noncomputable def right
    {p q : Term (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))}
    (L : Term (homogeneousPath _ p q)) :=
  RecoveryNaturality.square (explicitInverse D a s b t ≫ explicitMap D a s b t) (𝟙 _)
    (explicitRightInverse D a s b t) L
end Examples.RestrictedGroupNerveComparison.NativeRecoverySquares

namespace Examples.RestrictedGroupNerveComparison.StructuredRecoveryNaturality
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
noncomputable def targetForward := Cartesian.StructuredIdentity.UaComparison.explicitMap .carrier
  (targetCode G Γ) (Pointed.targetPoint G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ)
noncomputable def targetInverse := Cartesian.StructuredIdentity.UaComparison.explicitInverse .carrier
  (targetCode G Γ) (Pointed.targetPoint G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ)
variable (e : G ≃* G) (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
noncomputable def leftSquare := NativeRecoverySquares.left .carrier
  (targetCode G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ)
  (RecoveryNaturality.mappedOriginal (PointedRecordComparison.comparison G Γ)
    (Pointed.sourceLeftRecovery G Γ e E g))
noncomputable def pathComparison :=
  Cartesian.restrictFamilyMap (Presheaf.StructuredIdentity.UaComparison.explicitInverse .carrier
    (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ)) ≫
  PointedRecordComparison.comparison G Γ ≫ targetForward G Γ
noncomputable def rightSquare := NativeRecoverySquares.right .carrier
  (targetCode G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ)
  (RecoveryNaturality.mappedOriginal (pathComparison G Γ)
    (Pointed.sourceRightRecovery G Γ e E g))

end Examples.RestrictedGroupNerveComparison.StructuredRecoveryNaturality

set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.GenericStructuredCells
open CategoryTheory SquareKit.Cubical.Cartesian SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
noncomputable def reverse
    {p q : Term (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))}
    (H : Term (homogeneousPath _ p q)) :=
  let O := objectsFilling D Γ
  let F := pathFilling (O.1.reindex (projection (interval Γ))) (O.2.reindex _)
    (objectOf D a s) (objectOf D b t)
  let hF := pathFilling_lawful (O.1.reindex (projection (interval Γ))) (O.2.reindex _)
    (objectOf D a s) (objectOf D b t)
  homogeneousReverse F hF H
end Examples.RestrictedGroupNerveComparison.GenericStructuredCells
namespace Examples.RestrictedGroupNerveComparison.StructuredPathComparison
open CategoryTheory SquareKit.Cubical
variable (G : Type) [CommGroup G] (Γ : Presheaf.Context.{0})
    (e : G ≃* G) (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom)
    (D : Cartesian.HomotopyEquivalence (targetAut G Γ e).hom) (g : G)
noncomputable def independent := GenericStructuredCells.vertical .carrier
  (targetCode G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ)
  (classified G Γ e E g)
  (GenericStructuredCells.reverse .carrier
    (targetCode G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ)
    (Pointed.CrossModel.wholeStructured G Γ e E D g))
end Examples.RestrictedGroupNerveComparison.StructuredPathComparison

set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.RecoveryEvaluation
open CategoryTheory SquareKit.Cubical.Cartesian SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
theorem left (q : Term (StructureIdentity.Native.equivalences D s t)) :
    pathApp (homogeneousReindex (explicitLeftInverse D a s b t) (pair (𝟙 Γ) q)) =
      pathApp (explicitLeftInverseAt D a s b t q) := by
  apply Term.ext
  intro x
  rfl
theorem right (p : Term (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))) :
    pathApp (homogeneousReindex (explicitRightInverse D a s b t) (pair (𝟙 Γ) p)) =
      pathApp (explicitRightInverseAt D a s b t p) := by
  apply Term.ext
  intro x
  rfl
end Examples.RestrictedGroupNerveComparison.RecoveryEvaluation

namespace SquareKit.Cubical.Cartesian.ChosenFiberTriangle
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
    {a b : Term A} (p : Term (homogeneousPath B (Term.map f a) (Term.map f b)))
    (c : Contractible (Homotopy.fiber f (Term.map f b)))
abbrev z₀ := Homotopy.fiberIntro f (Term.map f b) a p
abbrev z₁ := Homotopy.fiberIntro f (Term.map f b) b (homogeneousRefl (Term.map f b))
abbrev π := FiberPathRectification.first f (Term.map f b)
noncomputable def fiberPath :=
  let F := Homotopy.fiberFilling FA hFA FB hFB f (Term.map f b)
  let hF := Homotopy.fiberFilling_lawful FA hFA FB hFB f (Term.map f b)
  homogeneousConcat F hF (homogeneousReverse F hF (c.pathTo (z₀ f p))) (c.pathTo (z₁ f (b := b)))
noncomputable def selected := homogeneousConcat FA hFA
  (homogeneousReverse FA hFA (homogeneousPathMap (π f (b := b)) (c.pathTo (z₀ f p))))
  (homogeneousPathMap (π f (b := b)) (c.pathTo (z₁ f (b := b))))
noncomputable def projectedComparison : Term (homogeneousPath (homogeneousPath A a b)
    (homogeneousPathMap (π f (b := b)) (fiberPath f FA hFA FB hFB p c))
    (selected f FA hFA p c)) := by
  let F := Homotopy.fiberFilling FA hFA FB hFB f (Term.map f b)
  let hF := Homotopy.fiberFilling_lawful FA hFA FB hFB f (Term.map f b)
  let p₀ := c.pathTo (z₀ f p)
  let p₁ := c.pathTo (z₁ f (b := b))
  let H := PathMapCoherence.concat F hF FA hFA (π f (b := b)) (homogeneousReverse F hF p₀) p₁
  let K := NativeWhiskering.right FA hFA (PathMapCoherence.reverse F hF FA hFA (π f (b := b)) p₀)
    (homogeneousPathMap (π f (b := b)) p₁)
  let FP := pathFilling (FA.reindex (projection (interval Γ))) (hFA.reindex _) a b
  let hFP := pathFilling_lawful (FA.reindex (projection (interval Γ))) (hFA.reindex _) a b
  exact homogeneousConcat FP hFP H K
theorem map_path (q : Term (homogeneousPath A a b)) :
    Term.map (homogeneousMap f a b) q = homogeneousPathMap f q := by
  apply pathApp_injective
  rfl
noncomputable def triangle : Term (homogeneousPath (homogeneousPath B (Term.map f a) (Term.map f b))
    (homogeneousPathMap f (selected f FA hFA p c)) p) := by
  let H := projectedComparison f FA hFA FB hFB p c
  let K := homogeneousPathMap (homogeneousMap f a b) H
  let K' := Term.map (PathMapCoherence.endpointIso (map_path f _) (map_path f _)).hom K
  let L := FiberPathRectification.comparison f p (fiberPath f FA hFA FB hFB p c) FB hFB
  let F := pathFilling (FB.reindex (projection (interval Γ))) (hFB.reindex _) (Term.map f a) (Term.map f b)
  let hF := pathFilling_lawful (FB.reindex (projection (interval Γ))) (hFB.reindex _) (Term.map f a) (Term.map f b)
  exact homogeneousConcat F hF (homogeneousReverse F hF K') L
end SquareKit.Cubical.Cartesian.ChosenFiberTriangle

namespace SquareKit.Cubical.Cartesian.NativeChosenLeftTriangle
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} {f : A ⟶ B} (E : HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful) (g : B ⟶ A)
    (h : Term (homogeneousPath (reindex B (projection B))
      (Term.map (Functor.whiskerLeft (projection B).mapElements f)
        (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
abbrev σ := projection A
abbrev f' := Functor.whiskerLeft (σ (A := A)).mapElements f
abbrev g' := Functor.whiskerLeft (σ (A := A)).mapElements g
abbrev a := generic A
abbrev b := Term.map (f' (f := f)) (a (A := A))
abbrev q := homogeneousReindex h (pair (σ (A := A)) (b (f := f)))
abbrev c := (E.reindex (σ (A := A))).fiberAt (b (f := f))
theorem selected_eq :
    ChosenFiberTriangle.selected (a := Term.map (g' g) (b (f := f))) (b := a (A := A)) (f' (f := f)) (FA.reindex (σ (A := A))) (hFA.reindex _) (q g h) (c E) =
      E.chosenLeftInverse FA hFA g h := by
  apply pathApp_injective
  rfl
noncomputable def triangle :=
  let T := ChosenFiberTriangle.triangle (a := Term.map (g' g) (b (f := f))) (b := a (A := A)) (f' (f := f)) (FA.reindex (σ (A := A))) (hFA.reindex _)
    (FB.reindex (σ (A := A))) (hFB.reindex _) (q g h) (c E)
  Term.map (PathMapCoherence.endpointIso
    (congrArg (homogeneousPathMap (f' (f := f))) (selected_eq E FA hFA g h)) rfl).hom T
end SquareKit.Cubical.Cartesian.NativeChosenLeftTriangle

namespace SquareKit.Cubical.Cartesian.RestrictedSquare
open CategoryTheory
universe u
variable {Γ : Presheaf.Context.{u}} {A : Presheaf.Family Γ}
def squareInclusion (Γ : Presheaf.Context.{u}) :=
  intervalSub (intervalContextInclusion Γ) ≫ intervalContextInclusion (Presheaf.total (Presheaf.interval Γ))
def ofOriginal (z : Presheaf.Term (Presheaf.reindex A
    (Presheaf.projection (Presheaf.interval (Presheaf.total (Presheaf.interval Γ))) ≫ Presheaf.projection (Presheaf.interval Γ)))) :
    Term (reindex (restrictFamily A) (NativeSquare.squareBase (restrict Γ))) :=
  Term.reindex (restrictTerm z) (squareInclusion Γ)
def line (z : Presheaf.Term (Presheaf.reindex A (Presheaf.projection (Presheaf.interval Γ)))) :
    Term (intervalCoefficient (restrictFamily A)) :=
  Term.reindex (restrictTerm z) (intervalContextInclusion Γ)
theorem path {a b : Presheaf.Term A} (p : Presheaf.Term (Presheaf.homogeneousPath A a b)) :
    line (Presheaf.pathApp p) = pathApp (homogeneousTerm p) := by
  apply Term.ext
  intro x
  rfl
variable (z : Presheaf.Term (Presheaf.reindex A
    (Presheaf.projection (Presheaf.interval (Presheaf.total (Presheaf.interval Γ))) ≫ Presheaf.projection (Presheaf.interval Γ))))
theorem horizontal (ε : Bool) :
    Term.reindex (ofOriginal z) (endpointSub (total (interval (restrict Γ))) ε) =
    line (z.reindex (Presheaf.endpointSub (Presheaf.total (Presheaf.interval Γ)) ε)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change z.val ((Presheaf.total (Presheaf.interval (Presheaf.total (Presheaf.interval Γ)))).elementsMk (inclusion.op.obj I) ⟨⟨γ, ⟨inclusion.map r.down⟩⟩, ⟨inclusion.map (Cube.endpoint I.unop ε)⟩⟩) = _
  rw [inclusion_endpoint]
  rfl
theorem vertical (ε : Bool) :
    Term.reindex (ofOriginal z) (intervalSub (endpointSub (restrict Γ) ε)) =
    line (z.reindex (Presheaf.liftSub (Presheaf.interval (Presheaf.total (Presheaf.interval Γ))) (Presheaf.endpointSub Γ ε))) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change z.val ((Presheaf.total (Presheaf.interval (Presheaf.total (Presheaf.interval Γ)))).elementsMk (inclusion.op.obj I) ⟨⟨γ, ⟨inclusion.map (Cube.endpoint I.unop ε)⟩⟩, ⟨inclusion.map r.down⟩⟩) = _
  rw [inclusion_endpoint]
  rfl
end SquareKit.Cubical.Cartesian.RestrictedSquare
namespace SquareKit.Cubical.Cartesian.RestrictedConcatSquare
open CategoryTheory
universe u
variable {Γ : Presheaf.Context.{u}} {A : Presheaf.Family Γ}
    (F : Presheaf.Filling A) (hF : F.Lawful) {a b c : Presheaf.Term A}
    (p : Presheaf.Term (Presheaf.homogeneousPath A a b)) (q : Presheaf.Term (Presheaf.homogeneousPath A b c))
noncomputable def square := Term.reindex (RestrictedSquare.ofOriginal (Presheaf.NativeConcat.square F hF p q))
  (swapIntervals (restrict Γ))
theorem left : Term.reindex (square F hF p q) (intervalSub (endpointSub (restrict Γ) false)) =
    Term.reindex (restrictTerm a) (projection (interval (restrict Γ))) :=
  (RestrictedSquare.horizontal (Presheaf.NativeConcat.square F hF p q) false).trans
    (congrArg RestrictedSquare.line (Presheaf.NativeConcat.square_left F hF p q))
theorem right : Term.reindex (square F hF p q) (intervalSub (endpointSub (restrict Γ) true)) =
    pathApp (homogeneousTerm q) :=
  (RestrictedSquare.horizontal (Presheaf.NativeConcat.square F hF p q) true).trans
    ((congrArg RestrictedSquare.line (Presheaf.NativeConcat.square_right F hF p q)).trans (RestrictedSquare.path q))
theorem bottom : Term.reindex (square F hF p q) (endpointSub (total (interval (restrict Γ))) false) =
    pathApp (homogeneousTerm p) :=
  (RestrictedSquare.vertical (Presheaf.NativeConcat.square F hF p q) false).trans
    ((congrArg RestrictedSquare.line (Presheaf.NativeConcat.square_zero F hF p q)).trans (RestrictedSquare.path p))
theorem top : Term.reindex (square F hF p q) (endpointSub (total (interval (restrict Γ))) true) =
    pathApp (homogeneousTerm (Presheaf.homogeneousConcat F hF p q)) :=
  (RestrictedSquare.vertical (Presheaf.NativeConcat.square F hF p q) true).trans
    ((congrArg RestrictedSquare.line (Presheaf.NativeConcat.square_one F hF p q)).trans
      (RestrictedSquare.path (Presheaf.homogeneousConcat F hF p q)))
end SquareKit.Cubical.Cartesian.RestrictedConcatSquare

namespace SquareKit.Cubical.Cartesian.SquareOutputComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (r : Term (homogeneousPath A a c)) (z : Term (reindex A (NativeSquare.squareBase Γ)))
    (hl : Term.reindex z (intervalSub (endpointSub Γ false)) = Term.reindex a (projection (interval Γ)))
    (hr : Term.reindex z (intervalSub (endpointSub Γ true)) = pathApp q)
    (hb : Term.reindex z (endpointSub (total (interval Γ)) false) = pathApp p)
    (ht : Term.reindex z (endpointSub (total (interval Γ)) true) = pathApp r)
noncomputable def concatSquare : Term (homogeneousPath (homogeneousPath A a c) r (homogeneousConcat F hF p q)) := by
  let l := Term.reindex a (projection (interval Γ))
  let h := (pathApp_one p).trans (pathApp_zero q).symm
  let z' := NativeSquare.fill F false l (pathApp q) (pathApp p) (pathApp_zero p) h
  have hl' := NativeSquare.fill_left F hF false l (pathApp q) (pathApp p) (pathApp_zero p) h
  have hr' := NativeSquare.fill_right F hF false l (pathApp q) (pathApp p) (pathApp_zero p) h
  have hb' := NativeSquare.fill_source F hF false l (pathApp q) (pathApp p) (pathApp_zero p) h
  let H := outputs l (pathApp q) z hl hr z' hl' hr' false (hb.trans hb'.symm) F hF
  let j := PathMapCoherence.endpointIso (show Term.reindex l (endpointSub Γ true) = a from rfl) (pathApp_one q)
  have h₀ : Term.map j.hom (output l (pathApp q) z hl hr true) = r := by
    apply pathApp_injective
    exact ht
  have h₁ : Term.map j.hom (output l (pathApp q) z' hl' hr' true) = homogeneousConcat F hF p q := by
    apply pathApp_injective
    rfl
  exact Term.map (PathMapCoherence.endpointIso h₀ h₁).hom (homogeneousPathMap j.hom H)
end SquareKit.Cubical.Cartesian.SquareOutputComparison
namespace SquareKit.Cubical.Cartesian.RestrictedConcatSquare
open CategoryTheory
universe u
variable {Γ : Presheaf.Context.{u}} {A : Presheaf.Family Γ}
    (F : Presheaf.Filling A) (hF : F.Lawful) {a b c : Presheaf.Term A}
    (p : Presheaf.Term (Presheaf.homogeneousPath A a b)) (q : Presheaf.Term (Presheaf.homogeneousPath A b c))
    {B : Family (restrict Γ)} (k : restrictFamily A ⟶ B) (FB : Filling B) (hFB : FB.Lawful)
noncomputable def comparison :=
  SquareOutputComparison.concatSquare FB hFB (homogeneousPathMap k (homogeneousTerm p))
    (homogeneousPathMap k (homogeneousTerm q))
    (homogeneousPathMap k (homogeneousTerm (Presheaf.homogeneousConcat F hF p q)))
    (Term.map (Functor.whiskerLeft (NativeSquare.squareBase (restrict Γ)).mapElements k) (square F hF p q))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (left F hF p q))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (right F hF p q))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (bottom F hF p q))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (top F hF p q))
end SquareKit.Cubical.Cartesian.RestrictedConcatSquare

namespace SquareKit.Cubical
open CategoryTheory
universe u
theorem Cube.one_meet {I : Cube} (r : Cube.Hom I ⟨1⟩) :
    Cube.meet (Cube.endpoint I true) r = r := by
  refine Quotient.inductionOn r ?_
  intro r
  exact Quotient.sound (fun i => (Expr.Conv.meet_comm _ _).trans (.meet_one (r i)))
namespace Presheaf.OriginalReverseSquare
variable {Γ : Context.{u}} {A : Family Γ} {a b : Term A} (p : Term (homogeneousPath A a b))
def clock (Γ : Context.{u}) := reverseInterval (total (interval Γ)) ≫ scaleInterval Γ ≫ reverseInterval Γ
def square : Term (reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) :=
  (pathApp p).reindex (clock Γ)
theorem bottom : (square p).reindex (endpointSub (total (interval Γ)) false) =
    pathApp (Term.map (NativePathSingleton.reverseIso a b).hom p) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet r.down
    (Cube.comp (Cube.endpoint I.unop false) Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.endpoint_reversal, Cube.meet_one]
  rfl
theorem top : (square p).reindex (endpointSub (total (interval Γ)) true) =
    b.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet r.down
    (Cube.comp (Cube.endpoint I.unop true) Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.endpoint_reversal, Cube.meet_zero, Cube.endpoint_reversal]
  exact ((p.val (Γ.elementsMk I γ)).property (𝟙 _)).2
theorem left : (square p).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
    b.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet (Cube.endpoint I.unop false)
    (Cube.comp r.down Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.zero_meet, Cube.endpoint_reversal]
  exact ((p.val (Γ.elementsMk I γ)).property (𝟙 _)).2
theorem right : (square p).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    pathApp p := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet (Cube.endpoint I.unop true)
    (Cube.comp r.down Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.one_meet]
  exact congrArg (fun t : Cube.Hom I.unop ⟨1⟩ => (show A.obj (Γ.elementsMk I γ) from (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) (show (interval Γ).obj (Γ.elementsMk I γ) from ULift.up t)))
    ((@Category.assoc Cube _ I.unop ⟨1⟩ ⟨1⟩ ⟨1⟩ r.down Cube.reversal Cube.reversal).trans
      ((congrArg (Cube.comp r.down) Cube.reversal_twice).trans (@Category.comp_id Cube _ I.unop ⟨1⟩ r.down)))
end Presheaf.OriginalReverseSquare
end SquareKit.Cubical

namespace SquareKit.Cubical.Cartesian.SquareOutputComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b : Term A} (p : Term (homogeneousPath A a b)) (r : Term (homogeneousPath A b a))
    (z : Term (reindex A (NativeSquare.squareBase Γ)))
    (hl : Term.reindex z (intervalSub (endpointSub Γ false)) = Term.reindex b (projection (interval Γ)))
    (hr : Term.reindex z (intervalSub (endpointSub Γ true)) = pathApp p)
    (ht : Term.reindex z (endpointSub (total (interval Γ)) true) = Term.reindex b (projection (interval Γ)))
    (hb : Term.reindex z (endpointSub (total (interval Γ)) false) = pathApp r)
noncomputable def reverseSquare : Term (homogeneousPath (homogeneousPath A b a) r (homogeneousReverse F hF p)) := by
  let l := Term.reindex b (projection (interval Γ))
  let h := (pathApp_one p).symm
  let z' := NativeSquare.fill F true l (pathApp p) l rfl h
  have hl' := NativeSquare.fill_left F hF true l (pathApp p) l rfl h
  have hr' := NativeSquare.fill_right F hF true l (pathApp p) l rfl h
  have ht' := NativeSquare.fill_source F hF true l (pathApp p) l rfl h
  let H := outputs l (pathApp p) z hl hr z' hl' hr' true (ht.trans ht'.symm) F hF
  let j := PathMapCoherence.endpointIso (show Term.reindex l (endpointSub Γ false) = b from rfl) (pathApp_zero p)
  have h₀ : Term.map j.hom (output l (pathApp p) z hl hr false) = r := by
    apply pathApp_injective
    exact hb
  have h₁ : Term.map j.hom (output l (pathApp p) z' hl' hr' false) = homogeneousReverse F hF p := by
    apply pathApp_injective
    rfl
  exact Term.map (PathMapCoherence.endpointIso h₀ h₁).hom (homogeneousPathMap j.hom H)
end SquareKit.Cubical.Cartesian.SquareOutputComparison
namespace SquareKit.Cubical.Cartesian.RestrictedReverseSquare
open CategoryTheory
universe u
variable {Γ : Presheaf.Context.{u}} {A : Presheaf.Family Γ} {a b : Presheaf.Term A}
    (p : Presheaf.Term (Presheaf.homogeneousPath A a b))
def square := RestrictedSquare.ofOriginal (Presheaf.OriginalReverseSquare.square p)
theorem left : Term.reindex (square p) (intervalSub (endpointSub (restrict Γ) false)) =
    Term.reindex (restrictTerm b) (projection (interval (restrict Γ))) :=
  (RestrictedSquare.vertical (Presheaf.OriginalReverseSquare.square p) false).trans
    (congrArg RestrictedSquare.line (Presheaf.OriginalReverseSquare.left p))
theorem right : Term.reindex (square p) (intervalSub (endpointSub (restrict Γ) true)) =
    pathApp (homogeneousTerm p) :=
  (RestrictedSquare.vertical (Presheaf.OriginalReverseSquare.square p) true).trans
    ((congrArg RestrictedSquare.line (Presheaf.OriginalReverseSquare.right p)).trans (RestrictedSquare.path p))
theorem top : Term.reindex (square p) (endpointSub (total (interval (restrict Γ))) true) =
    Term.reindex (restrictTerm b) (projection (interval (restrict Γ))) :=
  (RestrictedSquare.horizontal (Presheaf.OriginalReverseSquare.square p) true).trans
    (congrArg RestrictedSquare.line (Presheaf.OriginalReverseSquare.top p))
theorem bottom : Term.reindex (square p) (endpointSub (total (interval (restrict Γ))) false) =
    pathApp (homogeneousTerm (Presheaf.Term.map (Presheaf.NativePathSingleton.reverseIso a b).hom p)) :=
  (RestrictedSquare.horizontal (Presheaf.OriginalReverseSquare.square p) false).trans
    ((congrArg RestrictedSquare.line (Presheaf.OriginalReverseSquare.bottom p)).trans
      (RestrictedSquare.path (Presheaf.Term.map (Presheaf.NativePathSingleton.reverseIso a b).hom p)))
variable {B : Family (restrict Γ)} (k : restrictFamily A ⟶ B) (FB : Filling B) (hFB : FB.Lawful)
noncomputable def comparison :=
  SquareOutputComparison.reverseSquare FB hFB (homogeneousPathMap k (homogeneousTerm p))
    (homogeneousPathMap k (homogeneousTerm (Presheaf.Term.map (Presheaf.NativePathSingleton.reverseIso a b).hom p)))
    (Term.map (Functor.whiskerLeft (NativeSquare.squareBase (restrict Γ)).mapElements k) (square p))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (left p))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (right p))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (top p))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (bottom p))
end SquareKit.Cubical.Cartesian.RestrictedReverseSquare

namespace SquareKit.Cubical.Presheaf.DependentLineEndpoint
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family (total (interval Γ))}
    (F : Filling A) (hF : F.Lawful) (l r : Term A)
    (b : Term (reindex A (endpointSub Γ true)))
    (hl : l.reindex (endpointSub Γ true) = b) (hr : r.reindex (endpointSub Γ true) = b)
noncomputable def backward : Term (homogeneousPath (reindex A (endpointSub Γ false))
    (l.reindex (endpointSub Γ false)) (r.reindex (endpointSub Γ false))) := by
  let P := homogeneousPath A l r
  let FP := pathFilling (F.reindex (projection (interval (total (interval Γ))))) (hF.reindex _) l r
  let e₁ := pathReindexIso (reindex A (projection (interval (total (interval Γ))))) l r (endpointSub Γ true)
  let e₀ := pathReindexIso (reindex A (projection (interval (total (interval Γ))))) l r (endpointSub Γ false)
  let q := Term.map (eqToHom (congrArg₂ (homogeneousPath (reindex A (endpointSub Γ true))) hl hr).symm) (homogeneousRefl b)
  let q' := Term.map e₁.inv q
  let tube : PartialSection P ((Cofibration.bot Γ).reindex (projection (interval Γ))) :=
    { val := fun _ h => (Bool.false_ne_true h).elim
      property := fun _ h => (Bool.false_ne_true h).elim }
  let s := IntervalTransport.backwardRelative FP (Cofibration.bot Γ) tube q' (fun _ h => (Bool.false_ne_true h).elim)
  exact Term.map e₀.hom (s.reindex (endpointSub Γ false))
end SquareKit.Cubical.Presheaf.DependentLineEndpoint

namespace SquareKit.Cubical
open CategoryTheory
universe u
namespace Presheaf.OriginalMaxSquare
variable {Γ : Context.{u}} {A : Family Γ} {a b : Term A} (p : Term (homogeneousPath A a b))
def clock (Γ : Context.{u}) := liftSub (interval (total (interval Γ))) (reverseInterval Γ) ≫ reverseInterval (total (interval Γ)) ≫ scaleInterval Γ ≫ reverseInterval Γ
def square : Term (reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) :=
  (pathApp p).reindex (clock Γ)
theorem bottom : (square p).reindex (endpointSub (total (interval Γ)) false) =
    pathApp p := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet (Cube.comp r.down Cube.reversal)
    (Cube.comp (Cube.endpoint I.unop false) Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.endpoint_reversal, Cube.meet_one]
  exact congrArg (fun t : Cube.Hom I.unop ⟨1⟩ => (show A.obj (Γ.elementsMk I γ) from (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) (show (interval Γ).obj (Γ.elementsMk I γ) from ULift.up t)))
    ((@Category.assoc Cube _ I.unop ⟨1⟩ ⟨1⟩ ⟨1⟩ r.down Cube.reversal Cube.reversal).trans
      ((congrArg (Cube.comp r.down) Cube.reversal_twice).trans (@Category.comp_id Cube _ I.unop ⟨1⟩ r.down)))
theorem top : (square p).reindex (endpointSub (total (interval Γ)) true) =
    b.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet (Cube.comp r.down Cube.reversal)
    (Cube.comp (Cube.endpoint I.unop true) Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.endpoint_reversal, Cube.meet_zero, Cube.endpoint_reversal]
  exact ((p.val (Γ.elementsMk I γ)).property (𝟙 _)).2
theorem left : (square p).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
    pathApp p := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet (Cube.comp (Cube.endpoint I.unop false) Cube.reversal)
    (Cube.comp r.down Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.endpoint_reversal, Cube.one_meet]
  exact congrArg (fun t : Cube.Hom I.unop ⟨1⟩ => (show A.obj (Γ.elementsMk I γ) from (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) (show (interval Γ).obj (Γ.elementsMk I γ) from ULift.up t)))
    ((@Category.assoc Cube _ I.unop ⟨1⟩ ⟨1⟩ ⟨1⟩ r.down Cube.reversal Cube.reversal).trans
      ((congrArg (Cube.comp r.down) Cube.reversal_twice).trans (@Category.comp_id Cube _ I.unop ⟨1⟩ r.down)))
theorem right : (square p).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    b.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet (Cube.comp (Cube.endpoint I.unop true) Cube.reversal)
    (Cube.comp r.down Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.endpoint_reversal, Cube.zero_meet, Cube.endpoint_reversal]
  exact ((p.val (Γ.elementsMk I γ)).property (𝟙 _)).2
end Presheaf.OriginalMaxSquare
end SquareKit.Cubical

namespace SquareKit.Cubical.Presheaf.OriginalSquareRectification
open CategoryTheory
universe u
def endpointIso {Ξ : Context.{u}} {A : Family Ξ} {a b c d : Term A}
    (h : a = c) (k : b = d) : homogeneousPath A a b ≅ homogeneousPath A c d where
  hom := {
    app := fun _ => TypeCat.ofHom (fun p => ⟨p.val, fun {y} f =>
      ⟨(p.property f).1.trans (congrArg (fun t => t.val y) h),
       (p.property f).2.trans (congrArg (fun t => t.val y) k)⟩⟩)
    naturality := fun _ _ _ => rfl }
  inv := {
    app := fun _ => TypeCat.ofHom (fun p => ⟨p.val, fun {y} f =>
      ⟨(p.property f).1.trans (congrArg (fun t => t.val y) h.symm),
       (p.property f).2.trans (congrArg (fun t => t.val y) k.symm)⟩⟩)
    naturality := fun _ _ _ => rfl }
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b : Term A} (p q : Term (homogeneousPath A a b))
    (z : Term (reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (hb : z.reindex (endpointSub (total (interval Γ)) false) = pathApp p)
    (ht : z.reindex (endpointSub (total (interval Γ)) true) = b.reindex (projection (interval Γ)))
    (hl : z.reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) = pathApp q)
    (hr : z.reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) = b.reindex (projection (interval Γ)))
noncomputable def comparison : Term (homogeneousPath (homogeneousPath A a b) p q) := by
  let l := pathApp q
  let r := b.reindex (projection (interval Γ))
  let L := homogeneousPath (reindex A (projection (interval Γ))) l r
  let s : Term L := pathLam (z.reindex (swapIntervals Γ)) hl hr
  let s' : Term L := pathLam ((OriginalMaxSquare.square q).reindex (swapIntervals Γ))
    (OriginalMaxSquare.left q) (OriginalMaxSquare.right q)
  let e₁ := pathReindexIso (reindex (reindex A (projection (interval Γ))) (projection (interval (total (interval Γ))))) l r (endpointSub Γ true)
  let e₀ := pathReindexIso (reindex (reindex A (projection (interval Γ))) (projection (interval (total (interval Γ))))) l r (endpointSub Γ false)
  have he : s.reindex (endpointSub Γ true) = s'.reindex (endpointSub Γ true) := by
    apply Term.map_injective_of_iso e₁
    apply pathApp_injective
    exact ht.trans (OriginalMaxSquare.top q).symm
  let FL := pathFilling (F.reindex (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) (hF.reindex _) l r
  let hFL := pathFilling_lawful (F.reindex (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) (hF.reindex _) l r
  let H := DependentLineEndpoint.backward FL hFL s s' (s.reindex (endpointSub Γ true)) rfl he.symm
  let j := e₀ ≪≫ endpointIso (pathApp_zero q) (show r.reindex (endpointSub Γ false) = b from rfl)
  have hp : Term.map j.hom (s.reindex (endpointSub Γ false)) = p := by
    apply pathApp_injective
    exact hb
  have hq : Term.map j.hom (s'.reindex (endpointSub Γ false)) = q := by
    apply pathApp_injective
    exact OriginalMaxSquare.bottom q
  exact Term.map (endpointIso hp hq).hom (homogeneousPathMap j.hom H)
end SquareKit.Cubical.Presheaf.OriginalSquareRectification

namespace SquareKit.Cubical.Presheaf.OriginalFiberRectification
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
def first (b : Term B) : homotopyFiber f b ⟶ A where
  app _ := TypeCat.ofHom Sigma.fst
  naturality _ _ _ := rfl
def pathOver {Δ : Context.{u}} (b : Term B) (σ : Δ ⟶ Γ) (z : Term (reindex (homotopyFiber f b) σ)) :=
  Term.map (pathReindexIso (reindex (reindex B (projection A)) (projection (interval (total A))))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    (b.reindex (projection A)) (pair σ (sigmaFst (B := reindex (homogeneousPath (reindex B (projection A)) (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A)) (b.reindex (projection A))) (liftSub A σ)) z))).hom (sigmaSnd (B := reindex (homogeneousPath (reindex B (projection A)) (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A)) (b.reindex (projection A))) (liftSub A σ)) z)
variable {a b : Term A} (p : Term (homogeneousPath B (Term.map f a) (Term.map f b)))
    (H : Term (homogeneousPath (homotopyFiber f (Term.map f b))
      (homotopyFiberIntro f (Term.map f b) a p)
      (homotopyFiberIntro f (Term.map f b) b (homogeneousRefl (Term.map f b)))))
def projected := homogeneousPathMap (first f (Term.map f b)) H
def square := pathApp (pathOver f (Term.map f b) (projection (interval Γ)) (pathApp H))
theorem bottom : (square f p H).reindex (endpointSub (total (interval Γ)) false) =
    pathApp (homogeneousPathMap f (projected f p H)) :=
  pathApp_zero (pathOver f (Term.map f b) (projection (interval Γ)) (pathApp H))
theorem top : (square f p H).reindex (endpointSub (total (interval Γ)) true) =
    (Term.map f b).reindex (projection (interval Γ)) :=
  pathApp_one (pathOver f (Term.map f b) (projection (interval Γ)) (pathApp H))
theorem left : (square f p H).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) = pathApp p := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  let y := Γ.elementsMk I γ
  have h := congrArg (fun z => z.val y) (pathApp_zero H)
  have hh := congrArg (fun z : (homotopyFiber f (Term.map f b)).obj y =>
    (show B.obj y from z.2.val.val (𝟙 (extendObj A y z.1)) r)) h
  exact hh.trans (piInverseValue_map
    (A := interval (total A)) (B := reindex (reindex B (projection A)) (projection (interval (total A))))
    (pair (𝟙 Γ) a) (p.val y).val (𝟙 y) r)
theorem right : (square f p H).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    (Term.map f b).reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  let y := Γ.elementsMk I γ
  have h := congrArg (fun z => z.val y) (pathApp_one H)
  have hh := congrArg (fun z : (homotopyFiber f (Term.map f b)).obj y =>
    (show B.obj y from z.2.val.val (𝟙 (extendObj A y z.1)) r)) h
  exact hh.trans (piInverseValue_map
    (A := interval (total A)) (B := reindex (reindex B (projection A)) (projection (interval (total A))))
    (pair (𝟙 Γ) b) ((homogeneousRefl (Term.map f b)).val y).val (𝟙 y) r)
noncomputable def comparison (F : Filling B) (hF : F.Lawful) :
    Term (homogeneousPath (homogeneousPath B (Term.map f a) (Term.map f b))
      (homogeneousPathMap f (projected f p H)) p) :=
  OriginalSquareRectification.comparison F hF (homogeneousPathMap f (projected f p H)) p
    (square f p H) (bottom f p H) (top f p H) (left f p H) (right f p H)
end SquareKit.Cubical.Presheaf.OriginalFiberRectification

namespace SquareKit.Cubical.Presheaf.OriginalChosenFiberTriangle
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
    {a b : Term A} (p : Term (homogeneousPath B (Term.map f a) (Term.map f b)))
    (c : HomotopyContractible (homotopyFiber f (Term.map f b)))
abbrev z₀ := homotopyFiberIntro f (Term.map f b) a p
abbrev z₁ := homotopyFiberIntro f (Term.map f b) b (homogeneousRefl (Term.map f b))
abbrev π := OriginalFiberRectification.first f (Term.map f b)
noncomputable def fiberPath :=
  let F := homotopyFiberFilling f (Term.map f b) FA hFA FB hFB
  let hF := homotopyFiberFilling_lawful f (Term.map f b) FA hFA FB hFB
  homogeneousConcat F hF (Term.map (NativePathSingleton.reverseIso _ _).hom (c.pathTo (z₀ f p)))
    (c.pathTo (z₁ f (b := b)))
noncomputable def selected := homogeneousConcat FA hFA
  (Term.map (NativePathSingleton.reverseIso _ _).hom (homogeneousPathMap (π f (b := b)) (c.pathTo (z₀ f p))))
  (homogeneousPathMap (π f (b := b)) (c.pathTo (z₁ f (b := b))))
theorem projected_eq : homogeneousPathMap (π f (b := b)) (fiberPath f FA hFA FB hFB p c) =
    selected f FA hFA p c := by
  let D := homogeneousPath (reindex B (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    ((Term.map f b).reindex (projection A))
  let G : Filling D := pathFilling (FB.reindex (projection (interval (total A)) ≫ projection A))
    (hFB.reindex _) _ _
  let hG := pathFilling_lawful (FB.reindex (projection (interval (total A)) ≫ projection A)) (hFB.reindex _)
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A)) ((Term.map f b).reindex (projection A))
  let p₀ := c.pathTo (z₀ f p)
  let p₁ := c.pathTo (z₁ f (b := b))
  have he : homogeneousPathMap (π f (b := b)) (Term.map (NativePathSingleton.reverseIso _ _).hom p₀) =
      Term.map (NativePathSingleton.reverseIso _ _).hom (homogeneousPathMap (π f (b := b)) p₀) := by
    apply pathApp_injective
    rfl
  exact (StructureIdentity.Coherence.SigmaConcat.concat_first FA hFA G hG
    (Term.map (NativePathSingleton.reverseIso _ _).hom p₀) p₁).trans
    (congrArg (fun t => homogeneousConcat FA hFA t (homogeneousPathMap (π f (b := b)) p₁)) he)
noncomputable def triangle : Term (homogeneousPath (homogeneousPath B (Term.map f a) (Term.map f b))
    (homogeneousPathMap f (selected f FA hFA p c)) p) :=
  Term.map (OriginalSquareRectification.endpointIso
    (congrArg (homogeneousPathMap f) (projected_eq f FA hFA FB hFB p c)) rfl).hom
    (OriginalFiberRectification.comparison f p (fiberPath f FA hFA FB hFB p c) FB hFB)
end SquareKit.Cubical.Presheaf.OriginalChosenFiberTriangle

namespace SquareKit.Cubical.Presheaf.OriginalChosenLeftTriangle
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} {f : A ⟶ B} (E : HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful) (g : B ⟶ A)
    (h : Term (homogeneousPath (reindex B (projection B))
      (Term.map (Functor.whiskerLeft (projection B).mapElements f)
        (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
abbrev σ := projection A
abbrev f' := Functor.whiskerLeft (σ (A := A)).mapElements f
abbrev g' := Functor.whiskerLeft (σ (A := A)).mapElements g
abbrev a := generic A
abbrev b := Term.map (f' (f := f)) (a (A := A))
abbrev q := homogeneousReindex h (pair (σ (A := A)) (b (f := f)))
abbrev c := NativePathSingleton.fiberAt (E.reindex (σ (A := A))) (b (f := f))
theorem selected_eq :
    OriginalChosenFiberTriangle.selected (a := Term.map (g' g) (b (f := f))) (b := a (A := A)) (f' (f := f)) (FA.reindex (σ (A := A))) (hFA.reindex _) (q g h) (c E) =
      E.chosenLeftInverse FA hFA g h := by
  apply pathApp_injective
  rfl
noncomputable def triangle :=
  let T := OriginalChosenFiberTriangle.triangle (a := Term.map (g' g) (b (f := f))) (b := a (A := A)) (f' (f := f)) (FA.reindex (σ (A := A))) (hFA.reindex _)
    (FB.reindex (σ (A := A))) (hFB.reindex _) (q g h) (c E)
  Term.map (OriginalSquareRectification.endpointIso
    (congrArg (homogeneousPathMap (f' (f := f))) (selected_eq E FA hFA g h)) rfl).hom T
end SquareKit.Cubical.Presheaf.OriginalChosenLeftTriangle

namespace SquareKit.Cubical.Presheaf.GenericTotalTriangle
open CategoryTheory StructuredIdentity
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (E : HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
noncomputable def triangle := OriginalChosenLeftTriangle.triangle E FA hFA FB hFB
  (TotalRecovery.inverse f E) (TotalRecovery.rightInverse f E)
end SquareKit.Cubical.Presheaf.GenericTotalTriangle
namespace SquareKit.Cubical.Presheaf.StructuredChosenTriangle
open CategoryTheory SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
noncomputable def domainFilling := equivalencesFilling D s t
  (NativeDecode.filling a) (NativeDecode.filling_lawful a) (NativeDecode.filling b) (NativeDecode.filling_lawful b)
noncomputable def codomainFilling : {F : Filling (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t)) // F.Lawful} :=
  let O := objectsFilling D Γ
  ⟨pathFilling (O.1.reindex (projection (interval Γ))) (O.2.reindex _) (objectOf D a s) (objectOf D b t),
    pathFilling_lawful (O.1.reindex (projection (interval Γ))) (O.2.reindex _) (objectOf D a s) (objectOf D b t)⟩
noncomputable def triangle := GenericTotalTriangle.triangle (explicitMap D a s b t) (explicitEquivalence D a s b t)
  (domainFilling D a b s t).1 (domainFilling D a b s t).2 (codomainFilling D a b s t).1 (codomainFilling D a b s t).2
end SquareKit.Cubical.Presheaf.StructuredChosenTriangle

namespace SquareKit.Cubical.Cartesian.GenericTotalTriangle
open CategoryTheory StructuredIdentity
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (E : HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
noncomputable def triangle := NativeChosenLeftTriangle.triangle E FA hFA FB hFB
  (TotalRecovery.inverse f E) (TotalRecovery.rightInverse f E)
end SquareKit.Cubical.Cartesian.GenericTotalTriangle
namespace SquareKit.Cubical.Cartesian.StructuredChosenTriangle
open CategoryTheory SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
noncomputable def domainFilling := equivalencesFilling D s t
  (NativeDecode.filling a) (NativeDecode.filling_lawful a) (NativeDecode.filling b) (NativeDecode.filling_lawful b)
noncomputable def codomainFilling : {F : Filling (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t)) // F.Lawful} :=
  let O := objectsFilling D Γ
  ⟨pathFilling (O.1.reindex (projection (interval Γ))) (O.2.reindex _) (objectOf D a s) (objectOf D b t),
    pathFilling_lawful (O.1.reindex (projection (interval Γ))) (O.2.reindex _) (objectOf D a s) (objectOf D b t)⟩
noncomputable def triangle := GenericTotalTriangle.triangle (explicitMap D a s b t) (explicitEquivalence D a s b t)
  (domainFilling D a b s t).1 (domainFilling D a b s t).2 (codomainFilling D a b s t).1 (codomainFilling D a b s t).2
end SquareKit.Cubical.Cartesian.StructuredChosenTriangle

set_option autoImplicit false
set_option warningAsError true


set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryNaturality
open CategoryTheory
open EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f g : A ⟶ B)
variable (H : Term (homogeneousPath (reindex B (projection A))
  (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
  (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
def evaluate (a : Term A) := homogeneousReindex H (pair (𝟙 Γ) a)
def square {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) :=
  pathApp (homogeneousReindex H (pair (projection (interval Γ)) (pathApp p)))
theorem square_zero {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term.reindex (square f g H p) (endpointSub (total (interval Γ)) false) =
      pathApp (homogeneousPathMap f p) := by
  exact pathApp_zero (homogeneousReindex H (pair (projection (interval Γ)) (pathApp p)))
theorem square_one {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term.reindex (square f g H p) (endpointSub (total (interval Γ)) true) =
      pathApp (homogeneousPathMap g p) := by
  exact pathApp_one (homogeneousReindex H (pair (projection (interval Γ)) (pathApp p)))
set_option backward.isDefEq.respectTransparency false in
theorem square_left {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term.reindex (square f g H p) (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) = pathApp (evaluate f g H a) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  have hp := congrArg (fun t => t.val (Γ.elementsMk I γ)) (pathApp_zero p)
  change (H.val (extendObj A (Γ.elementsMk I γ) (((pathApp p).reindex (endpointSub Γ false)).val (Γ.elementsMk I γ)))).val.val (𝟙 _) r = _
  rw [hp]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem square_right {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term.reindex (square f g H p) (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) = pathApp (evaluate f g H b) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  have hp := congrArg (fun t => t.val (Γ.elementsMk I γ)) (pathApp_one p)
  change (H.val (extendObj A (Γ.elementsMk I γ) (((pathApp p).reindex (endpointSub Γ true)).val (Γ.elementsMk I γ)))).val.val (𝟙 _) r = _
  rw [hp]
  rfl
end SquareKit.Cubical.Presheaf.RecoveryNaturality

set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.OriginalTailSquare
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} {a b : Term A} (p : Term (homogeneousPath A a b))
def clock (Γ : Context.{u}) := reverseInterval (total (interval Γ)) ≫ scaleInterval Γ
def square : Term (reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) :=
  (pathApp p).reindex (clock Γ)
theorem bottom : (square p).reindex (endpointSub (total (interval Γ)) false) = pathApp p := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.meet r.down (Cube.comp (Cube.endpoint I.unop false) Cube.reversal)⟩ = _
  erw [Cube.endpoint_reversal, Cube.meet_one]
  rfl
theorem top : (square p).reindex (endpointSub (total (interval Γ)) true) = a.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.meet r.down (Cube.comp (Cube.endpoint I.unop true) Cube.reversal)⟩ = _
  erw [Cube.endpoint_reversal, Cube.meet_zero]
  exact ((p.val (Γ.elementsMk I γ)).property (𝟙 _)).1
theorem left : (square p).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) = a.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.meet (Cube.endpoint I.unop false) (Cube.comp r.down Cube.reversal)⟩ = _
  have hz : Cube.meet (Cube.endpoint I.unop false) (Cube.comp r.down Cube.reversal) = Cube.endpoint I.unop false := by
    refine Quotient.inductionOn r.down ?_
    intro r
    exact Quotient.sound (fun i => (Expr.Conv.meet_comm _ _).trans (.meet_zero _))
  erw [hz]
  exact ((p.val (Γ.elementsMk I γ)).property (𝟙 _)).1
theorem right : (square p).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) = (pathApp p).reindex (reverseInterval Γ) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.meet (Cube.endpoint I.unop true) (Cube.comp r.down Cube.reversal)⟩ = _
  erw [Cube.one_meet]
  rfl
end SquareKit.Cubical.Presheaf.OriginalTailSquare

namespace SquareKit.Cubical.Presheaf.OriginalSideTube
open CategoryTheory
universe u
abbrev line (Γ : Context.{u}) := total (interval Γ)
abbrev sq (Γ : Context.{u}) := line (line Γ)
abbrev sqBase (Γ : Context.{u}) := projection (interval (line Γ)) ≫ projection (interval Γ)
abbrev cubeBase (Γ : Context.{u}) := projection (interval (sq Γ)) ≫ sqBase Γ
abbrev sides (Γ : Context.{u}) := (intervalFace (line Γ) false).join (intervalFace (line Γ) true)
variable {Γ : Context.{u}} {A : Family Γ}
    (l r : Term (reindex A (sqBase Γ)))
noncomputable def tube : PartialSection (reindex A (cubeBase Γ))
    ((sides Γ).reindex (projection (interval (sq Γ)))) :=
  (endpointBoundary (reindex A (cubeBase Γ)) l r).reindex (swapIntervals (line Γ))
theorem zero (z : (line (sq Γ)).Elements)
    (h : ((sides Γ).reindex (projection (interval (sq Γ)))).Full z)
    (hz : ((intervalFace (line Γ) false).reindex (projection (interval (sq Γ)))).Full z) :
    (tube l r).val z h = l.val ((projection (interval (sq Γ))).mapElements.obj
      ((swapIntervals (line Γ)).mapElements.obj z)) := by
  change (endpointBoundary (reindex A (cubeBase Γ)) l r).val ((swapIntervals (line Γ)).mapElements.obj z) h = _
  exact (endpointBoundary_zero (reindex A (cubeBase Γ)) l r ((swapIntervals (line Γ)).mapElements.obj z) h hz).trans
    (eq_of_heq (endpointSection_val (reindex A (cubeBase Γ)) false l ((swapIntervals (line Γ)).mapElements.obj z) hz))
theorem one (z : (line (sq Γ)).Elements)
    (h : ((sides Γ).reindex (projection (interval (sq Γ)))).Full z)
    (hz : ((intervalFace (line Γ) true).reindex (projection (interval (sq Γ)))).Full z) :
    (tube l r).val z h = r.val ((projection (interval (sq Γ))).mapElements.obj
      ((swapIntervals (line Γ)).mapElements.obj z)) := by
  change (endpointBoundary (reindex A (cubeBase Γ)) l r).val ((swapIntervals (line Γ)).mapElements.obj z) h = _
  exact (endpointBoundary_one (reindex A (cubeBase Γ)) l r ((swapIntervals (line Γ)).mapElements.obj z) h hz).trans
    (eq_of_heq (endpointSection_val (reindex A (cubeBase Γ)) true r ((swapIntervals (line Γ)).mapElements.obj z) hz))
end SquareKit.Cubical.Presheaf.OriginalSideTube

namespace SquareKit.Cubical.Presheaf.OriginalSquareCancellation
open CategoryTheory OriginalSideTube
universe u
variable {Γ : Context.{u}} {A : Family Γ} {a b c : Term A}
    (p q : Term (homogeneousPath A a b)) (R : Term (homogeneousPath A b c))
abbrev row (p : Term (homogeneousPath A a b)) := (pathApp p).reindex (projection (interval (line Γ)))
abbrev tail := OriginalTailSquare.square R
abbrev swapXY (Γ : Context.{u}) := liftSub (interval (sq Γ)) (swapIntervals Γ)
abbrev faceX (Γ : Context.{u}) := (sides Γ).reindex (swapIntervals Γ)
abbrev faces (Γ : Context.{u}) := (sides Γ).join (faceX Γ)
noncomputable def tubeY := OriginalSideTube.tube (row p) (tail R)
noncomputable def tubeX := (OriginalSideTube.tube (row q) (tail R)).reindex (swapXY Γ)
theorem compatible : (tubeY p R).Compatible (tubeX q R) := by
  intro z hy hx
  rcases (Cofibration.full_join _ _ ((projection (interval (sq Γ))).mapElements.obj z)).mp hy with hy0 | hy1
  · rcases (Cofibration.full_join _ _ ((swapIntervals Γ).mapElements.obj
      ((projection (interval (sq Γ))).mapElements.obj z))).mp hx with hx0 | hx1
    · change (OriginalSideTube.tube (row p) (tail R)).val z hy =
        (OriginalSideTube.tube (row q) (tail R)).val ((swapXY Γ).mapElements.obj z) hx
      erw [OriginalSideTube.zero _ _ z hy hy0, OriginalSideTube.zero _ _ ((swapXY Γ).mapElements.obj z) hx hx0]
      have ey := (Cofibration.full_endpoint (generic (interval (line Γ))) false _).mp hy0
      have ex := (Cofibration.full_endpoint (generic (interval (line Γ))) false _).mp hx0
      rcases z with @⟨I, ⟨⟨γ,x⟩,y⟩,k⟩
      change y = ⟨Cube.endpoint I.unop false⟩ at ey
      change x = ⟨Cube.endpoint I.unop false⟩ at ex
      subst y
      subst x
      exact (congrArg (fun t => t.val (Γ.elementsMk I γ)) (pathApp_zero p)).trans
        (congrArg (fun t => t.val (Γ.elementsMk I γ)) (pathApp_zero q)).symm
    · change (OriginalSideTube.tube (row p) (tail R)).val z hy =
        (OriginalSideTube.tube (row q) (tail R)).val ((swapXY Γ).mapElements.obj z) hx
      erw [OriginalSideTube.zero _ _ z hy hy0, OriginalSideTube.one _ _ ((swapXY Γ).mapElements.obj z) hx hx1]
      have ey := (Cofibration.full_endpoint (generic (interval (line Γ))) false _).mp hy0
      have ex := (Cofibration.full_endpoint (generic (interval (line Γ))) true _).mp hx1
      rcases z with @⟨I, ⟨⟨γ,x⟩,y⟩,k⟩
      change y = ⟨Cube.endpoint I.unop false⟩ at ey
      change x = ⟨Cube.endpoint I.unop true⟩ at ex
      subst y
      subst x
      exact (congrArg (fun t => t.val (Γ.elementsMk I γ)) (pathApp_one p)).trans
        (congrArg (fun t => t.val (extendObj (interval Γ) (Γ.elementsMk I γ) k)) (OriginalTailSquare.left R)).symm
  · rcases (Cofibration.full_join _ _ ((swapIntervals Γ).mapElements.obj
      ((projection (interval (sq Γ))).mapElements.obj z))).mp hx with hx0 | hx1
    · change (OriginalSideTube.tube (row p) (tail R)).val z hy =
        (OriginalSideTube.tube (row q) (tail R)).val ((swapXY Γ).mapElements.obj z) hx
      erw [OriginalSideTube.one _ _ z hy hy1, OriginalSideTube.zero _ _ ((swapXY Γ).mapElements.obj z) hx hx0]
      have ey := (Cofibration.full_endpoint (generic (interval (line Γ))) true _).mp hy1
      have ex := (Cofibration.full_endpoint (generic (interval (line Γ))) false _).mp hx0
      rcases z with @⟨I, ⟨⟨γ,x⟩,y⟩,k⟩
      change y = ⟨Cube.endpoint I.unop true⟩ at ey
      change x = ⟨Cube.endpoint I.unop false⟩ at ex
      subst y
      subst x
      exact (congrArg (fun t => t.val (extendObj (interval Γ) (Γ.elementsMk I γ) k)) (OriginalTailSquare.left R)).trans
        (congrArg (fun t => t.val (Γ.elementsMk I γ)) (pathApp_one q)).symm
    · change (OriginalSideTube.tube (row p) (tail R)).val z hy =
        (OriginalSideTube.tube (row q) (tail R)).val ((swapXY Γ).mapElements.obj z) hx
      erw [OriginalSideTube.one _ _ z hy hy1, OriginalSideTube.one _ _ ((swapXY Γ).mapElements.obj z) hx hx1]
      have ey := (Cofibration.full_endpoint (generic (interval (line Γ))) true _).mp hy1
      have ex := (Cofibration.full_endpoint (generic (interval (line Γ))) true _).mp hx1
      rcases z with @⟨I, ⟨⟨γ,x⟩,y⟩,k⟩
      change y = ⟨Cube.endpoint I.unop true⟩ at ey
      change x = ⟨Cube.endpoint I.unop true⟩ at ex
      subst y
      subst x
      rfl
noncomputable def tube : PartialSection (reindex A (cubeBase Γ))
    ((faces Γ).reindex (projection (interval (sq Γ)))) :=
  (tubeY p R).glue (tubeX q R) (compatible p q R)
end SquareKit.Cubical.Presheaf.OriginalSquareCancellation

namespace SquareKit.Cubical.Presheaf.OriginalSideTube
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ}
    (l r z : Term (reindex A (sqBase Γ)))
    (hl : l.reindex (endpointSub (line Γ) false) = z.reindex (endpointSub (line Γ) false))
    (hr : r.reindex (endpointSub (line Γ) false) = z.reindex (endpointSub (line Γ) true))
include hl hr in
theorem source (x : (sq Γ).Elements) (h : (sides Γ).Full x) :
    (tube l r).val ((endpointSub (sq Γ) false).mapElements.obj x) h = z.val x := by
  rcases (Cofibration.full_join _ _ x).mp h with h0 | h1
  · erw [zero l r ((endpointSub (sq Γ) false).mapElements.obj x) h h0]
    have e := (Cofibration.full_endpoint (generic (interval (line Γ))) false x).mp h0
    rcases x with @⟨I, ⟨γ,x⟩,y⟩
    change y = ⟨Cube.endpoint I.unop false⟩ at e
    subst y
    exact congrArg (fun t => t.val (extendObj (interval Γ) (Γ.elementsMk I γ) x)) hl
  · erw [one l r ((endpointSub (sq Γ) false).mapElements.obj x) h h1]
    have e := (Cofibration.full_endpoint (generic (interval (line Γ))) true x).mp h1
    rcases x with @⟨I, ⟨γ,x⟩,y⟩
    change y = ⟨Cube.endpoint I.unop true⟩ at e
    subst y
    exact congrArg (fun t => t.val (extendObj (interval Γ) (Γ.elementsMk I γ) x)) hr
end SquareKit.Cubical.Presheaf.OriginalSideTube

namespace SquareKit.Cubical.Presheaf.OriginalSquareCancellation
open CategoryTheory OriginalSideTube
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b c : Term A} (p q : Term (homogeneousPath A a b)) (R : Term (homogeneousPath A b c))
    (z : Term (reindex A (sqBase Γ)))
    (hb : z.reindex (endpointSub (line Γ) false) = pathApp p)
    (ht : z.reindex (endpointSub (line Γ) true) = pathApp R)
    (hl : z.reindex (liftSub (interval (line Γ)) (endpointSub Γ false)) = pathApp q)
    (hr : z.reindex (liftSub (interval (line Γ)) (endpointSub Γ true)) = pathApp R)
noncomputable def box : OpenBox (reindex A (cubeBase Γ)) (faces Γ) where
  tube := tube p q R
  base := z
  boundary x h := by
    rcases (Cofibration.full_join _ _ x).mp h with hy | hx
    · exact (glueValue_left (tubeY p R) (tubeX q R) _ h hy).trans
        (OriginalSideTube.source (row p) (tail R) z hb.symm ((OriginalTailSquare.bottom R).trans ht.symm) x hy)
    · exact (glueValue_right (tubeY p R) (tubeX q R) (compatible p q R) _ h hx).trans
        (OriginalSideTube.source (row q) (tail R) (z.reindex (swapIntervals Γ)) hl.symm
          ((OriginalTailSquare.bottom R).trans hr.symm) ((swapIntervals Γ).mapElements.obj x) hx)
noncomputable def filling := F.fill (cubeBase Γ) (faces Γ) (box p q R z hb ht hl hr)
noncomputable def result := (filling F p q R z hb ht hl hr).reindex (endpointSub (sq Γ) true)

include hF in
theorem fillingY (x : (line (sq Γ)).Elements)
    (hy : ((sides Γ).reindex (projection (interval (sq Γ)))).Full x) :
    (filling F p q R z hb ht hl hr).val x = (tubeY p R).val x hy := by
  have h : ((faces Γ).reindex (projection (interval (sq Γ)))).Full x :=
    (Cofibration.full_join _ _ ((projection (interval (sq Γ))).mapElements.obj x)).mpr (Or.inl hy)
  exact ((hF.fills _ _ (box p q R z hb ht hl hr)).2 x h).trans
    (glueValue_left (tubeY p R) (tubeX q R) x h hy)
include hF in
theorem fillingX (x : (line (sq Γ)).Elements)
    (hx : ((faceX Γ).reindex (projection (interval (sq Γ)))).Full x) :
    (filling F p q R z hb ht hl hr).val x = (tubeX q R).val x hx := by
  have h : ((faces Γ).reindex (projection (interval (sq Γ)))).Full x :=
    (Cofibration.full_join _ _ ((projection (interval (sq Γ))).mapElements.obj x)).mpr (Or.inr hx)
  exact ((hF.fills _ _ (box p q R z hb ht hl hr)).2 x h).trans
    (glueValue_right (tubeY p R) (tubeX q R) (compatible p q R) x h hx)
include hF in
theorem bottom : (result F p q R z hb ht hl hr).reindex (endpointSub (line Γ) false) = pathApp p := by
  apply Term.ext
  intro x
  let w := (endpointSub (sq Γ) true).mapElements.obj ((endpointSub (line Γ) false).mapElements.obj x)
  have he : (intervalFace (line Γ) false).Full ((projection (interval (sq Γ))).mapElements.obj w) :=
    (Cofibration.full_endpoint (generic (interval (line Γ))) false _).mpr rfl
  have hside : (sides Γ).Full ((projection (interval (sq Γ))).mapElements.obj w) :=
    (Cofibration.full_join _ _ _).mpr (Or.inl he)
  have e := (fillingY F hF p q R z hb ht hl hr w hside).trans
    (OriginalSideTube.zero (row p) (tail R) w hside he)
  exact e
include hF in
theorem top : (result F p q R z hb ht hl hr).reindex (endpointSub (line Γ) true) = b.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  let w := (endpointSub (sq Γ) true).mapElements.obj ((endpointSub (line Γ) true).mapElements.obj x)
  have he : (intervalFace (line Γ) true).Full ((projection (interval (sq Γ))).mapElements.obj w) :=
    (Cofibration.full_endpoint (generic (interval (line Γ))) true _).mpr rfl
  have hside : (sides Γ).Full ((projection (interval (sq Γ))).mapElements.obj w) :=
    (Cofibration.full_join _ _ _).mpr (Or.inr he)
  have e := (fillingY F hF p q R z hb ht hl hr w hside).trans
    (OriginalSideTube.one (row p) (tail R) w hside he)
  exact e.trans (congrArg (fun t => t.val x) (OriginalTailSquare.top R))
include hF in
theorem left : (result F p q R z hb ht hl hr).reindex (liftSub (interval (line Γ)) (endpointSub Γ false)) = pathApp q := by
  apply Term.ext
  intro x
  let w := (endpointSub (sq Γ) true).mapElements.obj ((liftSub (interval (line Γ)) (endpointSub Γ false)).mapElements.obj x)
  have he : (intervalFace (line Γ) false).Full ((swapIntervals Γ).mapElements.obj ((projection (interval (sq Γ))).mapElements.obj w)) :=
    (Cofibration.full_endpoint (generic (interval (line Γ))) false _).mpr rfl
  have hside : (sides Γ).Full ((swapIntervals Γ).mapElements.obj ((projection (interval (sq Γ))).mapElements.obj w)) :=
    (Cofibration.full_join _ _ _).mpr (Or.inl he)
  have e := (fillingX F hF p q R z hb ht hl hr w hside).trans
    (OriginalSideTube.zero (row q) (tail R) ((swapXY Γ).mapElements.obj w) hside he)
  exact e
include hF in
theorem right : (result F p q R z hb ht hl hr).reindex (liftSub (interval (line Γ)) (endpointSub Γ true)) = b.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  let w := (endpointSub (sq Γ) true).mapElements.obj ((liftSub (interval (line Γ)) (endpointSub Γ true)).mapElements.obj x)
  have he : (intervalFace (line Γ) true).Full ((swapIntervals Γ).mapElements.obj ((projection (interval (sq Γ))).mapElements.obj w)) :=
    (Cofibration.full_endpoint (generic (interval (line Γ))) true _).mpr rfl
  have hside : (sides Γ).Full ((swapIntervals Γ).mapElements.obj ((projection (interval (sq Γ))).mapElements.obj w)) :=
    (Cofibration.full_join _ _ _).mpr (Or.inr he)
  have e := (fillingX F hF p q R z hb ht hl hr w hside).trans
    (OriginalSideTube.one (row q) (tail R) ((swapXY Γ).mapElements.obj w) hside he)
  exact e.trans (congrArg (fun t => t.val x) (OriginalTailSquare.top R))
noncomputable def comparison : Term (homogeneousPath (homogeneousPath A a b) p q) :=
  OriginalSquareRectification.comparison F hF p q (result F p q R z hb ht hl hr)
    (bottom F hF p q R z hb ht hl hr) (top F hF p q R z hb ht hl hr)
    (left F hF p q R z hb ht hl hr) (right F hF p q R z hb ht hl hr)
end SquareKit.Cubical.Presheaf.OriginalSquareCancellation




namespace SquareKit.Cubical.Presheaf.RecoverySelfNaturality
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    (f : A ⟶ A)
    (H : Term (homogeneousPath (reindex A (projection A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A)) (generic A)))
    (a : Term A)
noncomputable def comparison : Term (homogeneousPath
    (homogeneousPath A (Term.map f (Term.map f a)) (Term.map f a))
    (homogeneousPathMap f (RecoveryNaturality.evaluate f (𝟙 A) H a))
    (RecoveryNaturality.evaluate f (𝟙 A) H (Term.map f a))) := by
  let R := RecoveryNaturality.evaluate f (𝟙 A) H a
  exact OriginalSquareCancellation.comparison F hF (homogeneousPathMap f R)
    (RecoveryNaturality.evaluate f (𝟙 A) H (Term.map f a)) R
    (RecoveryNaturality.square f (𝟙 A) H R)
    (RecoveryNaturality.square_zero f (𝟙 A) H R)
    (RecoveryNaturality.square_one f (𝟙 A) H R)
    (RecoveryNaturality.square_left f (𝟙 A) H R)
    (RecoveryNaturality.square_right f (𝟙 A) H R)
end SquareKit.Cubical.Presheaf.RecoverySelfNaturality

namespace SquareKit.Cubical.Presheaf.OtherChosenTriangle
open CategoryTheory
universe u
variable {Γ : Context.{u+1}} {A B : Family Γ} {f : A ⟶ B} (E : HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful) (g : B ⟶ A)
    (H : Term (homogeneousPath (reindex B (projection B))
      (Term.map (Functor.whiskerLeft (projection B).mapElements f)
        (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
    (b : Term B)
abbrev R := homogeneousReindex H (pair (𝟙 Γ) b)
noncomputable def L := homogeneousReindex (E.chosenLeftInverse FA hFA g H) (pair (𝟙 Γ) (Term.map g b))
noncomputable def mapped : Term (homogeneousPath
    (homogeneousPath B (Term.map f (Term.map g (Term.map f (Term.map g b)))) (Term.map f (Term.map g b)))
    (homogeneousPathMap f (homogeneousPathMap g (R g H b)))
    (homogeneousPathMap f (L E FA hFA g H b))) := by
  let S := RecoverySelfNaturality.comparison FB hFB (g ≫ f) H b
  let σ := pair (𝟙 Γ) (Term.map g b)
  let f' := Functor.whiskerLeft (projection A).mapElements f
  let g' := Functor.whiskerLeft (projection A).mapElements g
  let v := Term.map f' (generic A)
  let J := EquivalenceFamilies.homogeneousReindexIso (reindex B (projection A))
    (Term.map f' (Term.map g' v)) v σ
  let T := homogeneousPathMap J.hom (homogeneousReindex
    (OriginalChosenLeftTriangle.triangle E FA hFA FB hFB g H) σ)
  let F := pathFilling (FB.reindex (projection (interval Γ))) (hFB.reindex _)
    (Term.map f (Term.map g (Term.map f (Term.map g b)))) (Term.map f (Term.map g b))
  let hF := pathFilling_lawful (FB.reindex (projection (interval Γ))) (hFB.reindex _)
    (Term.map f (Term.map g (Term.map f (Term.map g b)))) (Term.map f (Term.map g b))
  exact homogeneousConcat F hF S (Term.map (NativePathSingleton.reverseIso _ _).hom T)
noncomputable def comparison : Term (homogeneousPath
    (homogeneousPath A (Term.map g (Term.map f (Term.map g b))) (Term.map g b))
    (homogeneousPathMap g (R g H b)) (L E FA hFA g H b)) := by
  let x := Term.map g (Term.map f (Term.map g b))
  let y := Term.map g b
  let F := pathFilling (FA.reindex (projection (interval Γ))) (hFA.reindex _) x y
  let hF := pathFilling_lawful (FA.reindex (projection (interval Γ))) (hFA.reindex _) x y
  exact StructureIdentity.Coherence.reflectPath (HomotopyLevels.pathMap f x y)
    (HomotopyLevels.pathMapEquivalence f E FA hFA FB hFB x y) F hF
    (homogeneousPathMap g (R g H b)) (L E FA hFA g H b)
    (by
      have hp (v : Term (homogeneousPath A x y)) :
          Term.map (HomotopyLevels.pathMap f x y) v = homogeneousPathMap f v := by
        apply pathApp_injective
        rfl
      exact Term.map (OriginalSquareRectification.endpointIso
        (hp (homogeneousPathMap g (R g H b))).symm (hp (L E FA hFA g H b)).symm).hom
        (mapped E FA hFA FB hFB g H b))
end SquareKit.Cubical.Presheaf.OtherChosenTriangle

namespace SquareKit.Cubical.Presheaf.StructuredChosenTriangle
open CategoryTheory SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
noncomputable def otherTriangle
    (p : Term (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))) :=
  OtherChosenTriangle.comparison (explicitEquivalence D a s b t)
    (domainFilling D a b s t).1 (domainFilling D a b s t).2
    (codomainFilling D a b s t).1 (codomainFilling D a b s t).2
    (explicitInverse D a s b t) (explicitRightInverse D a s b t) p
end SquareKit.Cubical.Presheaf.StructuredChosenTriangle
