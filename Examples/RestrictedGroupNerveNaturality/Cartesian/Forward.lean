import Examples.RestrictedGroupNerveNaturality.Cartesian.WholeComparison
import SquareKit.Internal.Cubical.CartesianEquivalenceIsoTransport
import Examples.RestrictedGroupNerveSubstitution
import Examples.RestrictedGroupNerveNaturality.Cartesian.SuppliedNaturality
import Examples.RestrictedGroupNerveNaturality.Cartesian.RightInverseComparison
import SquareKit.Internal.Cubical.CartesianNativeStructureMapNaturality

/- EndpointPathBody -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWholeValues
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} {a b c d : Term A}
theorem endpoint_pathApp (ha : a = c) (hb : b = d) (p : Term (homogeneousPath A a b)) :
    pathApp (Term.map (PathMapCoherence.endpointIso ha hb).hom p) = pathApp p := by
  cases ha
  cases hb
  rfl
end SquareKit.Cubical.Cartesian.RecoveryWholeValues
end

/- FiberReflexive -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryCodeChange
open CategoryTheory Glue EquivalenceIsoTransport
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
theorem forward_refl (ρ : Δ ⟶ total B)
    (z : Term (reindex (fiber f) ρ)) :
    forward (Iso.refl A) (Iso.refl B) f ρ z = z := by
  apply generic_fiber_term_ext f ρ
  · rfl
  · apply heq_of_pathApp_eq
    have h := genericFiberPath_intro f ρ
      (genericFiberFst f ρ z) (forwardPath (Iso.refl A) (Iso.refl B) f ρ z)
    refine (congrArg pathApp h).trans ?_
    apply Term.ext
    intro x
    rfl

theorem fiberIso_refl : EquivalenceIsoTransport.fiberIso (Iso.refl A) (Iso.refl B) f = Iso.refl (fiber f) := by
  apply Iso.ext
  let ρ := projection (fiber f)
  let z := generic (fiber f)
  have h := (forward_natural (Iso.refl A) (Iso.refl B) f
    (projection (oldFiber (Iso.refl B) f)) (pair ρ z)
    (generic (oldFiber (Iso.refl B) f))).symm
  have k := h.trans (forward_refl f ρ z)
  ext x c
  exact congrArg (fun t => t.val (extendObj (fiber f) x c)) k
end SquareKit.Cubical.Cartesian.RecoveryCodeChange
end

/- ConjugateReflexive -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryCodeChange
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} {f : A ⟶ B}
theorem equivalence_ext {E F : HomotopyEquivalence f} (h : E.fibers = F.fibers) : E = F := by
  cases E
  cases F
  cases h
  rfl

theorem contractible_map_refl (c : Contractible A) :
    Contractible.map (Iso.refl A) c = c := by
  apply Contractible.ext
  · rfl
  · intros
    rfl

theorem contractible_reindex_id (c : Contractible A) :
    c.reindex (𝟙 Γ) = c := by
  apply Contractible.ext
  · rfl
  · intros
    rfl

theorem conjugate_refl (E : HomotopyEquivalence f) :
    HEq (E.conjugateIso (Iso.refl A) (Iso.refl B)) E := by
  apply heq_of_eq
  apply equivalence_ext
  change Contractible.map (EquivalenceIsoTransport.fiberIso (Iso.refl A) (Iso.refl B) f)
    (E.fibers.reindex (EquivalenceIsoTransport.targetSub (Iso.refl B))) = E.fibers
  rw [fiberIso_refl]
  exact (contractible_map_refl (E.fibers.reindex (𝟙 (total B)))).trans
    (contractible_reindex_id E.fibers)
end SquareKit.Cubical.Cartesian.RecoveryCodeChange
end

/- ConjugateCodeChange -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryCodeChange
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
theorem conjugate_eqToIso_heq (h : A = B) (f : A ⟶ A)
    (E : HomotopyEquivalence f) :
    HEq (E.conjugateIso (eqToIso h).symm (eqToIso h)) E := by
  cases h
  exact conjugate_refl E
theorem conjugate_cast_heq (h : A = B) (i : A ≅ B) (hi : i = eqToIso h)
    (f : A ⟶ A) (g : B ⟶ B) (hg : i.inv ≫ f ≫ i.hom = g)
    (E : HomotopyEquivalence f) :
    HEq ((congrArg HomotopyEquivalence hg).mp (E.conjugateIso i.symm i)) E := by
  refine (cast_heq _ _).trans ?_
  cases hi
  exact conjugate_eqToIso_heq h f E
end SquareKit.Cubical.Cartesian.RecoveryCodeChange
end

/- StructuredCodeChange -/
section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.CartesianRecoveryCodeChange
open CategoryTheory SquareKit.Cubical.Cartesian
universe u
variable {Ξ : Context.{u+1}} {a b : Ξ ⟶ smallFamilyCodes.{u}}
noncomputable def rawPath (a : Ξ ⟶ smallFamilyCodes.{u})
    (s : Term (SmallUniverse.liftedDecode a))
    (f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode a)
    (E : HomotopyEquivalence f)
    (P : Term (homogeneousPath (SmallUniverse.liftedDecode a) (Term.map f s) s)) :=
  Term.map (StructuredIdentity.UaComparison.explicitMap .carrier a s a s)
    (Pointed.Correction.FullPointed.endpoint s s f E P)
theorem structured_path_heq (h : a = b)
    (s : Term (SmallUniverse.liftedDecode a)) (t : Term (SmallUniverse.liftedDecode b))
    (hs : HEq s t)
    (f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode a)
    (g : SmallUniverse.liftedDecode b ⟶ SmallUniverse.liftedDecode b) (hf : HEq f g)
    (E : HomotopyEquivalence f) (F : HomotopyEquivalence g) (hE : HEq E F)
    (P : Term (homogeneousPath (SmallUniverse.liftedDecode a) (Term.map f s) s))
    (Q : Term (homogeneousPath (SmallUniverse.liftedDecode b) (Term.map g t) t))
    (hP : HEq P Q) :
    HEq (rawPath a s f E P)
      (rawPath b t g F Q) := by
  cases h
  cases eq_of_heq hs
  cases eq_of_heq hf
  cases eq_of_heq hE
  cases eq_of_heq hP
  rfl
theorem structured_body_eq (h : a = b)
    (s : Term (SmallUniverse.liftedDecode a)) (t : Term (SmallUniverse.liftedDecode b))
    (hs : HEq s t)
    (f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode a)
    (g : SmallUniverse.liftedDecode b ⟶ SmallUniverse.liftedDecode b) (hf : HEq f g)
    (E : HomotopyEquivalence f) (F : HomotopyEquivalence g) (hE : HEq E F)
    (P : Term (homogeneousPath (SmallUniverse.liftedDecode a) (Term.map f s) s))
    (Q : Term (homogeneousPath (SmallUniverse.liftedDecode b) (Term.map g t) t))
    (hP : HEq P Q) :
    pathApp (rawPath a s f E P) =
      pathApp (rawPath b t g F Q) := by
  cases h
  cases eq_of_heq hs
  cases eq_of_heq hf
  cases eq_of_heq hE
  cases eq_of_heq hP
  rfl
end Examples.RestrictedGroupNerveComparison.CartesianRecoveryCodeChange
end

/- PresentationObservations -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryCodeChange
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
theorem term_map_eqToIso_heq (h : A = B) (s : Term A) :
    HEq (Term.map (eqToIso h).hom s) s := by
  cases h
  rfl

theorem conjugate_map_eqToIso_heq (h : A = B) (i : A ≅ B) (hi : i = eqToIso h)
    (f : A ⟶ A) (g : B ⟶ B) (hg : i.inv ≫ f ≫ i.hom = g) : HEq g f := by
  cases hi
  cases h
  cases hg
  rfl

theorem point_eqToIso_heq (h : A = B) (i : A ≅ B) (hi : i = eqToIso h)
    (s : Term A) (t : Term B) (ht : Term.map i.hom s = t) : HEq t s := by
  cases hi
  cases ht
  exact term_map_eqToIso_heq h s

theorem path_map_eqToIso_heq (h : A = B) (i : A ≅ B) (hi : i = eqToIso h)
    {s t : Term A} (p : Term (homogeneousPath A s t))
    {s' t' : Term B} (q : Term (homogeneousPath B s' t'))
    (hp : pathApp (homogeneousPathMap i.hom p) = pathApp q) : HEq q p := by
  cases hi
  cases h
  apply HEq.symm
  apply heq_of_pathApp_eq
  exact hp
end SquareKit.Cubical.Cartesian.RecoveryCodeChange
end

/- RebuiltTargetWitness -/
section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.CartesianRecoveryCodeChange
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
theorem target_witness_heq (e : G ≃* G)
    (E : Cartesian.HomotopyEquivalence (targetAut G Γ e).hom) :
    HEq (RebuiltRepresentation.targetWitness G σ e E) (E.reindex (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ))) :=
  Cartesian.RecoveryCodeChange.conjugate_cast_heq _ _
    (RebuiltRepresentation.targetDecoder_eq G σ) _ _
    (RebuiltRepresentation.targetConjugate G σ e) (E.reindex (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)))
end Examples.RestrictedGroupNerveComparison.CartesianRecoveryCodeChange
end

/- RebuiltTargetObservations -/
section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.CartesianRecoveryCodeChange
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
theorem target_point_heq :
    HEq (Pointed.targetPoint G Δ)
      (Cartesian.Term.reindex (Pointed.targetPoint G Γ) (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ))) :=
  Cartesian.RecoveryCodeChange.point_eqToIso_heq _ _ rfl _ _
    (RebuiltPointSubstitution.targetPoint G σ)
theorem target_map_heq (e : G ≃* G) :
    HEq (targetAut G Δ e).hom
      (Functor.whiskerLeft (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)).mapElements (targetAut G Γ e).hom) :=
  Cartesian.RecoveryCodeChange.conjugate_map_eqToIso_heq _ _
    (RebuiltRepresentation.targetDecoder_eq G σ) _ _
    (RebuiltRepresentation.targetConjugate G σ e)
theorem target_preservation_heq (e : G ≃* G) (g : G) :
    HEq (Pointed.targetPreservationTerm G Δ e g)
      (Cartesian.homogeneousReindex (Pointed.targetPreservationTerm G Γ e g) (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ))) :=
  Cartesian.RecoveryCodeChange.path_map_eqToIso_heq _ _
    (RebuiltRepresentation.targetDecoder_eq G σ) _ _
    (RebuiltRepresentation.targetPreservation G σ e g)
end Examples.RestrictedGroupNerveComparison.CartesianRecoveryCodeChange
end

/- RebuiltTargetStructured -/
section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.CartesianRecoveryCodeChange
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
theorem target_structured_body (e : G ≃* G)
    (E : Cartesian.HomotopyEquivalence (targetAut G Γ e).hom) (g : G) :
    Cartesian.pathApp (Pointed.targetStructuredPath G Δ e
      (RebuiltRepresentation.targetWitness G σ e E) g) =
    Cartesian.pathApp (rawPath
      (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ) ≫ targetCode G Γ)
      (Cartesian.Term.reindex (Pointed.targetPoint G Γ) (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)))
      (Functor.whiskerLeft (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)).mapElements (targetAut G Γ e).hom)
      (E.reindex (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)))
      (Cartesian.homogeneousReindex (Pointed.targetPreservationTerm G Γ e g) (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)))) :=
  structured_body_eq (Cartesian.GroupNerve.code_reindex G (Functor.whiskerLeft Cartesian.inclusion.op σ)) _ _ (target_point_heq G σ)
    _ _ (target_map_heq G σ e) _ _ (target_witness_heq G σ e E)
    _ _ (target_preservation_heq G σ e g)
end Examples.RestrictedGroupNerveComparison.CartesianRecoveryCodeChange
end

/- RebuiltForwardLeft -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.CartesianRecoveryCodeChange
open CategoryTheory SquareKit.Cubical SquareKit.Cubical.Cartesian
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
  (e : G ≃* G) (E : HomotopyEquivalence (targetAut G Γ e).hom) (g : G)
theorem target_reindex_body :
    pathApp (RebuiltPointSubstitution.targetPath G σ (Pointed.targetStructuredPath G Γ e E g)) =
    pathApp (RecoverySuppliedWhole.reindexPath
      (targetCode G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ) (raisedSub (Functor.whiskerLeft inclusion.op σ))
      (Pointed.targetStructuredPath G Γ e E g)) := by
  let q := homogeneousPathMap
    (StructureIdentity.Native.objectsReindexIso .carrier (raisedSub (Functor.whiskerLeft inclusion.op σ))).hom
    (homogeneousReindex (Pointed.targetStructuredPath G Γ e E g) (raisedSub (Functor.whiskerLeft inclusion.op σ)))
  have h₀ := RecoveryWholeValues.endpoint_pathApp
    (RebuiltPointSubstitution.targetObject G σ) (RebuiltPointSubstitution.targetObject G σ) q
  have h₁ := RecoveryWholeValues.endpoint_pathApp
    (StructureIdentity.Native.objectOf_reindex .carrier (targetCode G Γ) (Pointed.targetPoint G Γ) (raisedSub (Functor.whiskerLeft inclusion.op σ)))
    (StructureIdentity.Native.objectOf_reindex .carrier (targetCode G Γ) (Pointed.targetPoint G Γ) (raisedSub (Functor.whiskerLeft inclusion.op σ))) q
  exact h₀.trans h₁.symm
end Examples.RestrictedGroupNerveComparison.CartesianRecoveryCodeChange
end

/- RebuiltForwardConsumer -/
section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.CartesianRecoveryCodeChange
open CategoryTheory SquareKit.Cubical SquareKit.Cubical.Cartesian
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
  (e : G ≃* G) (E : HomotopyEquivalence (targetAut G Γ e).hom) (g : G)
theorem target_generic_path : Pointed.targetStructuredPath G Γ e E g =
    RecoverySuppliedWhole.genericPath (targetCode G Γ) (targetAut G Γ e).hom E
      (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ) (Pointed.targetPreservationTerm G Γ e g) := rfl
theorem target_structured_generic_body :
    pathApp (Pointed.targetStructuredPath G Δ e (RebuiltRepresentation.targetWitness G σ e E) g) =
    pathApp (RecoverySuppliedWhole.genericPath
      (raisedSub (Functor.whiskerLeft inclusion.op σ) ≫ targetCode G Γ)
      (Functor.whiskerLeft (raisedSub (Functor.whiskerLeft inclusion.op σ)).mapElements (targetAut G Γ e).hom)
      (E.reindex (raisedSub (Functor.whiskerLeft inclusion.op σ)))
      (Term.reindex (Pointed.targetPoint G Γ) (raisedSub (Functor.whiskerLeft inclusion.op σ)))
      (Term.reindex (Pointed.targetPoint G Γ) (raisedSub (Functor.whiskerLeft inclusion.op σ)))
      (homogeneousReindex (Pointed.targetPreservationTerm G Γ e g) (raisedSub (Functor.whiskerLeft inclusion.op σ)))) :=
  target_structured_body G σ e E g
noncomputable def targetForwardFromGeneric := fun H => RecoveryHigherBodies.comparison
  (RebuiltPointSubstitution.targetPath G σ (Pointed.targetStructuredPath G Γ e E g))
  (Pointed.targetStructuredPath G Δ e (RebuiltRepresentation.targetWitness G σ e E) g)
  (RecoverySuppliedWhole.reindexPath
    (targetCode G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ)
    (raisedSub (Functor.whiskerLeft inclusion.op σ)) (Pointed.targetStructuredPath G Γ e E g))
  (RecoverySuppliedWhole.genericPath
    (raisedSub (Functor.whiskerLeft inclusion.op σ) ≫ targetCode G Γ)
    (Functor.whiskerLeft (raisedSub (Functor.whiskerLeft inclusion.op σ)).mapElements (targetAut G Γ e).hom)
    (E.reindex (raisedSub (Functor.whiskerLeft inclusion.op σ)))
    (Term.reindex (Pointed.targetPoint G Γ) (raisedSub (Functor.whiskerLeft inclusion.op σ)))
    (Term.reindex (Pointed.targetPoint G Γ) (raisedSub (Functor.whiskerLeft inclusion.op σ)))
    (homogeneousReindex (Pointed.targetPreservationTerm G Γ e g) (raisedSub (Functor.whiskerLeft inclusion.op σ))))
  H (target_reindex_body G σ e E g) (target_structured_generic_body G σ e E g)
end Examples.RestrictedGroupNerveComparison.CartesianRecoveryCodeChange
end

/- TargetForward -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.CartesianRecoveryCodeChange
open CategoryTheory SquareKit.Cubical SquareKit.Cubical.Cartesian
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
  (e : G ≃* G) (E : HomotopyEquivalence (targetAut G Γ e).hom) (g : G)
noncomputable def targetForward := StructureMapNaturality.naturalityOfBodies
  (targetCode G Γ) (targetAut G Γ e).hom E (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ)
  (Pointed.targetPreservationTerm G Γ e g) (raisedSub (Functor.whiskerLeft inclusion.op σ))
  (RebuiltPointSubstitution.targetPath G σ (Pointed.targetStructuredPath G Γ e E g))
  (Pointed.targetStructuredPath G Δ e (RebuiltRepresentation.targetWitness G σ e E) g)
  ((target_reindex_body G σ e E g).trans (congrArg
    (fun p => pathApp (RecoverySuppliedWhole.reindexPath (targetCode G Γ) (targetCode G Γ)
      (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ) (raisedSub (Functor.whiskerLeft inclusion.op σ)) p))
    (target_generic_path G e E g)))
  (target_structured_generic_body G σ e E g)
end Examples.RestrictedGroupNerveComparison.CartesianRecoveryCodeChange
end
