import SquareKit.Internal.Cubical.RebuiltMappedComparison

/-! Dependent rebuilding prisms, their six faces and generalized substitution.
The base prism is the independently constructed base comparison. -/
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.Presheaf.RebuiltDependentPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
    (E : Family (total A)) (D : Family (total B)) (f : A ⟶ B)
    (m : E ⟶ reindex D (PiDomain.baseMap f))
    (FA₀ FA₁ : Filling A) (FE₀ FE₁ : Filling E)
    (FB₀ FB₁ : Filling B) (FD₀ FD₁ : Filling D)
    (hFA₀ : FA₀.Lawful) (hFA₁ : FA₁.Lawful) (hFE₀ : FE₀.Lawful) (hFE₁ : FE₁.Lawful)
    (hFB₀ : FB₀.Lawful) (hFB₁ : FB₁.Lawful) (hFD₀ : FD₀.Lawful) (hFD₁ : FD₁.Lawful)
    {a b c : Term (sigma A E)}
    (p : Term (homogeneousPath (sigma A E) a b)) (q : Term (homogeneousPath (sigma A E) b c))
abbrev π₂ := projection (interval (total (interval Γ))) ≫ projection (interval Γ)
abbrev π₃ := projection (interval (total (interval (total (interval Γ))))) ≫
  projection (interval (total (interval Γ))) ≫ projection (interval Γ)
abbrev face (e : Bool) := liftSub (interval (total (interval (total (interval Γ)))))
  (liftSub (interval (total (interval Γ))) (endpointSub Γ e))
noncomputable def totalPrism : Term (sigma (reindex B (π₃ (Γ := Γ))) (reindex D (liftSub B (π₃ (Γ := Γ))))) :=
  RebuiltMappedComparison.nativeTopBody (DependentMappedPasting.totalMap E D f m)
    (sigmaFilling FA₀ hFA₀ FE₀) (sigmaFilling FA₁ hFA₁ FE₁)
    (sigmaFilling FB₀ hFB₀ FD₀) (sigmaFilling FB₁ hFB₁ FD₁)
    (sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀) (sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁)
    (sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀) (sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁) p q
noncomputable def basePrism := sigmaFst (totalPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q)
noncomputable def dependentPrism := sigmaSnd (totalPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q)
theorem reconstruct : sigmaIntro (basePrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (dependentPrism E D f m
    FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) = totalPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁
    hFB₀ hFB₁ hFD₀ hFD₁ p q := sigma_eta _
theorem total_zero : Term.reindex (totalPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (face (Γ := Γ) false) =
    DependentMappedPasting.totalSquare E D f m FA₀ hFA₀ FE₀ hFE₀ FB₀ hFB₀ FD₀ hFD₀ p q :=
  RebuiltMappedComparison.nativeTopBody_zero (DependentMappedPasting.totalMap E D f m)
    (sigmaFilling FA₀ hFA₀ FE₀) (sigmaFilling FA₁ hFA₁ FE₁)
    (sigmaFilling FB₀ hFB₀ FD₀) (sigmaFilling FB₁ hFB₁ FD₁)
    (sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀) (sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁)
    (sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀) (sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁) p q
theorem base_zero : Term.reindex (basePrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (face (Γ := Γ) false) =
    DependentMappedPasting.baseSquare E f FA₀ hFA₀ FB₀ hFB₀ p q :=
  (congrArg (fun t : Term (sigma (reindex B (π₂ (Γ := Γ))) (reindex D (liftSub B (π₂ (Γ := Γ))))) => sigmaFst t)
    (total_zero E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q)).trans (DependentMappedPasting.first E D f m FA₀ hFA₀
        FE₀ hFE₀ FB₀ hFB₀ FD₀ hFD₀ p q).symm
theorem dependent_zero : HEq (Term.reindex (dependentPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (face (Γ
    := Γ) false))
    (DependentMappedPasting.square E D f m FA₀ hFA₀ FE₀ hFE₀ FB₀ hFB₀ FD₀ hFD₀ p q) := by
  have h := Term.sigmaSndOver_reindex
    (totalPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (basePrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁
        hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) rfl
    (face (Γ := Γ) false) (DependentMappedPasting.totalSquare E D f m FA₀ hFA₀ FE₀ hFE₀ FB₀ hFB₀ FD₀ hFD₀ p q) (total_zero E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁
        FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q)
  have h' := Term.sigmaSndOver_reindex
    (DependentMappedPasting.totalSquare E D f m FA₀ hFA₀ FE₀ hFE₀ FB₀ hFB₀ FD₀ hFD₀ p q)
    (DependentMappedPasting.baseSquare E f FA₀ hFA₀ FB₀ hFB₀ p q)
    (DependentMappedPasting.first E D f m FA₀ hFA₀ FE₀ hFE₀ FB₀ hFB₀ FD₀ hFD₀ p q) (𝟙 _)
    (DependentMappedPasting.totalSquare E D f m FA₀ hFA₀ FE₀ hFE₀ FB₀ hFB₀ FD₀ hFD₀ p q) rfl
  exact h.trans h'.symm
theorem total_one : Term.reindex (totalPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (face (Γ := Γ) true) =
    DependentMappedPasting.totalSquare E D f m FA₁ hFA₁ FE₁ hFE₁ FB₁ hFB₁ FD₁ hFD₁ p q :=
  RebuiltMappedComparison.nativeTopBody_one (DependentMappedPasting.totalMap E D f m)
    (sigmaFilling FA₀ hFA₀ FE₀) (sigmaFilling FA₁ hFA₁ FE₁)
    (sigmaFilling FB₀ hFB₀ FD₀) (sigmaFilling FB₁ hFB₁ FD₁)
    (sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀) (sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁)
    (sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀) (sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁) p q
theorem base_one : Term.reindex (basePrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (face (Γ := Γ) true) =
    DependentMappedPasting.baseSquare E f FA₁ hFA₁ FB₁ hFB₁ p q :=
  (congrArg (fun t : Term (sigma (reindex B (π₂ (Γ := Γ))) (reindex D (liftSub B (π₂ (Γ := Γ))))) => sigmaFst t)
    (total_one E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q)).trans (DependentMappedPasting.first E D f m FA₁ hFA₁
        FE₁ hFE₁ FB₁ hFB₁ FD₁ hFD₁ p q).symm
theorem dependent_one : HEq (Term.reindex (dependentPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (face (Γ :=
    Γ) true))
    (DependentMappedPasting.square E D f m FA₁ hFA₁ FE₁ hFE₁ FB₁ hFB₁ FD₁ hFD₁ p q) := by
  have h := Term.sigmaSndOver_reindex
    (totalPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (basePrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁
        hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) rfl
    (face (Γ := Γ) true) (DependentMappedPasting.totalSquare E D f m FA₁ hFA₁ FE₁ hFE₁ FB₁ hFB₁ FD₁ hFD₁ p q) (total_one E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁
        FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q)
  have h' := Term.sigmaSndOver_reindex
    (DependentMappedPasting.totalSquare E D f m FA₁ hFA₁ FE₁ hFE₁ FB₁ hFB₁ FD₁ hFD₁ p q)
    (DependentMappedPasting.baseSquare E f FA₁ hFA₁ FB₁ hFB₁ p q)
    (DependentMappedPasting.first E D f m FA₁ hFA₁ FE₁ hFE₁ FB₁ hFB₁ FD₁ hFD₁ p q) (𝟙 _)
    (DependentMappedPasting.totalSquare E D f m FA₁ hFA₁ FE₁ hFE₁ FB₁ hFB₁ FD₁ hFD₁ p q) rfl
  exact h.trans h'.symm
end SquareKit.Cubical.Presheaf.RebuiltDependentPasting

namespace SquareKit.Cubical.Presheaf.RebuiltDependentPasting.Substitution
open CategoryTheory RebuiltDependentPasting
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ}
    (E : Family (total A)) (D : Family (total B)) (f : A ⟶ B)
    (m : E ⟶ reindex D (PiDomain.baseMap f))
    (FA : Filling A) (hFA : FA.Lawful) (FE : Filling E) (hFE : FE.Lawful)
    (FB : Filling B) (hFB : FB.Lawful) (FD : Filling D) (hFD : FD.Lawful)
    {a b c : Term (sigma A E)}
    (p : Term (homogeneousPath (sigma A E) a b)) (q : Term (homogeneousPath (sigma A E) b c))
    (σ : Δ ⟶ Γ)
    (FA' : Filling (reindex A σ)) (FE' : Filling (reindex E (liftSub A σ)))
    (FB' : Filling (reindex B σ)) (FD' : Filling (reindex D (liftSub B σ)))
    (hFA' : FA'.Lawful) (hFE' : FE'.Lawful) (hFB' : FB'.Lawful) (hFD' : FD'.Lawful)
noncomputable def comparison := dependentPrism (reindex E (liftSub A σ)) (reindex D (liftSub B σ))
    (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft (liftSub A σ).mapElements m)
    (FA.reindex σ) FA' (FE.reindex (liftSub A σ)) FE'
    (FB.reindex σ) FB' (FD.reindex (liftSub B σ)) FD'
    (hFA.reindex _) hFA' (hFE.reindex _) hFE' (hFB.reindex _) hFB' (hFD.reindex _) hFD'
    (homogeneousReindex p σ) (homogeneousReindex q σ)
noncomputable def baseComparison := basePrism (reindex E (liftSub A σ)) (reindex D (liftSub B σ))
    (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft (liftSub A σ).mapElements m)
    (FA.reindex σ) FA' (FE.reindex (liftSub A σ)) FE'
    (FB.reindex σ) FB' (FD.reindex (liftSub B σ)) FD'
    (hFA.reindex _) hFA' (hFE.reindex _) hFE' (hFB.reindex _) hFB' (hFD.reindex _) hFD'
    (homogeneousReindex p σ) (homogeneousReindex q σ)
theorem source : HEq (Term.reindex (comparison E D f m FA hFA FE hFE FB hFB FD hFD p q σ FA' FE' FB' FD' hFA' hFE' hFB' hFD') (face (Γ := Δ) false))
    (Term.reindex (DependentMappedPasting.square E D f m FA hFA FE hFE FB hFB FD hFD p q)
      (liftSub (interval (total (interval Γ))) (liftSub (interval Γ) σ))) :=
  (dependent_zero (reindex E (liftSub A σ)) (reindex D (liftSub B σ))
    (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft (liftSub A σ).mapElements m)
    (FA.reindex σ) FA' (FE.reindex (liftSub A σ)) FE'
    (FB.reindex σ) FB' (FD.reindex (liftSub B σ)) FD'
    (hFA.reindex _) hFA' (hFE.reindex _) hFE' (hFB.reindex _) hFB' (hFD.reindex _) hFD'
    (homogeneousReindex p σ) (homogeneousReindex q σ)).trans (DependentMappedPasting.square_reindex E D f m FA hFA FE hFE FB hFB FD hFD p q σ).symm
theorem target : HEq (Term.reindex (comparison E D f m FA hFA FE hFE FB hFB FD hFD p q σ FA' FE' FB' FD' hFA' hFE' hFB' hFD') (face (Γ := Δ) true))
    (DependentMappedPasting.square (reindex E (liftSub A σ)) (reindex D (liftSub B σ))
    (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft (liftSub A σ).mapElements m)
    FA' hFA' FE' hFE' FB' hFB' FD' hFD' (homogeneousReindex p σ) (homogeneousReindex q σ)) := dependent_one (reindex E (liftSub A σ)) (reindex D (liftSub B σ))
    (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft (liftSub A σ).mapElements m)
    (FA.reindex σ) FA' (FE.reindex (liftSub A σ)) FE'
    (FB.reindex σ) FB' (FD.reindex (liftSub B σ)) FD'
    (hFA.reindex _) hFA' (hFE.reindex _) hFE' (hFB.reindex _) hFB' (hFD.reindex _) hFD'
    (homogeneousReindex p σ) (homogeneousReindex q σ)
theorem base_source : Term.reindex (baseComparison E D f m FA hFA FE hFE FB hFB FD hFD p q σ FA' FE' FB' FD' hFA' hFE' hFB' hFD') (face (Γ := Δ) false) =
    Term.reindex (DependentMappedPasting.baseSquare E f FA hFA FB hFB p q)
      (liftSub (interval (total (interval Γ))) (liftSub (interval Γ) σ)) :=
  (base_zero (reindex E (liftSub A σ)) (reindex D (liftSub B σ))
    (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft (liftSub A σ).mapElements m)
    (FA.reindex σ) FA' (FE.reindex (liftSub A σ)) FE'
    (FB.reindex σ) FB' (FD.reindex (liftSub B σ)) FD'
    (hFA.reindex _) hFA' (hFE.reindex _) hFE' (hFB.reindex _) hFB' (hFD.reindex _) hFD'
    (homogeneousReindex p σ) (homogeneousReindex q σ)).trans (DependentMappedPasting.baseSquare_reindex E f FA hFA FB hFB p q σ)
end SquareKit.Cubical.Presheaf.RebuiltDependentPasting.Substitution

namespace SquareKit.Cubical.Presheaf.RebuiltDependentPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
    (E : Family (total A)) (D : Family (total B)) (f : A ⟶ B)
    (m : E ⟶ reindex D (PiDomain.baseMap f))
    (FA₀ FA₁ : Filling A) (FE₀ FE₁ : Filling E)
    (FB₀ FB₁ : Filling B) (FD₀ FD₁ : Filling D)
    (hFA₀ : FA₀.Lawful) (hFA₁ : FA₁.Lawful) (hFE₀ : FE₀.Lawful) (hFE₁ : FE₁.Lawful)
    (hFB₀ : FB₀.Lawful) (hFB₁ : FB₁.Lawful) (hFD₀ : FD₀.Lawful) (hFD₁ : FD₁.Lawful)
    {a b c : Term (sigma A E)}
    (p : Term (homogeneousPath (sigma A E) a b)) (q : Term (homogeneousPath (sigma A E) b c))
noncomputable def namedBasePrism := RebuiltMappedComparison.nativeTopBody f FA₀ FA₁ FB₀ FB₁ hFA₀ hFA₁ hFB₀ hFB₁
  (homogeneousPathMap (PropositionExtension.first E) p) (homogeneousPathMap (PropositionExtension.first E) q)
theorem base_independent : namedBasePrism E f FA₀ FA₁ FB₀ FB₁ hFA₀ hFA₁ hFB₀ hFB₁ p q =
    basePrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q :=
  RebuiltMappedComparison.nativeTopBody_first E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q
noncomputable def namedDependentPrism := Term.sigmaSndOver (totalPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q)
  (namedBasePrism E f FA₀ FA₁ FB₀ FB₁ hFA₀ hFA₁ hFB₀ hFB₁ p q) (base_independent E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁
      hFD₀ hFD₁ p q)
theorem named_reconstruct : sigmaIntro
    (namedBasePrism E f FA₀ FA₁ FB₀ FB₁ hFA₀ hFA₁ hFB₀ hFB₁ p q)
    (namedDependentPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) = totalPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁
        FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q :=
  Term.sigmaIntro_sigmaSndOver _ _ _
end SquareKit.Cubical.Presheaf.RebuiltDependentPasting

namespace SquareKit.Cubical.Presheaf.RebuiltDependentPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
    (E : Family (total A)) (D : Family (total B)) (f : A ⟶ B)
    (m : E ⟶ reindex D (PiDomain.baseMap f))
    (FA₀ FA₁ : Filling A) (FE₀ FE₁ : Filling E)
    (FB₀ FB₁ : Filling B) (FD₀ FD₁ : Filling D)
    (hFA₀ : FA₀.Lawful) (hFA₁ : FA₁.Lawful) (hFE₀ : FE₀.Lawful) (hFE₁ : FE₁.Lawful)
    (hFB₀ : FB₀.Lawful) (hFB₁ : FB₁.Lawful) (hFD₀ : FD₀.Lawful) (hFD₁ : FD₁.Lawful)
    {a b c : Term (sigma A E)}
    (p : Term (homogeneousPath (sigma A E) a b)) (q : Term (homogeneousPath (sigma A E) b c))
theorem dependent_left : HEq
    (Term.reindex (dependentPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (endpointSub (total (interval
        (total (interval Γ)))) false))
    (Term.reindex (sigmaSnd (Term.map (DependentMappedPasting.totalMap E D f m) a)) (π₂ (Γ := Γ))) :=
  Term.sigmaSndOver_reindex (X := reindex B (π₃ (Γ := Γ))) (Y := reindex D (liftSub B (π₃ (Γ := Γ))))
    (totalPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (basePrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁
        hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) rfl
    (endpointSub (total (interval (total (interval Γ)))) false) (Term.reindex (Term.map (DependentMappedPasting.totalMap E D f m) a) (π₂ (Γ := Γ)))
        (RebuiltMappedComparison.nativeTopBody_left (DependentMappedPasting.totalMap E D f m)
      (sigmaFilling FA₀ hFA₀ FE₀) (sigmaFilling FA₁ hFA₁ FE₁)
      (sigmaFilling FB₀ hFB₀ FD₀) (sigmaFilling FB₁ hFB₁ FD₁)
      (sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀) (sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁)
      (sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀) (sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁) p q)
theorem dependent_right : HEq
    (Term.reindex (dependentPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (endpointSub (total (interval
        (total (interval Γ)))) true))
    (Term.reindex (sigmaSnd (Term.map (DependentMappedPasting.totalMap E D f m) c)) (π₂ (Γ := Γ))) :=
  Term.sigmaSndOver_reindex (X := reindex B (π₃ (Γ := Γ))) (Y := reindex D (liftSub B (π₃ (Γ := Γ))))
    (totalPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (basePrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁
        hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) rfl
    (endpointSub (total (interval (total (interval Γ)))) true) (Term.reindex (Term.map (DependentMappedPasting.totalMap E D f m) c) (π₂ (Γ := Γ)))
        (RebuiltMappedComparison.nativeTopBody_right (DependentMappedPasting.totalMap E D f m)
      (sigmaFilling FA₀ hFA₀ FE₀) (sigmaFilling FA₁ hFA₁ FE₁)
      (sigmaFilling FB₀ hFB₀ FD₀) (sigmaFilling FB₁ hFB₁ FD₁)
      (sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀) (sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁)
      (sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀) (sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁) p q)
noncomputable def totalSourceFace : Term (sigma (reindex B (π₂ (Γ := Γ)))
    (reindex D (liftSub B (π₂ (Γ := Γ))))) := RebuiltMappedComparison.nativeSourceTopBody (DependentMappedPasting.totalMap E D f m)
      (sigmaFilling FA₀ hFA₀ FE₀) (sigmaFilling FA₁ hFA₁ FE₁)
      (sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀)
      (sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁) p q
theorem dependent_source : HEq
    (Term.reindex (dependentPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (liftSub (interval (total (interval
        (total (interval Γ))))) (endpointSub (total (interval Γ)) false)))
    (sigmaSnd (totalSourceFace E D f m FA₀ FA₁ FE₀ FE₁ hFA₀ hFA₁ hFE₀ hFE₁ p q)) :=
  Term.sigmaSndOver_reindex (X := reindex B (π₃ (Γ := Γ))) (Y := reindex D (liftSub B (π₃ (Γ := Γ))))
    (totalPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (basePrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁
        hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) rfl (liftSub (interval (total (interval (total (interval Γ))))) (endpointSub (total (interval Γ)) false))
    (totalSourceFace E D f m FA₀ FA₁ FE₀ FE₁ hFA₀ hFA₁ hFE₀ hFE₁ p q) (RebuiltMappedComparison.nativeTopBody_source (DependentMappedPasting.totalMap E D f m)
      (sigmaFilling FA₀ hFA₀ FE₀) (sigmaFilling FA₁ hFA₁ FE₁)
      (sigmaFilling FB₀ hFB₀ FD₀) (sigmaFilling FB₁ hFB₁ FD₁)
      (sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀) (sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁)
      (sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀) (sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁) p q)
noncomputable def totalTargetFace : Term (sigma (reindex B (π₂ (Γ := Γ)))
    (reindex D (liftSub B (π₂ (Γ := Γ))))) := RebuiltMappedComparison.nativeTargetTopBody (DependentMappedPasting.totalMap E D f m)
      (sigmaFilling FB₀ hFB₀ FD₀) (sigmaFilling FB₁ hFB₁ FD₁)
      (sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀)
      (sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁) p q
theorem dependent_target : HEq
    (Term.reindex (dependentPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (liftSub (interval (total (interval
        (total (interval Γ))))) (endpointSub (total (interval Γ)) true)))
    (sigmaSnd (totalTargetFace E D f m FB₀ FB₁ FD₀ FD₁ hFB₀ hFB₁ hFD₀ hFD₁ p q)) :=
  Term.sigmaSndOver_reindex (X := reindex B (π₃ (Γ := Γ))) (Y := reindex D (liftSub B (π₃ (Γ := Γ))))
    (totalPrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁ hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (basePrism E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁
        hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) rfl (liftSub (interval (total (interval (total (interval Γ))))) (endpointSub (total (interval Γ)) true))
    (totalTargetFace E D f m FB₀ FB₁ FD₀ FD₁ hFB₀ hFB₁ hFD₀ hFD₁ p q) (RebuiltMappedComparison.nativeTopBody_target (DependentMappedPasting.totalMap E D f m)
      (sigmaFilling FA₀ hFA₀ FE₀) (sigmaFilling FA₁ hFA₁ FE₁)
      (sigmaFilling FB₀ hFB₀ FD₀) (sigmaFilling FB₁ hFB₁ FD₁)
      (sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀) (sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁)
      (sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀) (sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁) p q)
end SquareKit.Cubical.Presheaf.RebuiltDependentPasting
