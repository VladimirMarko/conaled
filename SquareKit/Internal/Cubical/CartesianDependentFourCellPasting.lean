import SquareKit.Internal.Cubical.CartesianNativePastingComparisonNaturality

/-! Dependent four-cell pasting and its complete mapped-image comparison.
Projection identifies the independently constructed base cells; the dependent
component reconstructs the total comparison and retains all six faces. -/
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.Cartesian.DependentFourCellPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (B : Family (total A))
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    {a b c d : Term (sigma A B)}
    {p₀ p₁ : Term (homogeneousPath (sigma A B) a b)}
    {q₀ q₁ : Term (homogeneousPath (sigma A B) b c)}
    (H : Term (homogeneousPath (homogeneousPath (sigma A B) a b) p₀ p₁))
    (N : Term (homogeneousPath (homogeneousPath (sigma A B) b c) q₀ q₁))
    (r : Term (homogeneousPath (sigma A B) c d))
noncomputable def totalSquare : Term (sigma (reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) (reindex B (liftSub A
    (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))) :=
  NativeFourCellPasting.square (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) H N r
noncomputable def baseSquare : Term (reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) :=
  NativeFourCellPasting.square F hF
    (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements (PropositionExtension.first B)) a b) H)
    (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements (PropositionExtension.first B)) b c) N)
    (homogeneousPathMap (PropositionExtension.first B) r)
theorem first : baseSquare B F hF H N r = sigmaFst (totalSquare B F hF G hG H N r) :=
  NativePastingPreservation.paste_square_map (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (PropositionExtension.first B) F hF (fun _ _ _ _ => rfl) H N r
noncomputable def square : Term (reindex (reindex B (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (pair (𝟙 _) (baseSquare B F hF H N r))) :=
  Term.sigmaSndOver (B := reindex B (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalSquare B F hF G hG H N r) (baseSquare B F hF H N r) (first B F hF G hG H N r)
theorem reconstruct : sigmaIntro (B := reindex B (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (baseSquare B F hF H N r) (square B F hF G hG H N r) = totalSquare B F hF G hG H N r :=
  Term.sigmaIntro_sigmaSndOver _ _ (first B F hF G hG H N r)
theorem square_left : HEq
    (Term.reindex (square B F hF G hG H N r) (endpointSub (total (interval Γ)) false))
    (Term.reindex (sigmaSnd a) (projection (interval Γ))) :=
  Term.sigmaSndOver_reindex (X := reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) (Y := reindex B (liftSub A (projection
      (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalSquare B F hF G hG H N r) (baseSquare B F hF H N r) (first B F hF G hG H N r)
    (endpointSub (total (interval Γ)) false) (Term.reindex a (projection (interval Γ)))
    (NativeFourCellPasting.square_left (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) H N r)
theorem square_right : HEq
    (Term.reindex (square B F hF G hG H N r) (endpointSub (total (interval Γ)) true))
    (Term.reindex (sigmaSnd d) (projection (interval Γ))) :=
  Term.sigmaSndOver_reindex (X := reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) (Y := reindex B (liftSub A (projection
      (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalSquare B F hF G hG H N r) (baseSquare B F hF H N r) (first B F hF G hG H N r)
    (endpointSub (total (interval Γ)) true) (Term.reindex d (projection (interval Γ)))
    (NativeFourCellPasting.square_right (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) H N r)
theorem square_zero : HEq
    (Term.reindex (square B F hF G hG H N r) (liftSub (interval (total (interval Γ))) (endpointSub Γ false)))
    (sigmaSnd (B := reindex B (liftSub A (projection (interval Γ)))) (pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p₀
        (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) q₀ r)))) :=
  Term.sigmaSndOver_reindex (X := reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) (Y := reindex B (liftSub A (projection
      (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalSquare B F hF G hG H N r) (baseSquare B F hF H N r) (first B F hF G hG H N r)
    (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) (pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p₀
        (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) q₀ r)))
    (NativeFourCellPasting.square_zero (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) H N r)
theorem square_one : HEq
    (Term.reindex (square B F hF G hG H N r) (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
    (sigmaSnd (B := reindex B (liftSub A (projection (interval Γ)))) (pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p₁
        (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) q₁ r)))) :=
  Term.sigmaSndOver_reindex (X := reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) (Y := reindex B (liftSub A (projection
      (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalSquare B F hF G hG H N r) (baseSquare B F hF H N r) (first B F hF G hG H N r)
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) (pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p₁
        (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) q₁ r)))
    (NativeFourCellPasting.square_one (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) H N r)
end SquareKit.Cubical.Cartesian.DependentFourCellPasting

namespace SquareKit.Cubical.Cartesian.DependentPastingImage
open CategoryTheory
universe u
attribute [local irreducible] homogeneousConcat NativeWhiskering.right NativePastingComparison.four
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    {a b : Term A} {p₀ p₁ p₂ p₃ p₄ : Term (homogeneousPath A a b)}
    (H₁ : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁))
    (H₂ : Term (homogeneousPath (homogeneousPath A a b) p₁ p₂))
    (H₃ : Term (homogeneousPath (homogeneousPath A a b) p₂ p₃))
    (H₄ : Term (homogeneousPath (homogeneousPath A a b) p₃ p₄))
noncomputable def cell := NativePastingComparison.four (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements (f)) a b)
    (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a b) (pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a b)
    (pathFilling (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f b)) (pathFilling_lawful (G.reindex (projection (interval
        Γ))) (hG.reindex _) (Term.map f a) (Term.map f b)) H₁ H₂ H₃ H₄
noncomputable def square := RelativeComparison.squareBody (cell f F hF G hG H₁ H₂ H₃ H₄)
noncomputable def body := pathApp (Term.map
    (EquivalenceFamilies.homogeneousReindexIso B (Term.map f a) (Term.map f b)
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ))).hom
    (square f F hF G hG H₁ H₂ H₃ H₄))
end SquareKit.Cubical.Cartesian.DependentPastingImage

namespace SquareKit.Cubical.Cartesian.DependentPastingImage
open CategoryTheory
universe u
attribute [local irreducible] homogeneousConcat NativeWhiskering.right NativePastingComparison.four
variable {Γ : Context.{u}} {A B : Family Γ} (E : Family (total A)) (D : Family (total B))
    (f : A ⟶ B) (m : E ⟶ reindex D (PiDomain.baseMap f))
    (FA : Filling A) (hFA : FA.Lawful) (FE : Filling E) (hFE : FE.Lawful)
    (FB : Filling B) (hFB : FB.Lawful) (FD : Filling D) (hFD : FD.Lawful)
    {a b : Term (sigma A E)} {p₀ p₁ p₂ p₃ p₄ : Term (homogeneousPath (sigma A E) a b)}
    (H₁ : Term (homogeneousPath (homogeneousPath (sigma A E) a b) p₀ p₁))
    (H₂ : Term (homogeneousPath (homogeneousPath (sigma A E) a b) p₁ p₂))
    (H₃ : Term (homogeneousPath (homogeneousPath (sigma A E) a b) p₂ p₃))
    (H₄ : Term (homogeneousPath (homogeneousPath (sigma A E) a b) p₃ p₄))
theorem square_first : square f FA hFA FB hFB (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    (PropositionExtension.first E)) a b) H₁) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    (PropositionExtension.first E)) a b) H₂) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    (PropositionExtension.first E)) a b) H₃) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    (PropositionExtension.first E)) a b) H₄) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements (DependentPathMapping.map (Functor.whiskerLeft (projection
          (interval Γ)).mapElements (PropositionExtension.first D)) (Term.map (DependentMappedPasting.totalMap E D f m) a) (Term.map
          (DependentMappedPasting.totalMap E D f m) b)))
      (square (DependentMappedPasting.totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) (sigmaFilling FB hFB FD)
          (sigmaFilling_lawful FB hFB FD hFD) H₁ H₂ H₃ H₄) := by
  let Φ := (DependentMappedPasting.totalMap E D f m)
  let Fs := sigmaFilling FA hFA FE
  have hFs := sigmaFilling_lawful FA hFA FE hFE
  let Gs := sigmaFilling FB hFB FD
  have hGs := sigmaFilling_lawful FB hFB FD hFD
  let k := (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements (Φ)) a b)
  let e := (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements (PropositionExtension.first E)) a b)
  let d := (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements (PropositionExtension.first D)) (Term.map
      (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D f m) b))
  let f₀ := (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements (f)) (Term.map (PropositionExtension.first E) a)
      (Term.map (PropositionExtension.first E) b))
  have hc : k ≫ d = e ≫ f₀ := by
    ext x : 2
    rfl
  apply NativePastingComparison.four_square_natural k f₀ e d hc
    (pathFilling (Fs.reindex (projection (interval Γ))) (hFs.reindex _) a b) (pathFilling_lawful (Fs.reindex (projection (interval Γ))) (hFs.reindex _) a b)
    (pathFilling (Gs.reindex (projection (interval Γ))) (hGs.reindex _) (Term.map Φ a) (Term.map Φ b)) (pathFilling_lawful (Gs.reindex (projection
        (interval Γ))) (hGs.reindex _) (Term.map Φ a) (Term.map Φ b))
    (pathFilling (FA.reindex (projection (interval Γ))) (hFA.reindex _) (Term.map (PropositionExtension.first E) a) (Term.map (PropositionExtension.first
        E) b)) (pathFilling_lawful (FA.reindex (projection (interval Γ))) (hFA.reindex _) (Term.map (PropositionExtension.first E) a) (Term.map
        (PropositionExtension.first E) b))
    (pathFilling (FB.reindex (projection (interval Γ))) (hFB.reindex _) (Term.map f (Term.map (PropositionExtension.first E) a)) (Term.map f (Term.map
        (PropositionExtension.first E) b))) (pathFilling_lawful (FB.reindex (projection (interval Γ))) (hFB.reindex _) (Term.map f (Term.map
        (PropositionExtension.first E) a)) (Term.map f (Term.map (PropositionExtension.first E) b)))
  · exact DependentPathMapping.filling_map (Functor.whiskerLeft (projection (interval Γ)).mapElements (PropositionExtension.first E)) a b
      (Fs.reindex (projection (interval Γ))) (hFs.reindex _)
      (FA.reindex (projection (interval Γ))) (hFA.reindex _)
      (fun _ _ _ _ => rfl)
  · exact DependentPathMapping.filling_map (Functor.whiskerLeft (projection (interval Γ)).mapElements (PropositionExtension.first D)) (Term.map Φ a)
      (Term.map Φ b)
      (Gs.reindex (projection (interval Γ))) (hGs.reindex _)
      (FB.reindex (projection (interval Γ))) (hFB.reindex _)
      (fun _ _ _ _ => rfl)
theorem body_first : body f FA hFA FB hFB (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    (PropositionExtension.first E)) a b) H₁) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    (PropositionExtension.first E)) a b) H₂) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    (PropositionExtension.first E)) a b) H₃) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    (PropositionExtension.first E)) a b) H₄) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval (total (interval Γ))))) ≫
        projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements (PropositionExtension.first D))
      (body (DependentMappedPasting.totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) (sigmaFilling FB hFB FD)
          (sigmaFilling_lawful FB hFB FD hFD) H₁ H₂ H₃ H₄) := by
  exact congrArg (fun t => pathApp (Term.map
    (EquivalenceFamilies.homogeneousReindexIso B
      (Term.map f (Term.map (PropositionExtension.first E) a))
      (Term.map f (Term.map (PropositionExtension.first E) b))
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ))).hom t))
    (square_first E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
end SquareKit.Cubical.Cartesian.DependentPastingImage

namespace SquareKit.Cubical.Cartesian.DependentPastingImage
open CategoryTheory
universe u
attribute [local irreducible] homogeneousConcat NativeWhiskering.right NativePastingComparison.four
variable {Γ : Context.{u}} {A B : Family Γ} (E : Family (total A)) (D : Family (total B))
    (f : A ⟶ B) (m : E ⟶ reindex D (PiDomain.baseMap f))
    (FA : Filling A) (hFA : FA.Lawful) (FE : Filling E) (hFE : FE.Lawful)
    (FB : Filling B) (hFB : FB.Lawful) (FD : Filling D) (hFD : FD.Lawful)
    {a b : Term (sigma A E)} {p₀ p₁ p₂ p₃ p₄ : Term (homogeneousPath (sigma A E) a b)}
    (H₁ : Term (homogeneousPath (homogeneousPath (sigma A E) a b) p₀ p₁))
    (H₂ : Term (homogeneousPath (homogeneousPath (sigma A E) a b) p₁ p₂))
    (H₃ : Term (homogeneousPath (homogeneousPath (sigma A E) a b) p₂ p₃))
    (H₄ : Term (homogeneousPath (homogeneousPath (sigma A E) a b) p₃ p₄))
noncomputable def totalBody : Term (sigma (reindex B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total
    (interval Γ))) ≫ projection (interval Γ))) (reindex D (liftSub B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval
    (total (interval Γ))) ≫ projection (interval Γ))))) := body (DependentMappedPasting.totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA
    hFA FE hFE) (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) H₁ H₂ H₃ H₄
noncomputable def baseBody : Term (reindex B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫
    projection (interval Γ))) := body f FA hFA FB hFB (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval
    Γ)).mapElements (PropositionExtension.first E)) a b) H₁) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval
    Γ)).mapElements (PropositionExtension.first E)) a b) H₂) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval
    Γ)).mapElements (PropositionExtension.first E)) a b) H₃) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval
    Γ)).mapElements (PropositionExtension.first E)) a b) H₄)
theorem first : baseBody E f FA hFA FB hFB H₁ H₂ H₃ H₄ = sigmaFst (totalBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) :=
  body_first E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄
noncomputable def dependentBody := Term.sigmaSndOver (totalBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (baseBody E f FA hFA FB hFB H₁ H₂ H₃ H₄)
    (first E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
theorem reconstruct : sigmaIntro (baseBody E f FA hFA FB hFB H₁ H₂ H₃ H₄) (dependentBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) = totalBody E D
    f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄ :=
  Term.sigmaIntro_sigmaSndOver _ _ (first E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
theorem total_left : Term.reindex (totalBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (endpointSub (total (interval (total (interval Γ)))) false)
    = (Term.reindex (Term.map (DependentMappedPasting.totalMap E D f m) a) (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) :=
    RelativeComparison.threeBody_left (cell (DependentMappedPasting.totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) H₁ H₂ H₃ H₄)
theorem dependent_left : HEq (Term.reindex (dependentBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (endpointSub (total (interval (total (interval
    Γ)))) false)) (sigmaSnd (B := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) (Term.reindex (Term.map
    (DependentMappedPasting.totalMap E D f m) a) (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫
      projection (interval Γ))) (Y := reindex D (liftSub B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total
      (interval Γ))) ≫ projection (interval Γ))))
    (totalBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (baseBody E f FA hFA FB hFB H₁ H₂ H₃ H₄) (first E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
    (endpointSub (total (interval (total (interval Γ)))) false) (Term.reindex (Term.map (DependentMappedPasting.totalMap E D f m) a) (projection (interval
        (total (interval Γ))) ≫ projection (interval Γ))) (total_left E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
theorem total_right : Term.reindex (totalBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (endpointSub (total (interval (total (interval Γ)))) true)
    = (Term.reindex (Term.map (DependentMappedPasting.totalMap E D f m) b) (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) :=
    RelativeComparison.threeBody_right (cell (DependentMappedPasting.totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) H₁ H₂ H₃ H₄)
theorem dependent_right : HEq (Term.reindex (dependentBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (endpointSub (total (interval (total (interval
    Γ)))) true)) (sigmaSnd (B := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) (Term.reindex (Term.map
    (DependentMappedPasting.totalMap E D f m) b) (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫
      projection (interval Γ))) (Y := reindex D (liftSub B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total
      (interval Γ))) ≫ projection (interval Γ))))
    (totalBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (baseBody E f FA hFA FB hFB H₁ H₂ H₃ H₄) (first E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
    (endpointSub (total (interval (total (interval Γ)))) true) (Term.reindex (Term.map (DependentMappedPasting.totalMap E D f m) b) (projection (interval
        (total (interval Γ))) ≫ projection (interval Γ))) (total_right E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
theorem total_start : Term.reindex (totalBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (liftSub (interval (total (interval (total (interval Γ)))))
    (endpointSub (total (interval Γ)) false)) = (Term.reindex (pathApp (Term.map (DependentPathMapping.map (Functor.whiskerLeft (projection (interval
    Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a b) p₀)) (liftSub (interval Γ) (projection (interval Γ)))) :=
    RelativeComparison.threeBody_start (cell (DependentMappedPasting.totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) H₁ H₂ H₃ H₄)
theorem dependent_start : HEq (Term.reindex (dependentBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (liftSub (interval (total (interval (total
    (interval Γ))))) (endpointSub (total (interval Γ)) false))) (sigmaSnd (B := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫
    projection (interval Γ)))) (Term.reindex (pathApp (Term.map (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    ((DependentMappedPasting.totalMap E D f m))) a b) p₀)) (liftSub (interval Γ) (projection (interval Γ))))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫
      projection (interval Γ))) (Y := reindex D (liftSub B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total
      (interval Γ))) ≫ projection (interval Γ))))
    (totalBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (baseBody E f FA hFA FB hFB H₁ H₂ H₃ H₄) (first E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
    (liftSub (interval (total (interval (total (interval Γ))))) (endpointSub (total (interval Γ)) false)) (Term.reindex (pathApp (Term.map
        (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a b) p₀))
        (liftSub (interval Γ) (projection (interval Γ)))) (total_start E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
theorem total_finish : Term.reindex (totalBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (liftSub (interval (total (interval (total (interval
    Γ))))) (endpointSub (total (interval Γ)) true)) = (Term.reindex (pathApp (Term.map (DependentPathMapping.map (Functor.whiskerLeft (projection
    (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a b) p₄)) (liftSub (interval Γ) (projection (interval Γ)))) :=
    RelativeComparison.threeBody_finish (cell (DependentMappedPasting.totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) H₁ H₂ H₃ H₄)
theorem dependent_finish : HEq (Term.reindex (dependentBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (liftSub (interval (total (interval (total
    (interval Γ))))) (endpointSub (total (interval Γ)) true))) (sigmaSnd (B := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫
    projection (interval Γ)))) (Term.reindex (pathApp (Term.map (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    ((DependentMappedPasting.totalMap E D f m))) a b) p₄)) (liftSub (interval Γ) (projection (interval Γ))))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫
      projection (interval Γ))) (Y := reindex D (liftSub B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total
      (interval Γ))) ≫ projection (interval Γ))))
    (totalBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (baseBody E f FA hFA FB hFB H₁ H₂ H₃ H₄) (first E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
    (liftSub (interval (total (interval (total (interval Γ))))) (endpointSub (total (interval Γ)) true)) (Term.reindex (pathApp (Term.map
        (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a b) p₄))
        (liftSub (interval Γ) (projection (interval Γ)))) (total_finish E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
theorem total_zero : Term.reindex (totalBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (liftSub (interval (total (interval (total (interval Γ)))))
    (liftSub (interval (total (interval Γ))) (endpointSub Γ false))) = (RelativeComparison.squareBody (homogeneousPathMap (DependentPathMapping.map
    (Functor.whiskerLeft (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a b) (homogeneousConcat (pathFilling
    ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (pathFilling_lawful ((sigmaFilling
    FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (homogeneousConcat (pathFilling ((sigmaFilling FA
    hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex
    (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (homogeneousConcat (pathFilling ((sigmaFilling FA hFA FE).reindex
    (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex (projection
    (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) H₁ H₂) H₃) H₄))) := RelativeComparison.threeBody_zero (cell
    (DependentMappedPasting.totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) (sigmaFilling FB hFB FD) (sigmaFilling_lawful
    FB hFB FD hFD) H₁ H₂ H₃ H₄)
theorem dependent_zero : HEq (Term.reindex (dependentBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (liftSub (interval (total (interval (total
    (interval Γ))))) (liftSub (interval (total (interval Γ))) (endpointSub Γ false)))) (sigmaSnd (B := reindex D (liftSub B (projection (interval (total
    (interval Γ))) ≫ projection (interval Γ)))) (RelativeComparison.squareBody (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft
    (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a b) (homogeneousConcat (pathFilling ((sigmaFilling FA hFA
    FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex
    (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (homogeneousConcat (pathFilling ((sigmaFilling FA hFA FE).reindex
    (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex (projection
    (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (homogeneousConcat (pathFilling ((sigmaFilling FA hFA FE).reindex (projection
    (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) H₁ H₂) H₃) H₄)))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫
      projection (interval Γ))) (Y := reindex D (liftSub B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total
      (interval Γ))) ≫ projection (interval Γ))))
    (totalBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (baseBody E f FA hFA FB hFB H₁ H₂ H₃ H₄) (first E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
    (liftSub (interval (total (interval (total (interval Γ))))) (liftSub (interval (total (interval Γ))) (endpointSub Γ false)))
        (RelativeComparison.squareBody (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
        ((DependentMappedPasting.totalMap E D f m))) a b) (homogeneousConcat (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
        ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
        ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (homogeneousConcat (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
        ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
        ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (homogeneousConcat (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
        ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
        ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a b) H₁ H₂) H₃) H₄))) (total_zero E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
theorem total_one : Term.reindex (totalBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (liftSub (interval (total (interval (total (interval Γ)))))
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true))) = (RelativeComparison.squareBody (homogeneousConcat (pathFilling ((sigmaFilling FB hFB
    FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a)
    (Term.map (DependentMappedPasting.totalMap E D f m) b)) (pathFilling_lawful ((sigmaFilling FB hFB FD).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D
    f m) b)) (homogeneousConcat (pathFilling ((sigmaFilling FB hFB FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _)
    (Term.map (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D f m) b)) (pathFilling_lawful ((sigmaFilling FB
    hFB FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a)
    (Term.map (DependentMappedPasting.totalMap E D f m) b)) (homogeneousConcat (pathFilling ((sigmaFilling FB hFB FD).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D
    f m) b)) (pathFilling_lawful ((sigmaFilling FB hFB FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map
    (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D f m) b)) (homogeneousPathMap (DependentPathMapping.map
    (Functor.whiskerLeft (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a b) H₁) (homogeneousPathMap
    (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a b) H₂))
    (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m)))
    a b) H₃)) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E
    D f m))) a b) H₄))) := RelativeComparison.threeBody_one (cell (DependentMappedPasting.totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful
    FA hFA FE hFE) (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) H₁ H₂ H₃ H₄)
theorem dependent_one : HEq (Term.reindex (dependentBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (liftSub (interval (total (interval (total
    (interval Γ))))) (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))) (sigmaSnd (B := reindex D (liftSub B (projection (interval (total
    (interval Γ))) ≫ projection (interval Γ)))) (RelativeComparison.squareBody (homogeneousConcat (pathFilling ((sigmaFilling FB hFB FD).reindex
    (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a) (Term.map
    (DependentMappedPasting.totalMap E D f m) b)) (pathFilling_lawful ((sigmaFilling FB hFB FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful
    FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D f m) b))
    (homogeneousConcat (pathFilling ((sigmaFilling FB hFB FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map
    (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D f m) b)) (pathFilling_lawful ((sigmaFilling FB hFB
    FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a)
    (Term.map (DependentMappedPasting.totalMap E D f m) b)) (homogeneousConcat (pathFilling ((sigmaFilling FB hFB FD).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D
    f m) b)) (pathFilling_lawful ((sigmaFilling FB hFB FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map
    (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D f m) b)) (homogeneousPathMap (DependentPathMapping.map
    (Functor.whiskerLeft (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a b) H₁) (homogeneousPathMap
    (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a b) H₂))
    (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m)))
    a b) H₃)) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E
    D f m))) a b) H₄)))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫
      projection (interval Γ))) (Y := reindex D (liftSub B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total
      (interval Γ))) ≫ projection (interval Γ))))
    (totalBody E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄) (baseBody E f FA hFA FB hFB H₁ H₂ H₃ H₄) (first E D f m FA hFA FE hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
    (liftSub (interval (total (interval (total (interval Γ))))) (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
        (RelativeComparison.squareBody (homogeneousConcat (pathFilling ((sigmaFilling FB hFB FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful
        FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D f m) b))
        (pathFilling_lawful ((sigmaFilling FB hFB FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map
        (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D f m) b)) (homogeneousConcat (pathFilling
        ((sigmaFilling FB hFB FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map
        (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D f m) b)) (pathFilling_lawful ((sigmaFilling FB hFB
        FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a)
        (Term.map (DependentMappedPasting.totalMap E D f m) b)) (homogeneousConcat (pathFilling ((sigmaFilling FB hFB FD).reindex (projection (interval
        Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a) (Term.map
        (DependentMappedPasting.totalMap E D f m) b)) (pathFilling_lawful ((sigmaFilling FB hFB FD).reindex (projection (interval Γ)))
        ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap
        E D f m) b)) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
        ((DependentMappedPasting.totalMap E D f m))) a b) H₁) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval
        Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a b) H₂)) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft
        (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a b) H₃)) (homogeneousPathMap (DependentPathMapping.map
        (Functor.whiskerLeft (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a b) H₄))) (total_one E D f m FA hFA FE
        hFE FB hFB FD hFD H₁ H₂ H₃ H₄)
end SquareKit.Cubical.Cartesian.DependentPastingImage

namespace SquareKit.Cubical.Cartesian.DependentFourCellPasting.Image
open CategoryTheory
universe u
attribute [local irreducible] homogeneousConcat NativeWhiskering.right NativeWhiskering.left NativeAssociativity.associator homogeneousReverse
variable {Γ : Context.{u}} {A B : Family Γ} (E : Family (total A)) (D : Family (total B))
    (f : A ⟶ B) (m : E ⟶ reindex D (PiDomain.baseMap f))
    (FA : Filling A) (hFA : FA.Lawful) (FE : Filling E) (hFE : FE.Lawful)
    (FB : Filling B) (hFB : FB.Lawful) (FD : Filling D) (hFD : FD.Lawful)
    {a b c d : Term (sigma A E)}
    {p₀ p₁ : Term (homogeneousPath (sigma A E) a b)}
    {q₀ q₁ : Term (homogeneousPath (sigma A E) b c)}
    (H : Term (homogeneousPath (homogeneousPath (sigma A E) a b) p₀ p₁))
    (N : Term (homogeneousPath (homogeneousPath (sigma A E) b c) q₀ q₁))
    (r : Term (homogeneousPath (sigma A E) c d))
theorem cell_eq : DependentPastingImage.cell (DependentMappedPasting.totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) H
    (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r)) (NativeAssociativity.associator (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r) (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse (pathFilling ((sigmaFilling FA hFA
    FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex
    (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r)) =
    NativeFourCellPasting.imageComparison (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) H N r (DependentMappedPasting.totalMap E D f m)
        (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) := rfl
noncomputable def dependentComparison := DependentPastingImage.dependentBody E D f m FA hFA FE hFE FB hFB FD hFD (NativeWhiskering.right (sigmaFilling FA
    hFA FE) (sigmaFilling_lawful FA hFA FE hFE) H (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r))
    (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r) (NativeWhiskering.right (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse
    (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful
    ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))
noncomputable def baseComparison := DependentPastingImage.baseBody E f FA hFA FB hFB (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful
    FA hFA FE hFE) H (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r)) (NativeAssociativity.associator (sigmaFilling
    FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r) (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse (pathFilling ((sigmaFilling FA hFA
    FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex
    (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))
theorem reconstruct : sigmaIntro (baseComparison E f FA hFA FE hFE FB hFB H N r)
    (dependentComparison E D f m FA hFA FE hFE FB hFB FD hFD H N r) =
    RelativeComparison.threeBody (NativeFourCellPasting.imageComparison (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) H N r
        (DependentMappedPasting.totalMap E D f m) (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD)) :=
  DependentPastingImage.reconstruct E D f m FA hFA FE hFE FB hFB FD hFD (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE
      hFE) H (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r)) (NativeAssociativity.associator (sigmaFilling FA hFA
      FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r) (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
      (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse (pathFilling ((sigmaFilling FA hFA
      FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex
      (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator (sigmaFilling FA hFA FE)
      (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))
theorem left : HEq (Term.reindex (DependentPastingImage.dependentBody E D f m FA hFA FE hFE FB hFB FD hFD (NativeWhiskering.right (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) H (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r))
    (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r) (NativeWhiskering.right (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse
    (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful
    ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))) (endpointSub (total (interval (total (interval Γ)))) false)) (sigmaSnd (B :=
    reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) (Term.reindex (Term.map (DependentMappedPasting.totalMap
    E D f m) a) (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) := DependentPastingImage.dependent_left E D f m FA hFA FE hFE FB
    hFB FD hFD (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) H (homogeneousConcat (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) q₀ r)) (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r)
    (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) (NativeWhiskering.left (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))
theorem right : HEq (Term.reindex (DependentPastingImage.dependentBody E D f m FA hFA FE hFE FB hFB FD hFD (NativeWhiskering.right (sigmaFilling FA hFA
    FE) (sigmaFilling_lawful FA hFA FE hFE) H (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r))
    (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r) (NativeWhiskering.right (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse
    (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful
    ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))) (endpointSub (total (interval (total (interval Γ)))) true)) (sigmaSnd (B :=
    reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) (Term.reindex (Term.map (DependentMappedPasting.totalMap
    E D f m) d) (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) := DependentPastingImage.dependent_right E D f m FA hFA FE hFE FB
    hFB FD hFD (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) H (homogeneousConcat (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) q₀ r)) (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r)
    (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) (NativeWhiskering.left (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))
theorem start : HEq (Term.reindex (DependentPastingImage.dependentBody E D f m FA hFA FE hFE FB hFB FD hFD (NativeWhiskering.right (sigmaFilling FA hFA
    FE) (sigmaFilling_lawful FA hFA FE hFE) H (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r))
    (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r) (NativeWhiskering.right (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse
    (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful
    ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))) (liftSub (interval (total (interval (total (interval Γ))))) (endpointSub
    (total (interval Γ)) false))) (sigmaSnd (B := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (Term.reindex (pathApp (Term.map (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    ((DependentMappedPasting.totalMap E D f m))) a d) (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₀
    (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r)))) (liftSub (interval Γ) (projection (interval Γ))))) :=
    DependentPastingImage.dependent_start E D f m FA hFA FE hFE FB hFB FD hFD (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA
    FE hFE) H (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r)) (NativeAssociativity.associator (sigmaFilling FA hFA
    FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r) (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse (pathFilling ((sigmaFilling FA hFA
    FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex
    (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))
theorem finish : HEq (Term.reindex (DependentPastingImage.dependentBody E D f m FA hFA FE hFE FB hFB FD hFD (NativeWhiskering.right (sigmaFilling FA hFA
    FE) (sigmaFilling_lawful FA hFA FE hFE) H (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r))
    (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r) (NativeWhiskering.right (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse
    (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful
    ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))) (liftSub (interval (total (interval (total (interval Γ))))) (endpointSub
    (total (interval Γ)) true))) (sigmaSnd (B := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (Term.reindex (pathApp (Term.map (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    ((DependentMappedPasting.totalMap E D f m))) a d) (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁
    (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₁ r)))) (liftSub (interval Γ) (projection (interval Γ))))) :=
    DependentPastingImage.dependent_finish E D f m FA hFA FE hFE FB hFB FD hFD (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA
    hFA FE hFE) H (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r)) (NativeAssociativity.associator (sigmaFilling FA
    hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r) (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse (pathFilling ((sigmaFilling FA hFA
    FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex
    (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))
theorem zero : HEq (Term.reindex (DependentPastingImage.dependentBody E D f m FA hFA FE hFE FB hFB FD hFD (NativeWhiskering.right (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) H (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r))
    (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r) (NativeWhiskering.right (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse
    (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful
    ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))) (liftSub (interval (total (interval (total (interval Γ))))) (liftSub (interval
    (total (interval Γ))) (endpointSub Γ false)))) (sigmaSnd (B := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval
    Γ)))) (RelativeComparison.squareBody (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    ((DependentMappedPasting.totalMap E D f m))) a d) (homogeneousConcat (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (homogeneousConcat (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (homogeneousConcat (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) H
    (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r)) (NativeAssociativity.associator (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r)) (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r)) (homogeneousReverse (pathFilling ((sigmaFilling FA hFA
    FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex
    (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r)))))) := DependentPastingImage.dependent_zero E D f m FA hFA FE hFE FB hFB FD hFD (NativeWhiskering.right
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) H (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r))
    (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r) (NativeWhiskering.right (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse
    (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful
    ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))
theorem one : HEq (Term.reindex (DependentPastingImage.dependentBody E D f m FA hFA FE hFE FB hFB FD hFD (NativeWhiskering.right (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) H (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r))
    (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r) (NativeWhiskering.right (sigmaFilling FA hFA FE)
    (sigmaFilling_lawful FA hFA FE hFE) (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse
    (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful
    ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))) (liftSub (interval (total (interval (total (interval Γ))))) (liftSub (interval
    (total (interval Γ))) (endpointSub Γ true)))) (sigmaSnd (B := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval
    Γ)))) (RelativeComparison.squareBody (homogeneousConcat (pathFilling ((sigmaFilling FB hFB FD).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D
    f m) d)) (pathFilling_lawful ((sigmaFilling FB hFB FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map
    (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D f m) d)) (homogeneousConcat (pathFilling ((sigmaFilling FB
    hFB FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a)
    (Term.map (DependentMappedPasting.totalMap E D f m) d)) (pathFilling_lawful ((sigmaFilling FB hFB FD).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D
    f m) d)) (homogeneousConcat (pathFilling ((sigmaFilling FB hFB FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _)
    (Term.map (DependentMappedPasting.totalMap E D f m) a) (Term.map (DependentMappedPasting.totalMap E D f m) d)) (pathFilling_lawful ((sigmaFilling FB
    hFB FD).reindex (projection (interval Γ))) ((sigmaFilling_lawful FB hFB FD hFD).reindex _) (Term.map (DependentMappedPasting.totalMap E D f m) a)
    (Term.map (DependentMappedPasting.totalMap E D f m) d)) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval
    Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a d) (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    H (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r))) (homogeneousPathMap (DependentPathMapping.map
    (Functor.whiskerLeft (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a d) (NativeAssociativity.associator
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₀ r))) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection
    (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a d) (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA
    hFA FE hFE) (NativeWhiskering.left (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r))) (homogeneousPathMap
    (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((DependentMappedPasting.totalMap E D f m))) a d)
    (homogeneousReverse (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d)
    (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d)
    (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r)))))) := DependentPastingImage.dependent_one E D
    f m FA hFA FE hFE FB hFB FD hFD (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) H (homogeneousConcat
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) q₀ r)) (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA
    hFA FE hFE) p₁ q₀ r) (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) (NativeWhiskering.left (sigmaFilling FA hFA
    FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r) (homogeneousReverse (pathFilling ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex (projection (interval Γ)))
    ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ q₁ r))
end SquareKit.Cubical.Cartesian.DependentFourCellPasting.Image

namespace SquareKit.Cubical.Cartesian.DependentPastingImage
open CategoryTheory
universe u
attribute [local irreducible] homogeneousConcat NativeWhiskering.right NativePastingComparison.four
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    {a b : Term A} {p₀ p₁ p₂ p₃ p₄ q₀ q₁ q₂ q₃ q₄ : Term (homogeneousPath A a b)}
    (H1 : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁))
    (H2 : Term (homogeneousPath (homogeneousPath A a b) p₁ p₂))
    (H3 : Term (homogeneousPath (homogeneousPath A a b) p₂ p₃))
    (H4 : Term (homogeneousPath (homogeneousPath A a b) p₃ p₄))
    (J1 : Term (homogeneousPath (homogeneousPath A a b) q₀ q₁))
    (J2 : Term (homogeneousPath (homogeneousPath A a b) q₁ q₂))
    (J3 : Term (homogeneousPath (homogeneousPath A a b) q₂ q₃))
    (J4 : Term (homogeneousPath (homogeneousPath A a b) q₃ q₄))
    (h1 : RelativeComparison.squareBody H1 = RelativeComparison.squareBody J1)
    (h2 : RelativeComparison.squareBody H2 = RelativeComparison.squareBody J2)
    (h3 : RelativeComparison.squareBody H3 = RelativeComparison.squareBody J3)
    (h4 : RelativeComparison.squareBody H4 = RelativeComparison.squareBody J4)
include h1 h2 h3 h4 in
theorem square_congr : square f F hF G hG H1 H2 H3 H4 = square f F hF G hG J1 J2 J3 J4 :=
  NativePastingComparison.four_square_congr (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) a b)
    (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a b)
    (pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a b)
    (pathFilling (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f b))
    (pathFilling_lawful (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f b))
    H1 H2 H3 H4 J1 J2 J3 J4
    (RelativeComparison.pathApp_eq_of_squareBody_eq H1 J1 h1)
    (RelativeComparison.pathApp_eq_of_squareBody_eq H2 J2 h2)
    (RelativeComparison.pathApp_eq_of_squareBody_eq H3 J3 h3)
    (RelativeComparison.pathApp_eq_of_squareBody_eq H4 J4 h4)
include h1 h2 h3 h4 in
theorem body_congr : body f F hF G hG H1 H2 H3 H4 = body f F hF G hG J1 J2 J3 J4 :=
  congrArg (fun t => pathApp (Term.map
    (EquivalenceFamilies.homogeneousReindexIso B (Term.map f a) (Term.map f b)
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ))).hom t))
    (square_congr f F hF G hG H1 H2 H3 H4 J1 J2 J3 J4 h1 h2 h3 h4)
end SquareKit.Cubical.Cartesian.DependentPastingImage

namespace SquareKit.Cubical.Cartesian.DependentFourCellPasting.Image
open CategoryTheory
universe u
attribute [local irreducible] homogeneousConcat NativeWhiskering.right NativeWhiskering.left NativeAssociativity.associator homogeneousReverse
variable {Γ : Context.{u}} {A B : Family Γ} (E : Family (total A)) (D : Family (total B))
    (f : A ⟶ B) (m : E ⟶ reindex D (PiDomain.baseMap f))
    (FA : Filling A) (hFA : FA.Lawful) (FE : Filling E) (hFE : FE.Lawful)
    (FB : Filling B) (hFB : FB.Lawful) (FD : Filling D) (hFD : FD.Lawful)
    {a b c d : Term (sigma A E)}
    {p₀ p₁ : Term (homogeneousPath (sigma A E) a b)}
    {q₀ q₁ : Term (homogeneousPath (sigma A E) b c)}
    (H : Term (homogeneousPath (homogeneousPath (sigma A E) a b) p₀ p₁))
    (N : Term (homogeneousPath (homogeneousPath (sigma A E) b c) q₀ q₁))
    (r : Term (homogeneousPath (sigma A E) c d))
theorem baseComparison_eq : baseComparison E f FA hFA FE hFE FB hFB H N r =
    RelativeComparison.threeBody (NativeFourCellPasting.imageComparison FA hFA (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft
        (projection (interval Γ)).mapElements ((PropositionExtension.first E))) a b) H) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft
        (projection (interval Γ)).mapElements ((PropositionExtension.first E))) b c) N) (homogeneousPathMap (PropositionExtension.first E) r) f FB hFB) := by
  have h := DependentPastingImage.body_congr f FA hFA FB hFB
    (NativeWhiskering.right FA hFA (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
        ((PropositionExtension.first E))) a b) H) (homogeneousConcat FA hFA (Term.map (DependentPathMapping.map (Functor.whiskerLeft (projection (interval
        Γ)).mapElements ((PropositionExtension.first E))) b c) q₀) (homogeneousPathMap (PropositionExtension.first E) r))) (NativeAssociativity.associator
        FA hFA (Term.map (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((PropositionExtension.first E))) a b) p₁)
        (Term.map (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((PropositionExtension.first E))) b c) q₀)
        (homogeneousPathMap (PropositionExtension.first E) r)) (NativeWhiskering.right FA hFA (NativeWhiskering.left FA hFA (Term.map
        (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((PropositionExtension.first E))) a b) p₁)
        (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((PropositionExtension.first E))) b c)
        N)) (homogeneousPathMap (PropositionExtension.first E) r)) (homogeneousReverse (pathFilling (FA.reindex (projection (interval Γ))) (hFA.reindex _)
        (Term.map (PropositionExtension.first E) a) (Term.map (PropositionExtension.first E) d)) (pathFilling_lawful (FA.reindex (projection (interval
        Γ))) (hFA.reindex _) (Term.map (PropositionExtension.first E) a) (Term.map (PropositionExtension.first E) d)) (NativeAssociativity.associator FA
        hFA (Term.map (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((PropositionExtension.first E))) a b) p₁)
        (Term.map (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((PropositionExtension.first E))) b c) q₁)
        (homogeneousPathMap (PropositionExtension.first E) r)))
    (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements ((PropositionExtension.first E))) a d)
        (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) H (homogeneousConcat (sigmaFilling FA hFA FE)
        (sigmaFilling_lawful FA hFA FE hFE) q₀ r))) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval
        Γ)).mapElements ((PropositionExtension.first E))) a d) (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE
        hFE) p₁ q₀ r)) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
        ((PropositionExtension.first E))) a d) (NativeWhiskering.right (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) (NativeWhiskering.left
        (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p₁ N) r)) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft
        (projection (interval Γ)).mapElements ((PropositionExtension.first E))) a d) (homogeneousReverse (pathFilling ((sigmaFilling FA hFA FE).reindex
        (projection (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (pathFilling_lawful ((sigmaFilling FA hFA FE).reindex (projection
        (interval Γ))) ((sigmaFilling_lawful FA hFA FE hFE).reindex _) a d) (NativeAssociativity.associator (sigmaFilling FA hFA FE) (sigmaFilling_lawful
        FA hFA FE hFE) p₁ q₁ r)))
    (NativePastingPreservation.component1_map (F := (sigmaFilling FA hFA FE)) (hF := (sigmaFilling_lawful FA hFA FE hFE)) (f :=
        (PropositionExtension.first E)) (G := FA) (hG := hFA) (hf := fun _ _ _ _ => rfl) (q₀ := q₀) (H := H) (r := r))
    (NativePastingPreservation.component2_map (F := (sigmaFilling FA hFA FE)) (hF := (sigmaFilling_lawful FA hFA FE hFE)) (f :=
        (PropositionExtension.first E)) (G := FA) (hG := hFA) (hf := fun _ _ _ _ => rfl) (p₁ := p₁) (q₀ := q₀) (r := r))
    (NativePastingPreservation.component3_map (F := (sigmaFilling FA hFA FE)) (hF := (sigmaFilling_lawful FA hFA FE hFE)) (f :=
        (PropositionExtension.first E)) (G := FA) (hG := hFA) (hf := fun _ _ _ _ => rfl) (p₁ := p₁) (N := N) (r := r))
    (NativePastingPreservation.component4_map (F := (sigmaFilling FA hFA FE)) (hF := (sigmaFilling_lawful FA hFA FE hFE)) (f :=
        (PropositionExtension.first E)) (G := FA) (hG := hFA) (hf := fun _ _ _ _ => rfl) (p₁ := p₁) (q₁ := q₁) (r := r))
  exact h.symm
end SquareKit.Cubical.Cartesian.DependentFourCellPasting.Image
