import SquareKit.Internal.Cubical.NativeFourCellPasting
import SquareKit.Internal.Cubical.DependentMappedPasting

/-! Preservation of chosen native pasting operations from primitive filling preservation.
The four component comparisons retain the actual associators and inverse cell. -/
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.Presheaf.NativePastingPreservation
open CategoryTheory
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b c : Term A} (q : Term (homogeneousPath A b c))
theorem rightMap_reindexed (σ : Δ ⟶ Γ) (p : Term (reindex (homogeneousPath A a b) σ)) :
    Term.map (Functor.whiskerLeft σ.mapElements (NativeWhiskering.rightMap F hF q)) p =
    NativeWhiskering.unreindex σ (homogeneousConcat (F.reindex σ) (hF.reindex _)
      (Term.map (EquivalenceFamilies.homogeneousReindexIso A a b σ).hom p) (homogeneousReindex q σ)) := by
  change Term.reindex (NativeWhiskering.rightSection F hF q) (pair σ p) = _
  rw [NativeWhiskering.rightSection, NativeWhiskering.unreindex_reindex, homogeneousConcat_reindex]
  rfl
theorem leftMap_reindexed (p : Term (homogeneousPath A a b)) (σ : Δ ⟶ Γ)
    (q : Term (reindex (homogeneousPath A b c) σ)) :
    Term.map (Functor.whiskerLeft σ.mapElements (NativeWhiskering.leftMap F hF p)) q =
    NativeWhiskering.unreindex σ (homogeneousConcat (F.reindex σ) (hF.reindex _)
      (homogeneousReindex p σ) (Term.map (EquivalenceFamilies.homogeneousReindexIso A b c σ).hom q)) := by
  change Term.reindex (NativeWhiskering.leftSection F hF p) (pair σ q) = _
  rw [NativeWhiskering.leftSection, NativeWhiskering.unreindex_reindex, homogeneousConcat_reindex]
  rfl
theorem pathApp_convert {Ξ : Context.{u}} {X : Family Ξ} {x y x' y' : Term X}
    (hx : x = x') (hy : y = y') (H : Term (homogeneousPath X x y)) :
    pathApp (Term.convert (congrArg₂ (homogeneousPath X) hx hy) H) = pathApp H := by
  cases hx
  cases hy
  rfl
theorem right_body {p p' : Term (homogeneousPath A a b)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p p')) :
    pathApp (NativeWhiskering.right F hF H q) =
      Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
        (NativeWhiskering.rightMap F hF q)) (pathApp H) :=
  pathApp_convert (NativeWhiskering.rightMap_apply F hF p q)
    (NativeWhiskering.rightMap_apply F hF p' q) _
theorem right_square {p p' : Term (homogeneousPath A a b)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p p')) :
    RelativeComparison.squareBody (NativeWhiskering.right F hF H q) =
      pathApp (homogeneousConcat (F.reindex (projection (interval Γ))) (hF.reindex _)
        (Term.map (EquivalenceFamilies.homogeneousReindexIso A a b (projection (interval Γ))).hom (pathApp H))
        (homogeneousReindex q (projection (interval Γ)))) := by
  have h := rightMap_reindexed F hF q (projection (interval Γ)) (pathApp H)
  have h' := congrArg (fun t => pathApp (Term.map
    (EquivalenceFamilies.homogeneousReindexIso A a c (projection (interval Γ))).hom t))
    ((right_body F hF q H).trans h)
  exact h'.trans (congrArg pathApp (Term.map_iso_roundtrip
    (EquivalenceFamilies.homogeneousReindexIso A a c (projection (interval Γ))).symm _))
attribute [local irreducible] NativeWhiskering.right homogeneousConcat
theorem right_square_map {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex A s) φ),
      G.fill s φ (box.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ box))
    {p p' : Term (homogeneousPath A a b)} (H : Term (homogeneousPath (homogeneousPath A a b) p p')) :
    RelativeComparison.squareBody (NativeWhiskering.right G hG
      (homogeneousPathMap (NativeFourCellPasting.pathMap f a b) H) (homogeneousPathMap f q)) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f)
      (RelativeComparison.squareBody (NativeWhiskering.right F hF H q)) := by
  rw [right_square, right_square]
  let σ := projection (interval Γ)
  let H' := Term.map (EquivalenceFamilies.homogeneousReindexIso A a b σ).hom (pathApp H)
  have hline : Term.map (EquivalenceFamilies.homogeneousReindexIso B (Term.map f a) (Term.map f b) σ).hom
      (pathApp (homogeneousPathMap (NativeFourCellPasting.pathMap f a b) H)) =
      homogeneousPathMap (Functor.whiskerLeft σ.mapElements f) H' := by
    apply pathApp_injective
    rfl
  have hq : homogeneousReindex (homogeneousPathMap f q) σ =
      homogeneousPathMap (Functor.whiskerLeft σ.mapElements f) (homogeneousReindex q σ) := by
    apply pathApp_injective
    rfl
  rw [hline, hq]
  exact congrArg pathApp (NativeConcat.concat_map (Functor.whiskerLeft σ.mapElements f)
    (F.reindex σ) (hF.reindex _) (G.reindex σ) (hG.reindex _)
    (fun s φ box => hf (s ≫ σ) φ box) H' (homogeneousReindex q σ))
theorem left_body (p : Term (homogeneousPath A a b)) {q q' : Term (homogeneousPath A b c)}
    (H : Term (homogeneousPath (homogeneousPath A b c) q q')) :
    pathApp (NativeWhiskering.left F hF p H) =
      Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
        (NativeWhiskering.leftMap F hF p)) (pathApp H) :=
  pathApp_convert (NativeWhiskering.leftMap_apply F hF p q)
    (NativeWhiskering.leftMap_apply F hF p q') _
theorem left_square (p : Term (homogeneousPath A a b)) {q q' : Term (homogeneousPath A b c)}
    (H : Term (homogeneousPath (homogeneousPath A b c) q q')) :
    RelativeComparison.squareBody (NativeWhiskering.left F hF p H) =
      pathApp (homogeneousConcat (F.reindex (projection (interval Γ))) (hF.reindex _)
        (homogeneousReindex p (projection (interval Γ)))
        (Term.map (EquivalenceFamilies.homogeneousReindexIso A b c (projection (interval Γ))).hom (pathApp H))) := by
  have h := leftMap_reindexed F hF p (projection (interval Γ)) (pathApp H)
  have h' := congrArg (fun t => pathApp (Term.map
    (EquivalenceFamilies.homogeneousReindexIso A a c (projection (interval Γ))).hom t))
    ((left_body F hF p H).trans h)
  exact h'.trans (congrArg pathApp (Term.map_iso_roundtrip
    (EquivalenceFamilies.homogeneousReindexIso A a c (projection (interval Γ))).symm _))

theorem left_square_map {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex A s) φ),
      G.fill s φ (box.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ box))
    (p : Term (homogeneousPath A a b)) {q q' : Term (homogeneousPath A b c)} (H : Term (homogeneousPath (homogeneousPath A b c) q q')) :
    RelativeComparison.squareBody (NativeWhiskering.left G hG (homogeneousPathMap f p)
      (homogeneousPathMap (NativeFourCellPasting.pathMap f b c) H)) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f)
      (RelativeComparison.squareBody (NativeWhiskering.left F hF p H)) := by
  rw [left_square, left_square]
  let σ := projection (interval Γ)
  let H' := Term.map (EquivalenceFamilies.homogeneousReindexIso A b c σ).hom (pathApp H)
  have hline : Term.map (EquivalenceFamilies.homogeneousReindexIso B (Term.map f b) (Term.map f c) σ).hom
      (pathApp (homogeneousPathMap (NativeFourCellPasting.pathMap f b c) H)) =
      homogeneousPathMap (Functor.whiskerLeft σ.mapElements f) H' := by
    apply pathApp_injective
    rfl
  have hp : homogeneousReindex (homogeneousPathMap f p) σ =
      homogeneousPathMap (Functor.whiskerLeft σ.mapElements f) (homogeneousReindex p σ) := by
    apply pathApp_injective
    rfl
  rw [hline, hp]
  exact congrArg pathApp (NativeConcat.concat_map (Functor.whiskerLeft σ.mapElements f)
    (F.reindex σ) (hF.reindex _) (G.reindex σ) (hG.reindex _)
    (fun s φ box => hf (s ≫ σ) φ box) (homogeneousReindex p σ) H')

theorem reverse_map {B : Family Γ} (f : A ⟶ B)
    (p : Term (homogeneousPath A a b)) :
    homogeneousPathMap f (homogeneousReverse p) =
      homogeneousReverse (homogeneousPathMap f p) := by
  apply pathApp_injective
  rfl

theorem concat_body_congr {x y z x' y' z' : Term A}
    (s : Term (homogeneousPath A x y)) (t : Term (homogeneousPath A y z))
    (s' : Term (homogeneousPath A x' y')) (t' : Term (homogeneousPath A y' z'))
    (hs : pathApp s = pathApp s') (ht : pathApp t = pathApp t') :
    pathApp (homogeneousConcat F hF s t) = pathApp (homogeneousConcat F hF s' t') := by
  have hx : x = x' := (pathApp_zero s).symm.trans
    ((congrArg (fun w => Term.reindex w (endpointSub Γ false)) hs).trans (pathApp_zero s'))
  have hy : y = y' := (pathApp_one s).symm.trans
    ((congrArg (fun w => Term.reindex w (endpointSub Γ true)) hs).trans (pathApp_one s'))
  have hz : z = z' := (pathApp_one t).symm.trans
    ((congrArg (fun w => Term.reindex w (endpointSub Γ true)) ht).trans (pathApp_one t'))
  cases hx
  cases hy
  cases hz
  cases pathApp_injective hs
  cases pathApp_injective ht
  rfl

theorem square_concat_map {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex A s) φ),
      G.fill s φ (box.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ box))
    {p₀ p₁ p₂ : Term (homogeneousPath A a b)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁))
    (J : Term (homogeneousPath (homogeneousPath A a b) p₁ p₂)) :
    RelativeComparison.squareBody (homogeneousConcat
      (pathFilling (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f b))
      (pathFilling_lawful (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f b))
      (homogeneousPathMap (NativeFourCellPasting.pathMap f a b) H)
      (homogeneousPathMap (NativeFourCellPasting.pathMap f a b) J)) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f)
      (RelativeComparison.squareBody (homogeneousConcat
        (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a b)
        (pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a b) H J)) := by
  let π := projection (interval Γ)
  let K := pathFilling (F.reindex π) (hF.reindex _) a b
  have hK := pathFilling_lawful (F.reindex π) (hF.reindex _) a b
  let L := pathFilling (G.reindex π) (hG.reindex _) (Term.map f a) (Term.map f b)
  have hL := pathFilling_lawful (G.reindex π) (hG.reindex _) (Term.map f a) (Term.map f b)
  have hm := NativeConcat.concat_map (NativeFourCellPasting.pathMap f a b)
    K hK L hL (SelectedPathTransport.filling_map (Functor.whiskerLeft π.mapElements f)
      (F.reindex π) (hF.reindex _) (G.reindex π) (hG.reindex _)
      (fun s φ box => hf (s ≫ π) φ box) a b) H J
  exact congrArg RelativeComparison.squareBody hm

theorem square_body_injective {p₀ p₁ : Term (homogeneousPath A a b)}
    {H J : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁)}
    (h : RelativeComparison.squareBody H = RelativeComparison.squareBody J) : H = J := by
  apply pathApp_injective
  apply Term.map_injective_of_iso (EquivalenceFamilies.homogeneousReindexIso A a b (projection (interval Γ)))
  exact pathApp_injective h

theorem square_concat_congr {p₀ p₁ p₂ q₀ q₁ q₂ : Term (homogeneousPath A a b)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁))
    (J : Term (homogeneousPath (homogeneousPath A a b) p₁ p₂))
    (H' : Term (homogeneousPath (homogeneousPath A a b) q₀ q₁))
    (J' : Term (homogeneousPath (homogeneousPath A a b) q₁ q₂))
    (hH : RelativeComparison.squareBody H = RelativeComparison.squareBody H')
    (hJ : RelativeComparison.squareBody J = RelativeComparison.squareBody J') :
    RelativeComparison.squareBody (homogeneousConcat
      (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a b)
      (pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a b) H J) =
    RelativeComparison.squareBody (homogeneousConcat
      (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a b)
      (pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a b) H' J') := by
  have h₀ : p₀ = q₀ := pathApp_injective ((RelativeComparison.squareBody_zero H).symm.trans
    ((congrArg (fun t => Term.reindex t (liftSub (interval (total (interval Γ))) (endpointSub Γ false))) hH).trans
      (RelativeComparison.squareBody_zero H')))
  have h₁ : p₁ = q₁ := pathApp_injective ((RelativeComparison.squareBody_one H).symm.trans
    ((congrArg (fun t => Term.reindex t (liftSub (interval (total (interval Γ))) (endpointSub Γ true))) hH).trans
      (RelativeComparison.squareBody_one H')))
  have h₂ : p₂ = q₂ := pathApp_injective ((RelativeComparison.squareBody_one J).symm.trans
    ((congrArg (fun t => Term.reindex t (liftSub (interval (total (interval Γ))) (endpointSub Γ true))) hJ).trans
      (RelativeComparison.squareBody_one J')))
  cases h₀
  cases h₁
  cases h₂
  cases square_body_injective hH
  cases square_body_injective hJ
  rfl

theorem right_square_congr {p₀ p₁ p₂ p₃ : Term (homogeneousPath A a b)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁))
    (H' : Term (homogeneousPath (homogeneousPath A a b) p₂ p₃))
    (q q' : Term (homogeneousPath A b c))
    (hH : RelativeComparison.squareBody H = RelativeComparison.squareBody H')
    (hq : pathApp q = pathApp q') :
    RelativeComparison.squareBody (NativeWhiskering.right F hF H q) =
      RelativeComparison.squareBody (NativeWhiskering.right F hF H' q') := by
  rw [right_square, right_square]
  apply concat_body_congr
  · exact hH
  · cases pathApp_injective hq
    rfl

theorem left_square_congr {q₀ q₁ q₂ q₃ : Term (homogeneousPath A b c)}
    (p p' : Term (homogeneousPath A a b))
    (H : Term (homogeneousPath (homogeneousPath A b c) q₀ q₁))
    (H' : Term (homogeneousPath (homogeneousPath A b c) q₂ q₃))
    (hp : pathApp p = pathApp p')
    (hH : RelativeComparison.squareBody H = RelativeComparison.squareBody H') :
    RelativeComparison.squareBody (NativeWhiskering.left F hF p H) =
      RelativeComparison.squareBody (NativeWhiskering.left F hF p' H') := by
  rw [left_square, left_square]
  apply concat_body_congr
  · cases pathApp_injective hp
    rfl
  · exact hH
theorem square_concat_map_congr {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex A s) φ),
      G.fill s φ (box.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ box))
    {p₀ p₁ p₂ : Term (homogeneousPath A a b)}
    {q₀ q₁ q₂ : Term (homogeneousPath B (Term.map f a) (Term.map f b))}
    (H : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁))
    (J : Term (homogeneousPath (homogeneousPath A a b) p₁ p₂))
    (H' : Term (homogeneousPath (homogeneousPath B (Term.map f a) (Term.map f b)) q₀ q₁))
    (J' : Term (homogeneousPath (homogeneousPath B (Term.map f a) (Term.map f b)) q₁ q₂))
    (hH : RelativeComparison.squareBody H' = Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f)
      (RelativeComparison.squareBody H))
    (hJ : RelativeComparison.squareBody J' = Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f)
      (RelativeComparison.squareBody J)) :
    RelativeComparison.squareBody (homogeneousConcat
      (pathFilling (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f b))
      (pathFilling_lawful (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f b)) H' J') =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f)
      (RelativeComparison.squareBody (homogeneousConcat
        (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a b)
        (pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a b) H J)) := by
  exact (square_concat_congr G hG H' J'
    (homogeneousPathMap (NativeFourCellPasting.pathMap f a b) H)
    (homogeneousPathMap (NativeFourCellPasting.pathMap f a b) J) hH hJ).trans
    (square_concat_map F hF f G hG hf H J)

theorem square_reverse_congr {p₀ p₁ q₀ q₁ : Term (homogeneousPath A a b)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁))
    (J : Term (homogeneousPath (homogeneousPath A a b) q₀ q₁))
    (h : RelativeComparison.squareBody H = RelativeComparison.squareBody J) :
    RelativeComparison.squareBody (homogeneousReverse H) = RelativeComparison.squareBody (homogeneousReverse J) := by
  have h₀ : p₀ = q₀ := pathApp_injective ((RelativeComparison.squareBody_zero H).symm.trans
    ((congrArg (fun t => Term.reindex t (liftSub (interval (total (interval Γ))) (endpointSub Γ false))) h).trans
      (RelativeComparison.squareBody_zero J)))
  have h₁ : p₁ = q₁ := pathApp_injective ((RelativeComparison.squareBody_one H).symm.trans
    ((congrArg (fun t => Term.reindex t (liftSub (interval (total (interval Γ))) (endpointSub Γ true))) h).trans
      (RelativeComparison.squareBody_one J)))
  cases h₀
  cases h₁
  cases square_body_injective h
  rfl
theorem square_reverse_map {B : Family Γ} (f : A ⟶ B)
    {p₀ p₁ : Term (homogeneousPath A a b)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁)) :
    RelativeComparison.squareBody (homogeneousReverse (homogeneousPathMap (NativeFourCellPasting.pathMap f a b) H)) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f)
      (RelativeComparison.squareBody (homogeneousReverse H)) := by
  exact (congrArg RelativeComparison.squareBody (reverse_map (NativeFourCellPasting.pathMap f a b) H)).symm
theorem prefix_square_map {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex A s) φ),
      G.fill s φ (box.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ box))
    {d : Term A} {p₀ p₁ : Term (homogeneousPath A a b)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁))
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) :
    RelativeComparison.squareBody (NativeWhiskering.right G hG (homogeneousPathMap (NativeFourCellPasting.pathMap f a b) H) (homogeneousConcat G hG
        (homogeneousPathMap f q) (homogeneousPathMap f r))) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f) (RelativeComparison.squareBody
        (NativeWhiskering.right F hF H (homogeneousConcat F hF q r))) := by
  have hc : (homogeneousConcat G hG (homogeneousPathMap f q) (homogeneousPathMap f r)) = homogeneousPathMap f (homogeneousConcat F hF q r) :=
    NativeConcat.concat_map f F hF G hG hf q r
  exact (right_square_congr G hG (homogeneousPathMap (NativeFourCellPasting.pathMap f a b) H) (homogeneousPathMap (NativeFourCellPasting.pathMap f a b) H)
      (homogeneousConcat G hG (homogeneousPathMap f q) (homogeneousPathMap f r))
    (homogeneousPathMap f (homogeneousConcat F hF q r)) rfl (congrArg pathApp hc)).trans
    (right_square_map F hF (homogeneousConcat F hF q r) f G hG hf H)

attribute [local irreducible] NativeWhiskering.left NativeAssociativity.associator homogeneousReverse
theorem paste_square_map {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex A s) φ),
      G.fill s φ (box.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ box))
    {d : Term A} {p₀ p₁ : Term (homogeneousPath A a b)}
    {q₀ q₁ : Term (homogeneousPath A b c)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁))
    (N : Term (homogeneousPath (homogeneousPath A b c) q₀ q₁))
    (r : Term (homogeneousPath A c d)) :
    NativeFourCellPasting.square G hG
      (homogeneousPathMap (NativeFourCellPasting.pathMap f a b) H)
      (homogeneousPathMap (NativeFourCellPasting.pathMap f b c) N) (homogeneousPathMap f r) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f)
      (NativeFourCellPasting.square F hF H N r) := by
  unfold NativeFourCellPasting.square NativeFourCellPasting.paste
  apply square_concat_map_congr F hF f G hG hf
  · apply square_concat_map_congr F hF f G hG hf
    · apply square_concat_map_congr F hF f G hG hf
      · have he := congrArg (fun v => RelativeComparison.squareBody
          (NativeWhiskering.right G hG (homogeneousPathMap (NativeFourCellPasting.pathMap f a b) H)
            (homogeneousConcat G hG v (homogeneousPathMap f r)))) (NativeFourCellPasting.pathMap_apply f b c q₀)
        exact he.trans (prefix_square_map F hF f G hG hf H q₀ r)
      · have he := congrArg₂ (fun v w => NativeAssociativity.square G hG (Term.map f a) v w (homogeneousPathMap f r))
          (NativeFourCellPasting.pathMap_apply f a b p₁) (NativeFourCellPasting.pathMap_apply f b c q₀)
        exact he.trans (NativeAssociativity.square_map f F hF G hG hf a p₁ q₀ r)
    · have he := congrArg (fun v => RelativeComparison.squareBody
        (NativeWhiskering.right G hG (NativeWhiskering.left G hG v
          (homogeneousPathMap (NativeFourCellPasting.pathMap f b c) N)) (homogeneousPathMap f r))) (NativeFourCellPasting.pathMap_apply f a b p₁)
      apply he.trans
      exact (right_square_congr G hG
        (NativeWhiskering.left G hG (homogeneousPathMap f p₁) (homogeneousPathMap (NativeFourCellPasting.pathMap f b c) N))
        (homogeneousPathMap (NativeFourCellPasting.pathMap f a c) (NativeWhiskering.left F hF p₁ N))
        (homogeneousPathMap f r) (homogeneousPathMap f r)
        (left_square_map F hF f G hG hf p₁ N) rfl).trans
        (right_square_map F hF r f G hG hf (NativeWhiskering.left F hF p₁ N))
  · have he := congrArg₂ (fun v w => RelativeComparison.squareBody
      (homogeneousReverse (NativeAssociativity.associator G hG (Term.map f a) v w (homogeneousPathMap f r))))
      (NativeFourCellPasting.pathMap_apply f a b p₁) (NativeFourCellPasting.pathMap_apply f b c q₁)
    apply he.trans
    exact (square_reverse_congr (NativeAssociativity.associator G hG (Term.map f a) (homogeneousPathMap f p₁) (homogeneousPathMap f q₁)
        (homogeneousPathMap f r))
      (homogeneousPathMap (NativeFourCellPasting.pathMap f a d) (NativeAssociativity.associator F hF a p₁ q₁ r))
      (NativeAssociativity.square_map f F hF G hG hf a p₁ q₁ r)).trans
      (square_reverse_map f (NativeAssociativity.associator F hF a p₁ q₁ r))

end SquareKit.Cubical.Presheaf.NativePastingPreservation

namespace SquareKit.Cubical.Presheaf.NativePastingPreservation
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful) {a b c : Term A}
variable {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex A s) φ),
      G.fill s φ (box.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ box))
    {d : Term A} {p₀ p₁ : Term (homogeneousPath A a b)}
    {q₀ q₁ : Term (homogeneousPath A b c)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁))
    (N : Term (homogeneousPath (homogeneousPath A b c) q₀ q₁))
    (r : Term (homogeneousPath A c d)) 
attribute [local irreducible] homogeneousConcat NativeWhiskering.right NativeWhiskering.left NativeAssociativity.associator homogeneousReverse
include hf in
theorem component1_map : RelativeComparison.squareBody (NativeWhiskering.right G hG (homogeneousPathMap (NativeFourCellPasting.pathMap f a b) H)
    (homogeneousConcat G hG (Term.map (NativeFourCellPasting.pathMap f b c) q₀) (homogeneousPathMap f r))) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f) (RelativeComparison.squareBody
        (NativeWhiskering.right F hF H (homogeneousConcat F hF q₀ r))) := by
  have he := congrArg (fun v => RelativeComparison.squareBody
    (NativeWhiskering.right G hG (homogeneousPathMap (NativeFourCellPasting.pathMap f a b) H)
      (homogeneousConcat G hG v (homogeneousPathMap f r)))) (NativeFourCellPasting.pathMap_apply f b c q₀)
  exact he.trans (prefix_square_map F hF f G hG hf H q₀ r)
include hf in
theorem component2_map : RelativeComparison.squareBody (NativeAssociativity.associator G hG (Term.map f a) (Term.map (NativeFourCellPasting.pathMap f a b)
    p₁) (Term.map (NativeFourCellPasting.pathMap f b c) q₀) (homogeneousPathMap f r)) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f) (RelativeComparison.squareBody
        (NativeAssociativity.associator F hF a p₁ q₀ r)) := by
  have he := congrArg₂ (fun v w => NativeAssociativity.square G hG (Term.map f a) v w (homogeneousPathMap f r))
    (NativeFourCellPasting.pathMap_apply f a b p₁) (NativeFourCellPasting.pathMap_apply f b c q₀)
  exact he.trans (NativeAssociativity.square_map f F hF G hG hf a p₁ q₀ r)
include hf in
theorem component3_map : RelativeComparison.squareBody (NativeWhiskering.right G hG (NativeWhiskering.left G hG (Term.map (NativeFourCellPasting.pathMap f
    a b) p₁) (homogeneousPathMap (NativeFourCellPasting.pathMap f b c) N)) (homogeneousPathMap f r)) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f) (RelativeComparison.squareBody
        (NativeWhiskering.right F hF (NativeWhiskering.left F hF p₁ N) r)) := by
  have he := congrArg (fun v => RelativeComparison.squareBody
    (NativeWhiskering.right G hG (NativeWhiskering.left G hG v
      (homogeneousPathMap (NativeFourCellPasting.pathMap f b c) N)) (homogeneousPathMap f r))) (NativeFourCellPasting.pathMap_apply f a b p₁)
  apply he.trans
  exact (right_square_congr G hG
    (NativeWhiskering.left G hG (homogeneousPathMap f p₁) (homogeneousPathMap (NativeFourCellPasting.pathMap f b c) N))
    (homogeneousPathMap (NativeFourCellPasting.pathMap f a c) (NativeWhiskering.left F hF p₁ N))
    (homogeneousPathMap f r) (homogeneousPathMap f r)
    (left_square_map F hF f G hG hf p₁ N) rfl).trans
    (right_square_map F hF r f G hG hf (NativeWhiskering.left F hF p₁ N))
include hf in
theorem component4_map : RelativeComparison.squareBody (homogeneousReverse (NativeAssociativity.associator G hG (Term.map f a) (Term.map
    (NativeFourCellPasting.pathMap f a b) p₁) (Term.map (NativeFourCellPasting.pathMap f b c) q₁) (homogeneousPathMap f r))) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f) (RelativeComparison.squareBody
        (homogeneousReverse (NativeAssociativity.associator F hF a p₁ q₁ r))) := by
  have he := congrArg₂ (fun v w => RelativeComparison.squareBody
    (homogeneousReverse (NativeAssociativity.associator G hG (Term.map f a) v w (homogeneousPathMap f r))))
    (NativeFourCellPasting.pathMap_apply f a b p₁) (NativeFourCellPasting.pathMap_apply f b c q₁)
  apply he.trans
  exact (square_reverse_congr (NativeAssociativity.associator G hG (Term.map f a) (homogeneousPathMap f p₁) (homogeneousPathMap f q₁) (homogeneousPathMap f r))
    (homogeneousPathMap (NativeFourCellPasting.pathMap f a d) (NativeAssociativity.associator F hF a p₁ q₁ r))
    (NativeAssociativity.square_map f F hF G hG hf a p₁ q₁ r)).trans
    (square_reverse_map f (NativeAssociativity.associator F hF a p₁ q₁ r))
end SquareKit.Cubical.Presheaf.NativePastingPreservation
