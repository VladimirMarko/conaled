import SquareKit.Internal.Cubical.DependentMappedPasting

/-! Comparisons of mapped composition with independently rebuilt source and target fillings.
The construction retains the changing boundary paths and its selected base comparison. -/
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.Presheaf.RebuiltMappedComparison
open CategoryTheory
universe u
section Boundary
variable {Ξ : Context.{u}} {A : Family Ξ} {s₀ s₁ t₀ t₁ : Term A}
    (S : Term (homogeneousPath A s₀ s₁))
    (T : Term (homogeneousPath A t₀ t₁))
    (C₀ : Term (homogeneousPath A s₀ t₀))
    (C₁ : Term (homogeneousPath A s₁ t₁))
def line := homogeneousPath (reindex A (projection (interval Ξ))) (pathApp S) (pathApp T)
def left : Term (reindex (line S T) (endpointSub Ξ false)) :=
  Term.map (EquivalenceFamilies.homogeneousReindexIso
    (reindex A (projection (interval Ξ))) (pathApp S) (pathApp T) (endpointSub Ξ false)).inv
    (pathLam (pathApp C₀)
      ((pathApp_zero C₀).trans (pathApp_zero S).symm)
      ((pathApp_one C₀).trans (pathApp_zero T).symm))
def right : Term (reindex (line S T) (endpointSub Ξ true)) :=
  Term.map (EquivalenceFamilies.homogeneousReindexIso
    (reindex A (projection (interval Ξ))) (pathApp S) (pathApp T) (endpointSub Ξ true)).inv
    (pathLam (pathApp C₁)
      ((pathApp_zero C₁).trans (pathApp_one S).symm)
      ((pathApp_one C₁).trans (pathApp_one T).symm))
def square := path (line S T) (left S T C₀) (right S T C₁)
noncomputable def filling (F : Filling A) (hF : F.Lawful) : Filling (square S T C₀ C₁) :=
  pathFilling
    (pathFilling (F.reindex (projection (interval (total (interval Ξ))) ≫ projection (interval Ξ)))
      (hF.reindex _) (pathApp S) (pathApp T))
    (pathFilling_lawful _ (hF.reindex _) _ _) (left S T C₀) (right S T C₁)
theorem filling_lawful (F : Filling A) (hF : F.Lawful) :
    (filling S T C₀ C₁ F hF).Lawful :=
  pathFilling_lawful _ (pathFilling_lawful _ (hF.reindex _) _ _) _ _
variable {S T C₀ C₁}
def body (W : Term (square S T C₀ C₁)) : Term (reindex A
    (projection (interval (total (interval Ξ))) ≫ projection (interval Ξ))) :=
  pathApp (pathApp W)
theorem body_source (W : Term (square S T C₀ C₁)) :
    (body W).reindex (endpointSub (total (interval Ξ)) false) = pathApp S :=
  pathApp_zero (pathApp W)
theorem body_target (W : Term (square S T C₀ C₁)) :
    (body W).reindex (endpointSub (total (interval Ξ)) true) = pathApp T :=
  pathApp_one (pathApp W)
theorem body_zero (W : Term (square S T C₀ C₁)) :
    (body W).reindex (liftSub (interval (total (interval Ξ))) (endpointSub Ξ false)) = pathApp C₀ := by
  let i := EquivalenceFamilies.homogeneousReindexIso
    (reindex A (projection (interval Ξ))) (pathApp S) (pathApp T) (endpointSub Ξ false)
  have e := congrArg (fun t => pathApp (Term.map i.hom t)) (pathApp_zero W)
  have ee : Term.map i.hom (left S T C₀) =
      pathLam (pathApp C₀)
        ((pathApp_zero C₀).trans (pathApp_zero S).symm)
        ((pathApp_one C₀).trans (pathApp_zero T).symm) := by
    apply Term.ext
    intro x
    exact i.inv_hom_id_app_apply x _
  exact e.trans (congrArg pathApp ee)
theorem body_one (W : Term (square S T C₀ C₁)) :
    (body W).reindex (liftSub (interval (total (interval Ξ))) (endpointSub Ξ true)) = pathApp C₁ := by
  let i := EquivalenceFamilies.homogeneousReindexIso
    (reindex A (projection (interval Ξ))) (pathApp S) (pathApp T) (endpointSub Ξ true)
  have e := congrArg (fun t => pathApp (Term.map i.hom t)) (pathApp_one W)
  have ee : Term.map i.hom (right S T C₁) =
      pathLam (pathApp C₁)
        ((pathApp_zero C₁).trans (pathApp_one S).symm)
        ((pathApp_one C₁).trans (pathApp_one T).symm) := by
    apply Term.ext
    intro x
    exact i.inv_hom_id_app_apply x _
  exact e.trans (congrArg pathApp ee)
end Boundary
section Cap
variable {Γ : Context.{u}} {A : Family (total (interval Γ))}
    {s₀ s₁ t₀ t₁ : Term A}
    (S : Term (homogeneousPath A s₀ s₁))
    (T : Term (homogeneousPath A t₀ t₁))
    (C₀ : Term (homogeneousPath A s₀ t₀))
    (C₁ : Term (homogeneousPath A s₁ t₁))
def constantCap {a b : Term A} (H : Term (homogeneousPath A a b)) (v : Term A) : Prop :=
  ∀ (x : Γ.Elements) {y : (total (interval Γ)).Elements}
    (f : (endpointSub Γ false).mapElements.obj x ⟶ y)
    (r : (interval (total (interval Γ))).obj y), (H.val _).val.val f r = v.val y
theorem constantCap_value {a b : Term A} {H : Term (homogeneousPath A a b)}
    {v : Term A} (h : constantCap H v) (x : Γ.Elements)
    {y : (total (interval Γ)).Elements}
    (f : (endpointSub Γ false).mapElements.obj x ⟶ y)
    (r : (interval (total (interval Γ))).obj y) :
    (H.val y).val.val (𝟙 y) r = v.val y := by
  have e := congrArg (fun q => q.val.val (𝟙 y) r) (H.property f)
  change (H.val _).val.val (f ≫ 𝟙 y) r = _ at e
  simpa only [Category.comp_id] using e.symm.trans (h x (f ≫ 𝟙 y) r)
theorem constantCap_restrict {a b : Term A} {H : Term (homogeneousPath A a b)}
    {v : Term A} (h : constantCap H v) (x : Γ.Elements)
    {y z : (total (interval Γ)).Elements}
    (f : (endpointSub Γ false).mapElements.obj x ⟶ y) (g : y ⟶ z)
    (r : (interval (total (interval Γ))).obj z) :
    (H.val y).val.val g r = v.val z := by
  exact (congrArg (fun q => q.val.val g r) (H.property f)).symm.trans (h x (f ≫ g) r)
variable (hS : constantCap S s₀) (hT : constantCap T s₀)
    (hC₀ : constantCap C₀ s₀) (hC₁ : constantCap C₁ s₀)
def initial : Term (reindex (square S T C₀ C₁) (endpointSub Γ false)) where
  val x := ⟨{
    val := fun {y} f u => ⟨{
      val := fun {z} _g _j => s₀.val ((projection (interval (total (interval Γ)))).mapElements.obj z)
      naturality := fun _g h _j => s₀.property ((projection (interval (total (interval Γ)))).mapElements.map h) },
      fun {z} g => ⟨(constantCap_value hS x (f ≫ (projection (interval (total (interval Γ)))).mapElements.map g) z.val.2).symm,
        (constantCap_value hT x (f ≫ (projection (interval (total (interval Γ)))).mapElements.map g) z.val.2).symm⟩⟩
    naturality := fun _f _g _u => by
      apply Subtype.ext
      apply PiElement.ext
      intro z h j
      rfl },
    fun {y} f => ⟨by
      apply Subtype.ext
      apply PiElement.ext
      intro z g j
      obtain ⟨⟨z', g'⟩, hg⟩ := (substitutionArrowEquiv (endpointSub (total (interval Γ)) false) y).surjective ⟨z, g⟩
      change (⟨(endpointSub (total (interval Γ)) false).mapElements.obj z',
        (endpointSub (total (interval Γ)) false).mapElements.map g'⟩ : Σ z, _ ⟶ z) = ⟨z, g⟩ at hg
      cases hg
      change s₀.val z' = piInverseValue (A := interval (total (interval (total (interval Γ)))))
        (B := reindex A (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ)))))
        (endpointSub (total (interval Γ)) false) _
        ((endpointSub (total (interval Γ)) false).mapElements.map g') j
      exact ((piInverseValue_map (A := interval (total (interval (total (interval Γ)))))
        (B := reindex A (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ)))))
        (endpointSub (total (interval Γ)) false) _ g' j).trans
          (constantCap_value hC₀ x (f ≫ g') j)).symm,
    by
      apply Subtype.ext
      apply PiElement.ext
      intro z g j
      obtain ⟨⟨z', g'⟩, hg⟩ := (substitutionArrowEquiv (endpointSub (total (interval Γ)) true) y).surjective ⟨z, g⟩
      change (⟨(endpointSub (total (interval Γ)) true).mapElements.obj z',
        (endpointSub (total (interval Γ)) true).mapElements.map g'⟩ : Σ z, _ ⟶ z) = ⟨z, g⟩ at hg
      cases hg
      change s₀.val z' = piInverseValue (A := interval (total (interval (total (interval Γ)))))
        (B := reindex A (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ)))))
        (endpointSub (total (interval Γ)) true) _
        ((endpointSub (total (interval Γ)) true).mapElements.map g') j
      exact ((piInverseValue_map (A := interval (total (interval (total (interval Γ)))))
        (B := reindex A (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ)))))
        (endpointSub (total (interval Γ)) true) _ g' j).trans
          (constantCap_value hC₁ x (f ≫ g') j)).symm⟩⟩
  property f := by
    apply Subtype.ext
    apply PiElement.ext
    intro y g u
    apply Subtype.ext
    apply PiElement.ext
    intro z h j
    rfl
noncomputable def filled (F : Filling A) (hF : F.Lawful) : Term (square S T C₀ C₁) :=
  (filling S T C₀ C₁ F hF).fill (𝟙 _) (Cofibration.bot Γ)
    (OpenBox.empty _ (initial S T C₀ C₁ hS hT hC₀ hC₁))
theorem filled_cap (F : Filling A) (hF : F.Lawful) :
    (filled S T C₀ C₁ hS hT hC₀ hC₁ F hF).reindex (endpointSub Γ false) =
      initial S T C₀ C₁ hS hT hC₀ hC₁ :=
  ((filling_lawful S T C₀ C₁ F hF).fills (𝟙 _) (Cofibration.bot Γ)
    (OpenBox.empty _ (initial S T C₀ C₁ hS hT hC₀ hC₁))).1
end Cap
section ComparisonCaps
variable {Γ : Context.{u}} {A B : Family (total (interval Γ))}
theorem comparison_cap (s t : Term A) (h : s.reindex (endpointSub Γ false) = t.reindex (endpointSub Γ false))
    (F : Filling A) (hF : F.Lawful) :
    constantCap (RelativeFillingComparison.comparison (Cofibration.bot Γ) s t
      (fun _ hx => (Bool.false_ne_true hx).elim) h F hF) s := by
  intro x y f r
  exact congrArg (fun q => (q.val x).val.val f r)
    (RelativeFillingComparison.comparison_initial (Cofibration.bot Γ) s t _ h F hF)
theorem fillers_cap (F G : Filling A) (hF : F.Lawful) (hG : G.Lawful)
    (b : OpenBox A (Cofibration.bot Γ)) :
    constantCap (RelativeFillingComparison.fillers F G hF hG (𝟙 _) (Cofibration.bot Γ) b)
      (F.fill (𝟙 _) (Cofibration.bot Γ) b) := by
  unfold RelativeFillingComparison.fillers
  exact comparison_cap _ _ _ _ _
theorem mapped_cap (f : A ⟶ B) (F : Filling A) (G : Filling B)
    (hF : F.Lawful) (hG : G.Lawful) (b : OpenBox A (Cofibration.bot Γ)) :
    constantCap (RelativeFillingComparison.mappedFillers f F G hF hG (Cofibration.bot Γ) b)
      (Term.map f (F.fill (𝟙 _) (Cofibration.bot Γ) b)) := by
  unfold RelativeFillingComparison.mappedFillers
  exact comparison_cap _ _ _ _ _
theorem constantCap_map (f : A ⟶ B) {a b v : Term A}
    (H : Term (homogeneousPath A a b)) (h : constantCap H v) :
    constantCap (homogeneousPathMap f H) (Term.map f v) := by
  intro x y g r
  exact congrArg (f.app y) (constantCap_value h x g r)
theorem constantCap_change {a b v w : Term A} {H : Term (homogeneousPath A a b)}
    (h : constantCap H v) (e : v.reindex (endpointSub Γ false) = w.reindex (endpointSub Γ false)) :
    constantCap H w := by
  intro x y f r
  exact (h x f r).trans ((v.property f).symm.trans
    ((congrArg (A.map f) (congrArg (fun q => q.val x) e)).trans (w.property f)))
end ComparisonCaps
section ActualFillers
variable {Γ : Context.{u}} {A B : Family (total (interval Γ))}
    (f : A ⟶ B) (F₀ F₁ : Filling A) (G₀ G₁ : Filling B)
    (hF₀ : F₀.Lawful) (hF₁ : F₁.Lawful) (hG₀ : G₀.Lawful) (hG₁ : G₁.Lawful)
    (b : OpenBox A (Cofibration.bot Γ))
noncomputable def source := homogeneousPathMap f
  (RelativeFillingComparison.fillers F₀ F₁ hF₀ hF₁ (𝟙 _) (Cofibration.bot Γ) b)
noncomputable def target :=
  RelativeFillingComparison.fillers G₀ G₁ hG₀ hG₁ (𝟙 _) (Cofibration.bot Γ) (b.map f)
noncomputable def rebuilt : Term (square
    (source f F₀ F₁ hF₀ hF₁ b) (target f G₀ G₁ hG₀ hG₁ b)
    (RelativeFillingComparison.mappedFillers f F₀ G₀ hF₀ hG₀ (Cofibration.bot Γ) b)
    (RelativeFillingComparison.mappedFillers f F₁ G₁ hF₁ hG₁ (Cofibration.bot Γ) b)) := by
  let S := source f F₀ F₁ hF₀ hF₁ b
  let T := target f G₀ G₁ hG₀ hG₁ b
  let C₀ := RelativeFillingComparison.mappedFillers f F₀ G₀ hF₀ hG₀ (Cofibration.bot Γ) b
  let C₁ := RelativeFillingComparison.mappedFillers f F₁ G₁ hF₁ hG₁ (Cofibration.bot Γ) b
  have hS := constantCap_map f _ (fillers_cap F₀ F₁ hF₀ hF₁ b)
  have hT := constantCap_change (w := Term.map f (F₀.fill (𝟙 _) (Cofibration.bot Γ) b)) (fillers_cap G₀ G₁ hG₀ hG₁ (b.map f))
    ((hG₀.fills (𝟙 _) (Cofibration.bot Γ) (b.map f)).1.trans
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements f))
        (hF₀.fills (𝟙 _) (Cofibration.bot Γ) b).1).symm)
  have hC₀ := mapped_cap f F₀ G₀ hF₀ hG₀ b
  have hC₁ := constantCap_change (w := Term.map f (F₀.fill (𝟙 _) (Cofibration.bot Γ) b)) (mapped_cap f F₁ G₁ hF₁ hG₁ b)
    (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements f))
      ((hF₁.fills (𝟙 _) (Cofibration.bot Γ) b).1.trans
        (hF₀.fills (𝟙 _) (Cofibration.bot Γ) b).1.symm))
  exact filled S T C₀ C₁ hS hT hC₀ hC₁ G₀ hG₀
end ActualFillers
section NativeConsumer
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F₀ F₁ : Filling A) (G₀ G₁ : Filling B)
    (hF₀ : F₀.Lawful) (hF₁ : F₁.Lawful) (hG₀ : G₀.Lawful) (hG₁ : G₁.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
noncomputable def nativeRebuilt := rebuilt (NativeConcat.mapLine (a := a) f q)
  (NativeConcat.filling q F₀ hF₀) (NativeConcat.filling q F₁ hF₁)
  (NativeConcat.filling (homogeneousPathMap f q) G₀ hG₀)
  (NativeConcat.filling (homogeneousPathMap f q) G₁ hG₁)
  (pathFilling_lawful _ (hF₀.reindex _) _ _) (pathFilling_lawful _ (hF₁.reindex _) _ _)
  (pathFilling_lawful _ (hG₀.reindex _) _ _) (pathFilling_lawful _ (hG₁.reindex _) _ _)
  (OpenBox.empty _ (Term.map (NativeConcat.startIso q).inv p))
noncomputable def nativeBody := pathApp (Term.map (pathReindexIso
    (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    ((Term.map f a).reindex (projection (interval Γ))) (pathApp (homogeneousPathMap f q))
    (projection (interval (total (interval (total (interval Γ))))) ≫
      projection (interval (total (interval Γ))))).hom
    (body (nativeRebuilt f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)))
theorem nativeBody_zero : (nativeBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q).reindex
    (liftSub (interval (total (interval (total (interval (total (interval Γ)))))))
      (liftSub (interval (total (interval (total (interval Γ)))))
        (endpointSub (total (interval Γ)) false))) =
    NativeConcat.comparisonCube f F₀ hF₀ G₀ hG₀ p q := by
  have e := body_zero (nativeRebuilt f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
  exact congrArg (fun t => pathApp (Term.map (pathReindexIso
    (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    ((Term.map f a).reindex (projection (interval Γ))) (pathApp (homogeneousPathMap f q))
    (projection (interval (total (interval Γ))))).hom t)) e
theorem nativeBody_one : (nativeBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q).reindex
    (liftSub (interval (total (interval (total (interval (total (interval Γ)))))))
      (liftSub (interval (total (interval (total (interval Γ)))))
        (endpointSub (total (interval Γ)) true))) =
    NativeConcat.comparisonCube f F₁ hF₁ G₁ hG₁ p q := by
  have e := body_one (nativeRebuilt f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
  exact congrArg (fun t => pathApp (Term.map (pathReindexIso
    (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    ((Term.map f a).reindex (projection (interval Γ))) (pathApp (homogeneousPathMap f q))
    (projection (interval (total (interval Γ))))).hom t)) e
end NativeConsumer
end SquareKit.Cubical.Presheaf.RebuiltMappedComparison

namespace SquareKit.Cubical.Presheaf.RebuiltMappedComparison
open CategoryTheory
universe u
section Projection
variable {Ξ : Context.{u}} {A B : Family Ξ} (e : A ⟶ B)
    {s₀ s₁ t₀ t₁ : Term A}
    (S : Term (homogeneousPath A s₀ s₁)) (T : Term (homogeneousPath A t₀ t₁))
    (C₀ : Term (homogeneousPath A s₀ t₀))
def lineMap : line S T ⟶ line (homogeneousPathMap e S) (homogeneousPathMap e T) :=
  SelectedPathTransport.map (Functor.whiskerLeft
    (projection (interval (total (interval Ξ))) ≫ projection (interval Ξ)).mapElements e)
    (pathApp S) (pathApp T)
theorem left_map : Term.map (Functor.whiskerLeft (endpointSub Ξ false).mapElements (lineMap e S T))
    (left S T C₀) = left (homogeneousPathMap e S) (homogeneousPathMap e T) (homogeneousPathMap e C₀) := by
  let i := EquivalenceFamilies.homogeneousReindexIso
    (reindex A (projection (interval Ξ))) (pathApp S) (pathApp T) (endpointSub Ξ false)
  let j := EquivalenceFamilies.homogeneousReindexIso
    (reindex B (projection (interval Ξ))) (pathApp (homogeneousPathMap e S))
    (pathApp (homogeneousPathMap e T)) (endpointSub Ξ false)
  let m := Functor.whiskerLeft
    (projection (interval (total (interval Ξ))) ≫ projection (interval Ξ)).mapElements e
  have hi : Term.map i.hom (left S T C₀) = pathLam (pathApp C₀)
      ((pathApp_zero C₀).trans (pathApp_zero S).symm)
      ((pathApp_one C₀).trans (pathApp_zero T).symm) := by
    apply Term.ext
    intro x
    exact i.inv_hom_id_app_apply x _
  have hj : Term.map j.hom (left (homogeneousPathMap e S) (homogeneousPathMap e T) (homogeneousPathMap e C₀)) =
      pathLam (pathApp (homogeneousPathMap e C₀))
        ((pathApp_zero (homogeneousPathMap e C₀)).trans (pathApp_zero (homogeneousPathMap e S)).symm)
        ((pathApp_one (homogeneousPathMap e C₀)).trans (pathApp_zero (homogeneousPathMap e T)).symm) := by
    apply Term.ext
    intro x
    exact j.inv_hom_id_app_apply x _
  apply Term.map_injective_of_iso j
  have hn := congrArg (fun k => Term.map k (left S T C₀))
    (SelectedPathTransport.map_reindex m (pathApp S) (pathApp T) (endpointSub Ξ false))
  change Term.map j.hom (Term.map (Functor.whiskerLeft (endpointSub Ξ false).mapElements (lineMap e S T)) (left S T C₀)) = _ at hn
  apply hn.trans
  apply Eq.trans _ hj.symm
  have hh := congrArg (Term.map (SelectedPathTransport.map
    (Functor.whiskerLeft (liftSub (interval (total (interval Ξ))) (endpointSub Ξ false)).mapElements m)
    ((pathApp S).reindex (endpointSub Ξ false)) ((pathApp T).reindex (endpointSub Ξ false)))) hi
  apply hh.trans
  apply pathApp_injective
  rfl
variable (C₁ : Term (homogeneousPath A s₁ t₁))
theorem right_map : Term.map (Functor.whiskerLeft (endpointSub Ξ true).mapElements (lineMap e S T))
    (right S T C₁) = right (homogeneousPathMap e S) (homogeneousPathMap e T) (homogeneousPathMap e C₁) := by
  let i := EquivalenceFamilies.homogeneousReindexIso
    (reindex A (projection (interval Ξ))) (pathApp S) (pathApp T) (endpointSub Ξ true)
  let j := EquivalenceFamilies.homogeneousReindexIso
    (reindex B (projection (interval Ξ))) (pathApp (homogeneousPathMap e S))
    (pathApp (homogeneousPathMap e T)) (endpointSub Ξ true)
  let m := Functor.whiskerLeft
    (projection (interval (total (interval Ξ))) ≫ projection (interval Ξ)).mapElements e
  have hi : Term.map i.hom (right S T C₁) = pathLam (pathApp C₁)
      ((pathApp_zero C₁).trans (pathApp_one S).symm)
      ((pathApp_one C₁).trans (pathApp_one T).symm) := by
    apply Term.ext
    intro x
    exact i.inv_hom_id_app_apply x _
  have hj : Term.map j.hom (right (homogeneousPathMap e S) (homogeneousPathMap e T) (homogeneousPathMap e C₁)) =
      pathLam (pathApp (homogeneousPathMap e C₁))
        ((pathApp_zero (homogeneousPathMap e C₁)).trans (pathApp_one (homogeneousPathMap e S)).symm)
        ((pathApp_one (homogeneousPathMap e C₁)).trans (pathApp_one (homogeneousPathMap e T)).symm) := by
    apply Term.ext
    intro x
    exact j.inv_hom_id_app_apply x _
  apply Term.map_injective_of_iso j
  have hn := congrArg (fun k => Term.map k (right S T C₁))
    (SelectedPathTransport.map_reindex m (pathApp S) (pathApp T) (endpointSub Ξ true))
  change Term.map j.hom (Term.map (Functor.whiskerLeft (endpointSub Ξ true).mapElements (lineMap e S T)) (right S T C₁)) = _ at hn
  apply hn.trans
  apply Eq.trans _ hj.symm
  have hh := congrArg (Term.map (SelectedPathTransport.map
    (Functor.whiskerLeft (liftSub (interval (total (interval Ξ))) (endpointSub Ξ true)).mapElements m)
    ((pathApp S).reindex (endpointSub Ξ true)) ((pathApp T).reindex (endpointSub Ξ true)))) hi
  apply hh.trans
  apply pathApp_injective
  rfl
def squareMap : square S T C₀ C₁ ⟶ square
    (homogeneousPathMap e S) (homogeneousPathMap e T)
    (homogeneousPathMap e C₀) (homogeneousPathMap e C₁) where
  app x := TypeCat.ofHom (fun w =>
    let z := (SelectedPathTransport.map (lineMap e S T) (left S T C₀) (right S T C₁)).app x w
    ⟨z.val, fun {y} f =>
      ⟨(z.property f).1.trans (congrArg (fun t => t.val y) (left_map e S T C₀)),
       (z.property f).2.trans (congrArg (fun t => t.val y) (right_map e S T C₁))⟩⟩)
  naturality _ _ _ := rfl
theorem squareMap_body (W : Term (square S T C₀ C₁)) :
    body (Term.map (squareMap e S T C₀ C₁) W) =
      Term.map (Functor.whiskerLeft
        (projection (interval (total (interval Ξ))) ≫ projection (interval Ξ)).mapElements e) (body W) := rfl
end Projection
end SquareKit.Cubical.Presheaf.RebuiltMappedComparison

namespace SquareKit.Cubical.Presheaf.RebuiltMappedComparison
open CategoryTheory
universe u
section AlignedMap
variable {Ξ : Context.{u}} {A B : Family (total (interval Ξ))} (e : A ⟶ B)
    (l : Term (reindex A (endpointSub Ξ false))) (r : Term (reindex A (endpointSub Ξ true)))
    (l' : Term (reindex B (endpointSub Ξ false))) (r' : Term (reindex B (endpointSub Ξ true)))
    (hl : Term.map (Functor.whiskerLeft (endpointSub Ξ false).mapElements e) l = l')
    (hr : Term.map (Functor.whiskerLeft (endpointSub Ξ true).mapElements e) r = r')
def alignedMap : path A l r ⟶ path B l' r' where
  app x := TypeCat.ofHom (fun w =>
    let z := (SelectedPathTransport.map e l r).app x w
    ⟨z.val, fun {y} f =>
      ⟨(z.property f).1.trans (congrArg (fun t => t.val y) hl),
       (z.property f).2.trans (congrArg (fun t => t.val y) hr)⟩⟩)
  naturality _ _ _ := rfl
variable (F : Filling A) (G : Filling B) (hF : F.Lawful) (hG : G.Lawful)
    (he : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Ξ))
      (φ : Cofibration Δ) (b : OpenBox (reindex A p) φ),
      G.fill p φ (b.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) (F.fill p φ b))
include he in
theorem aligned_filling_map {Δ : Context.{u}} (p : total (interval Δ) ⟶ Ξ)
    (φ : Cofibration Δ) (b : OpenBox (reindex (path A l r) p) φ) :
    (pathFilling G hG l' r').fill p φ
      (b.map (Functor.whiskerLeft p.mapElements (alignedMap e l r l' r' hl hr))) =
    Term.map (Functor.whiskerLeft p.mapElements (alignedMap e l r l' r' hl hr))
      ((pathFilling F hF l r).fill p φ b) := by
  cases hl
  cases hr
  exact SelectedPathTransport.filling_map e F hF G hG he l r p φ b
end AlignedMap
end SquareKit.Cubical.Presheaf.RebuiltMappedComparison

namespace SquareKit.Cubical.Presheaf.RebuiltMappedComparison
open CategoryTheory
universe u
section FilledMap
variable {Γ : Context.{u}} {A B : Family (total (interval Γ))} (e : A ⟶ B)
    {s₀ s₁ t₀ t₁ : Term A}
    (S : Term (homogeneousPath A s₀ s₁)) (T : Term (homogeneousPath A t₀ t₁))
    (C₀ : Term (homogeneousPath A s₀ t₀)) (C₁ : Term (homogeneousPath A s₁ t₁))
    (hS : constantCap S s₀) (hT : constantCap T s₀)
    (hC₀ : constantCap C₀ s₀) (hC₁ : constantCap C₁ s₀)
theorem initial_map : Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements
    (squareMap e S T C₀ C₁)) (initial S T C₀ C₁ hS hT hC₀ hC₁) =
    initial (homogeneousPathMap e S) (homogeneousPathMap e T)
      (homogeneousPathMap e C₀) (homogeneousPathMap e C₁)
      (constantCap_map e S hS) (constantCap_map e T hT)
      (constantCap_map e C₀ hC₀) (constantCap_map e C₁ hC₁) := by
  apply Term.ext
  intro x
  apply Subtype.ext
  apply PiElement.ext
  intro y f i
  apply Subtype.ext
  apply PiElement.ext
  intro z g j
  rfl
variable (F : Filling A) (G : Filling B) (hF : F.Lawful) (hG : G.Lawful)
    (he : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Cofibration Δ) (b : OpenBox (reindex A p) φ),
      G.fill p φ (b.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) (F.fill p φ b))
include he in
theorem filled_map :
    filled (homogeneousPathMap e S) (homogeneousPathMap e T)
      (homogeneousPathMap e C₀) (homogeneousPathMap e C₁)
      (constantCap_map e S hS) (constantCap_map e T hT)
      (constantCap_map e C₀ hC₀) (constantCap_map e C₁ hC₁) G hG =
    Term.map (squareMap e S T C₀ C₁) (filled S T C₀ C₁ hS hT hC₀ hC₁ F hF) := by
  let ππ := projection (interval (total (interval (total (interval Γ))))) ≫
    projection (interval (total (interval Γ)))
  let m := Functor.whiskerLeft ππ.mapElements e
  let K := pathFilling (F.reindex ππ) (hF.reindex _) (pathApp S) (pathApp T)
  let L := pathFilling (G.reindex ππ) (hG.reindex _)
    (pathApp (homogeneousPathMap e S)) (pathApp (homogeneousPathMap e T))
  have hK := pathFilling_lawful (F.reindex ππ) (hF.reindex _) (pathApp S) (pathApp T)
  have hL := pathFilling_lawful (G.reindex ππ) (hG.reindex _)
    (pathApp (homogeneousPathMap e S)) (pathApp (homogeneousPathMap e T))
  have hm := aligned_filling_map (lineMap e S T) (left S T C₀) (right S T C₁)
    (left (homogeneousPathMap e S) (homogeneousPathMap e T) (homogeneousPathMap e C₀))
    (right (homogeneousPathMap e S) (homogeneousPathMap e T) (homogeneousPathMap e C₁))
    (left_map e S T C₀) (right_map e S T C₁) K L hK hL
    (fun p φ b => SelectedPathTransport.filling_map m
      (F.reindex ππ) (hF.reindex _) (G.reindex ππ) (hG.reindex _)
      (fun q ψ c => he (q ≫ ππ) ψ c) (pathApp S) (pathApp T) p φ b)
    (𝟙 _) (Cofibration.bot Γ) (OpenBox.empty _ (initial S T C₀ C₁ hS hT hC₀ hC₁))
  have hb : (OpenBox.empty _ (initial S T C₀ C₁ hS hT hC₀ hC₁)).map (squareMap e S T C₀ C₁) =
      OpenBox.empty _ (initial (homogeneousPathMap e S) (homogeneousPathMap e T)
        (homogeneousPathMap e C₀) (homogeneousPathMap e C₁)
        (constantCap_map e S hS) (constantCap_map e T hT)
        (constantCap_map e C₀ hC₀) (constantCap_map e C₁ hC₁)) := by
    apply OpenBox.ext
    · apply PartialSection.ext
      intro x hx
      exact (Bool.false_ne_true hx).elim
    · exact initial_map e S T C₀ C₁ hS hT hC₀ hC₁
  exact (congrArg ((filling (homogeneousPathMap e S) (homogeneousPathMap e T)
    (homogeneousPathMap e C₀) (homogeneousPathMap e C₁) G hG).fill (𝟙 _) (Cofibration.bot Γ)) hb).symm.trans hm
end FilledMap
end SquareKit.Cubical.Presheaf.RebuiltMappedComparison

namespace SquareKit.Cubical.Presheaf.RebuiltMappedComparison
open CategoryTheory
universe u
section SigmaProjection
variable {Γ : Context.{u}} {A : Family (total (interval Γ))} (E : Family (total A))
    {s₀ s₁ t₀ t₁ : Term (sigma A E)}
    (S : Term (homogeneousPath (sigma A E) s₀ s₁))
    (T : Term (homogeneousPath (sigma A E) t₀ t₁))
    (C₀ : Term (homogeneousPath (sigma A E) s₀ t₀))
    (C₁ : Term (homogeneousPath (sigma A E) s₁ t₁))
    (hS : constantCap S s₀) (hT : constantCap T s₀)
    (hC₀ : constantCap C₀ s₀) (hC₁ : constantCap C₁ s₀)
    (F : Filling A) (hF : F.Lawful) (FE : Filling E) (hFE : FE.Lawful)
noncomputable def sigmaTotalBody : Term (sigma
    (reindex A (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ)))))
    (reindex E (liftSub A (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))))))) := body
  (filled S T C₀ C₁ hS hT hC₀ hC₁ (sigmaFilling F hF FE) (sigmaFilling_lawful F hF FE hFE))
noncomputable def sigmaBaseBody := body (filled
  (homogeneousPathMap (PropositionExtension.first E) S)
  (homogeneousPathMap (PropositionExtension.first E) T)
  (homogeneousPathMap (PropositionExtension.first E) C₀)
  (homogeneousPathMap (PropositionExtension.first E) C₁)
  (constantCap_map (PropositionExtension.first E) S hS)
  (constantCap_map (PropositionExtension.first E) T hT)
  (constantCap_map (PropositionExtension.first E) C₀ hC₀)
  (constantCap_map (PropositionExtension.first E) C₁ hC₁) F hF)
theorem sigma_first : sigmaFst (sigmaTotalBody E S T C₀ C₁ hS hT hC₀ hC₁ F hF FE hFE) =
    sigmaBaseBody E S T C₀ C₁ hS hT hC₀ hC₁ F hF := by
  exact (congrArg body (filled_map (PropositionExtension.first E) S T C₀ C₁ hS hT hC₀ hC₁
    (sigmaFilling F hF FE) F (sigmaFilling_lawful F hF FE hFE) hF
    (fun _ _ _ => rfl))).symm
noncomputable def sigmaDependentBody := Term.sigmaSndOver
  (sigmaTotalBody E S T C₀ C₁ hS hT hC₀ hC₁ F hF FE hFE)
  (sigmaBaseBody E S T C₀ C₁ hS hT hC₀ hC₁ F hF)
  (sigma_first E S T C₀ C₁ hS hT hC₀ hC₁ F hF FE hFE).symm
theorem sigma_reconstruct : sigmaIntro
    (sigmaBaseBody E S T C₀ C₁ hS hT hC₀ hC₁ F hF)
    (sigmaDependentBody E S T C₀ C₁ hS hT hC₀ hC₁ F hF FE hFE) =
    sigmaTotalBody E S T C₀ C₁ hS hT hC₀ hC₁ F hF FE hFE :=
  Term.sigmaIntro_sigmaSndOver _ _ _
end SigmaProjection
end SquareKit.Cubical.Presheaf.RebuiltMappedComparison

namespace SquareKit.Cubical.Presheaf.RebuiltMappedComparison
open CategoryTheory
universe u
theorem filled_body_congr {Γ : Context.{u}} {A : Family (total (interval Γ))}
    {s₀ s₁ t₀ t₁ s₀' s₁' t₀' t₁' : Term A}
    (S : Term (homogeneousPath A s₀ s₁)) (T : Term (homogeneousPath A t₀ t₁))
    (C₀ : Term (homogeneousPath A s₀ t₀)) (C₁ : Term (homogeneousPath A s₁ t₁))
    (S' : Term (homogeneousPath A s₀' s₁')) (T' : Term (homogeneousPath A t₀' t₁'))
    (C₀' : Term (homogeneousPath A s₀' t₀')) (C₁' : Term (homogeneousPath A s₁' t₁'))
    (hS : constantCap S s₀) (hT : constantCap T s₀)
    (hC₀ : constantCap C₀ s₀) (hC₁ : constantCap C₁ s₀)
    (hS' : constantCap S' s₀') (hT' : constantCap T' s₀')
    (hC₀' : constantCap C₀' s₀') (hC₁' : constantCap C₁' s₀')
    (F : Filling A) (hF : F.Lawful)
    (eS : pathApp S = pathApp S') (eT : pathApp T = pathApp T')
    (eC₀ : pathApp C₀ = pathApp C₀') (eC₁ : pathApp C₁ = pathApp C₁') :
    body (filled S T C₀ C₁ hS hT hC₀ hC₁ F hF) =
      body (filled S' T' C₀' C₁' hS' hT' hC₀' hC₁' F hF) := by
  have e₀ : s₀ = s₀' := (pathApp_zero S).symm.trans
    ((congrArg (fun t => Term.reindex t (endpointSub _ false)) eS).trans (pathApp_zero S'))
  have e₁ : s₁ = s₁' := (pathApp_one S).symm.trans
    ((congrArg (fun t => Term.reindex t (endpointSub _ true)) eS).trans (pathApp_one S'))
  have e₂ : t₀ = t₀' := (pathApp_zero T).symm.trans
    ((congrArg (fun t => Term.reindex t (endpointSub _ false)) eT).trans (pathApp_zero T'))
  have e₃ : t₁ = t₁' := (pathApp_one T).symm.trans
    ((congrArg (fun t => Term.reindex t (endpointSub _ true)) eT).trans (pathApp_one T'))
  cases e₀
  cases e₁
  cases e₂
  cases e₃
  cases pathApp_injective eS
  cases pathApp_injective eT
  cases pathApp_injective eC₀
  cases pathApp_injective eC₁
  rfl
end SquareKit.Cubical.Presheaf.RebuiltMappedComparison

namespace SquareKit.Cubical.Presheaf.RebuiltMappedComparison
open CategoryTheory
universe u
theorem filled_body_map_congr {Γ : Context.{u}} {A B : Family (total (interval Γ))}
    (e : A ⟶ B)
    {s₀ s₁ t₀ t₁ : Term A} {s₀' s₁' t₀' t₁' : Term B}
    (S : Term (homogeneousPath A s₀ s₁)) (T : Term (homogeneousPath A t₀ t₁))
    (C₀ : Term (homogeneousPath A s₀ t₀)) (C₁ : Term (homogeneousPath A s₁ t₁))
    (S' : Term (homogeneousPath B s₀' s₁')) (T' : Term (homogeneousPath B t₀' t₁'))
    (C₀' : Term (homogeneousPath B s₀' t₀')) (C₁' : Term (homogeneousPath B s₁' t₁'))
    (hS : constantCap S s₀) (hT : constantCap T s₀)
    (hC₀ : constantCap C₀ s₀) (hC₁ : constantCap C₁ s₀)
    (hS' : constantCap S' s₀') (hT' : constantCap T' s₀')
    (hC₀' : constantCap C₀' s₀') (hC₁' : constantCap C₁' s₀')
    (F : Filling A) (G : Filling B) (hF : F.Lawful) (hG : G.Lawful)
    (he : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Cofibration Δ) (b : OpenBox (reindex A p) φ),
      G.fill p φ (b.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) (F.fill p φ b))
    (eS : pathApp S' = Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ)))).mapElements e) (pathApp S))
    (eT : pathApp T' = Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ)))).mapElements e) (pathApp T))
    (eC₀ : pathApp C₀' = Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ)))).mapElements e) (pathApp C₀))
    (eC₁ : pathApp C₁' = Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ)))).mapElements e) (pathApp C₁))
    : body (filled S' T' C₀' C₁' hS' hT' hC₀' hC₁' G hG) =
      Term.map (Functor.whiskerLeft (projection (interval (total (interval (total (interval Γ))))) ≫
        projection (interval (total (interval Γ)))).mapElements e)
        (body (filled S T C₀ C₁ hS hT hC₀ hC₁ F hF)) := by
  have hc := filled_body_congr S' T' C₀' C₁'
    (homogeneousPathMap e S) (homogeneousPathMap e T)
    (homogeneousPathMap e C₀) (homogeneousPathMap e C₁)
    hS' hT' hC₀' hC₁'
    (constantCap_map e S hS) (constantCap_map e T hT)
    (constantCap_map e C₀ hC₀) (constantCap_map e C₁ hC₁) G hG eS eT eC₀ eC₁
  exact hc.trans (congrArg body (filled_map e S T C₀ C₁ hS hT hC₀ hC₁ F G hF hG he))
end SquareKit.Cubical.Presheaf.RebuiltMappedComparison

namespace SquareKit.Cubical.Presheaf.RebuiltMappedComparison
open CategoryTheory
universe u
section MappedFillersSquare
variable {Γ : Context.{u}} {A A' B B' : Family (total (interval Γ))}
    (f : A ⟶ B) (f' : A' ⟶ B') (e : A ⟶ A') (d : B ⟶ B')
    (he : e ≫ f' = f ≫ d)
include he in
theorem map_commute (t : Term A) : Term.map f' (Term.map e t) = Term.map d (Term.map f t) := by
  apply Term.ext
  intro x
  exact congrArg (fun k : A ⟶ B' => k.app x (t.val x)) he
include he in
theorem box_commute (φ : Cofibration Γ) (b : OpenBox A φ) :
    (b.map e).map f' = (b.map f).map d := by
  apply OpenBox.ext
  · apply PartialSection.ext
    intro x hx
    exact congrArg (fun k : A ⟶ B' => k.app x (b.tube.val x hx)) he
  · apply Term.ext
    intro x
    exact congrArg (fun k : A ⟶ B' => k.app ((endpointSub Γ false).mapElements.obj x) (b.base.val x)) he
variable (F : Filling A) (F' : Filling A') (G : Filling B) (G' : Filling B')
    (hF : F.Lawful) (hF' : F'.Lawful) (hG : G.Lawful) (hG' : G'.Lawful)
    (hFE : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Cofibration Δ) (b : OpenBox (reindex A p) φ),
      F'.fill p φ (b.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) (F.fill p φ b))
    (hGD : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Cofibration Δ) (b : OpenBox (reindex B p) φ),
      G'.fill p φ (b.map (Functor.whiskerLeft p.mapElements d)) =
        Term.map (Functor.whiskerLeft p.mapElements d) (G.fill p φ b))
include he hFE hGD in
theorem mappedFillers_body_square (φ : Cofibration Γ) (b : OpenBox A φ) :
    pathApp (RelativeFillingComparison.mappedFillers f' F' G' hF' hG' φ (b.map e)) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ)))).mapElements d)
      (pathApp (RelativeFillingComparison.mappedFillers f F G hF hG φ b)) := by
  unfold RelativeFillingComparison.mappedFillers
  apply RelativeFillingComparison.comparison_body_map_congr d G hG G' hG' hGD
  · exact (congrArg (Term.map f') (hFE (𝟙 _) φ b)).trans (map_commute f f' e d he _)
  · exact (congrArg (G'.fill (𝟙 _) φ) (box_commute f f' e d he φ b)).trans
      (hGD (𝟙 _) φ (b.map f))
end MappedFillersSquare
section FillersMap
variable {Γ : Context.{u}} {A B : Family (total (interval Γ))} (e : A ⟶ B)
    (F₀ F₁ : Filling A) (G₀ G₁ : Filling B)
    (hF₀ : F₀.Lawful) (hF₁ : F₁.Lawful) (hG₀ : G₀.Lawful) (hG₁ : G₁.Lawful)
    (he₀ : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Cofibration Δ) (b : OpenBox (reindex A p) φ),
      G₀.fill p φ (b.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) (F₀.fill p φ b))
    (he₁ : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Cofibration Δ) (b : OpenBox (reindex A p) φ),
      G₁.fill p φ (b.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) (F₁.fill p φ b))
include he₀ he₁ in
theorem fillers_body_map (φ : Cofibration Γ) (b : OpenBox A φ) :
    pathApp (RelativeFillingComparison.fillers G₀ G₁ hG₀ hG₁ (𝟙 _) φ (b.map e)) =
      Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ)))).mapElements e)
        (pathApp (RelativeFillingComparison.fillers F₀ F₁ hF₀ hF₁ (𝟙 _) φ b)) := by
  unfold RelativeFillingComparison.fillers
  apply RelativeFillingComparison.comparison_body_map_congr e F₀ hF₀ G₀ hG₀ he₀
  · exact he₀ (𝟙 _) φ b
  · exact he₁ (𝟙 _) φ b
end FillersMap
end SquareKit.Cubical.Presheaf.RebuiltMappedComparison

namespace SquareKit.Cubical.Presheaf.RebuiltMappedComparison
open CategoryTheory
universe u
section RebuiltSquare
variable {Γ : Context.{u}} {A A' B B' : Family (total (interval Γ))}
    (f : A ⟶ B) (f' : A' ⟶ B') (e : A ⟶ A') (d : B ⟶ B')
    (he : e ≫ f' = f ≫ d)
    (F₀ F₁ : Filling A) (F₀' F₁' : Filling A')
    (G₀ G₁ : Filling B) (G₀' G₁' : Filling B')
    (hF₀ : F₀.Lawful) (hF₁ : F₁.Lawful) (hF₀' : F₀'.Lawful) (hF₁' : F₁'.Lawful)
    (hG₀ : G₀.Lawful) (hG₁ : G₁.Lawful) (hG₀' : G₀'.Lawful) (hG₁' : G₁'.Lawful)
    (hE₀ : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Cofibration Δ) (b : OpenBox (reindex A p) φ),
      F₀'.fill p φ (b.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) (F₀.fill p φ b))
    (hE₁ : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Cofibration Δ) (b : OpenBox (reindex A p) φ),
      F₁'.fill p φ (b.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) (F₁.fill p φ b))
    (hD₀ : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Cofibration Δ) (b : OpenBox (reindex B p) φ),
      G₀'.fill p φ (b.map (Functor.whiskerLeft p.mapElements d)) =
        Term.map (Functor.whiskerLeft p.mapElements d) (G₀.fill p φ b))
    (hD₁ : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Cofibration Δ) (b : OpenBox (reindex B p) φ),
      G₁'.fill p φ (b.map (Functor.whiskerLeft p.mapElements d)) =
        Term.map (Functor.whiskerLeft p.mapElements d) (G₁.fill p φ b))
include he hE₀ hE₁ in
theorem source_body_square (b : OpenBox A (Cofibration.bot Γ)) :
    pathApp (source f' F₀' F₁' hF₀' hF₁' (b.map e)) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ)))).mapElements d)
      (pathApp (source f F₀ F₁ hF₀ hF₁ b)) := by
  have h := congrArg (Term.map (Functor.whiskerLeft
    (projection (interval (total (interval Γ)))).mapElements f'))
    (fillers_body_map e F₀ F₁ F₀' F₁' hF₀ hF₁ hF₀' hF₁' hE₀ hE₁ (Cofibration.bot Γ) b)
  apply h.trans
  apply Term.ext
  intro x
  exact congrArg (fun k : A ⟶ B' => k.app ((projection (interval (total (interval Γ)))).mapElements.obj x)
    ((pathApp (RelativeFillingComparison.fillers F₀ F₁ hF₀ hF₁ (𝟙 _) (Cofibration.bot Γ) b)).val x)) he
include he hD₀ hD₁ in
theorem target_body_square (b : OpenBox A (Cofibration.bot Γ)) :
    pathApp (target f' G₀' G₁' hG₀' hG₁' (b.map e)) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ)))).mapElements d)
      (pathApp (target f G₀ G₁ hG₀ hG₁ b)) := by
  have hb := congrArg (fun box => pathApp (RelativeFillingComparison.fillers G₀' G₁' hG₀' hG₁'
    (𝟙 _) (Cofibration.bot Γ) box)) (box_commute f f' e d he (Cofibration.bot Γ) b)
  exact hb.trans (fillers_body_map d G₀ G₁ G₀' G₁' hG₀ hG₁ hG₀' hG₁' hD₀ hD₁ (Cofibration.bot Γ) (b.map f))
include he hE₀ hE₁ hD₀ hD₁ in
theorem rebuilt_body_square (b : OpenBox A (Cofibration.bot Γ)) :
    body (rebuilt f' F₀' F₁' G₀' G₁' hF₀' hF₁' hG₀' hG₁' (b.map e)) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval (total (interval Γ))))) ≫
        projection (interval (total (interval Γ)))).mapElements d)
      (body (rebuilt f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ b)) := by
  unfold rebuilt
  apply filled_body_map_congr d
  · exact hD₀
  · exact source_body_square f f' e d he F₀ F₁ F₀' F₁' hF₀ hF₁ hF₀' hF₁' hE₀ hE₁ b
  · exact target_body_square f f' e d he G₀ G₁ G₀' G₁' hG₀ hG₁ hG₀' hG₁' hD₀ hD₁ b
  · exact mappedFillers_body_square f f' e d he F₀ F₀' G₀ G₀' hF₀ hF₀' hG₀ hG₀' hE₀ hD₀ (Cofibration.bot Γ) b
  · exact mappedFillers_body_square f f' e d he F₁ F₁' G₁ G₁' hF₁ hF₁' hG₁ hG₁' hE₁ hD₁ (Cofibration.bot Γ) b
end RebuiltSquare
end SquareKit.Cubical.Presheaf.RebuiltMappedComparison

namespace SquareKit.Cubical.Presheaf.RebuiltMappedComparison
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
theorem nativeRebuilt_first :
    body (nativeRebuilt f FA₀ FA₁ FB₀ FB₁ hFA₀ hFA₁ hFB₀ hFB₁
      (homogeneousPathMap (PropositionExtension.first E) p)
      (homogeneousPathMap (PropositionExtension.first E) q)) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval (total (interval Γ))))) ≫
        projection (interval (total (interval Γ)))).mapElements
      (NativeConcat.mapLine (a := Term.map (DependentMappedPasting.totalMap E D f m) a)
        (PropositionExtension.first D) (homogeneousPathMap (DependentMappedPasting.totalMap E D f m) q)))
      (body (nativeRebuilt (DependentMappedPasting.totalMap E D f m)
        (sigmaFilling FA₀ hFA₀ FE₀) (sigmaFilling FA₁ hFA₁ FE₁)
        (sigmaFilling FB₀ hFB₀ FD₀) (sigmaFilling FB₁ hFB₁ FD₁)
        (sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀) (sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁)
        (sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀) (sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁) p q)) := by
  let Φ := DependentMappedPasting.totalMap E D f m
  let e := NativeConcat.mapLine (a := a) (PropositionExtension.first E) q
  let d := NativeConcat.mapLine (a := Term.map Φ a) (PropositionExtension.first D) (homogeneousPathMap Φ q)
  let f₀ := NativeConcat.mapLine (a := a) Φ q
  let f₁ := NativeConcat.mapLine (a := Term.map (PropositionExtension.first E) a) f
    (homogeneousPathMap (PropositionExtension.first E) q)
  have he : e ≫ f₁ = f₀ ≫ d := by
    ext x : 2
    rfl
  let Q := OpenBox.empty (NativeConcat.line (a := a) q) (Term.map (NativeConcat.startIso q).inv p)
  have hb : Q.map e = OpenBox.empty _
      (Term.map (NativeConcat.startIso (homogeneousPathMap (PropositionExtension.first E) q)).inv
        (homogeneousPathMap (PropositionExtension.first E) p)) := by
    apply OpenBox.ext
    · apply PartialSection.ext
      intro x hx
      exact (Bool.false_ne_true hx).elim
    · exact NativeConcat.initial_map (PropositionExtension.first E) p q
  have h := rebuilt_body_square f₀ f₁ e d he
    (NativeConcat.filling q (sigmaFilling FA₀ hFA₀ FE₀) (sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀))
    (NativeConcat.filling q (sigmaFilling FA₁ hFA₁ FE₁) (sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁))
    (NativeConcat.filling (homogeneousPathMap (PropositionExtension.first E) q) FA₀ hFA₀)
    (NativeConcat.filling (homogeneousPathMap (PropositionExtension.first E) q) FA₁ hFA₁)
    (NativeConcat.filling (homogeneousPathMap Φ q) (sigmaFilling FB₀ hFB₀ FD₀) (sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀))
    (NativeConcat.filling (homogeneousPathMap Φ q) (sigmaFilling FB₁ hFB₁ FD₁) (sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁))
    (NativeConcat.filling (homogeneousPathMap f (homogeneousPathMap (PropositionExtension.first E) q)) FB₀ hFB₀)
    (NativeConcat.filling (homogeneousPathMap f (homogeneousPathMap (PropositionExtension.first E) q)) FB₁ hFB₁)
    (pathFilling_lawful _ ((sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀).reindex _) _ _)
    (pathFilling_lawful _ ((sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁).reindex _) _ _)
    (pathFilling_lawful _ (hFA₀.reindex _) _ _) (pathFilling_lawful _ (hFA₁.reindex _) _ _)
    (pathFilling_lawful _ ((sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀).reindex _) _ _)
    (pathFilling_lawful _ ((sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁).reindex _) _ _)
    (pathFilling_lawful _ (hFB₀.reindex _) _ _) (pathFilling_lawful _ (hFB₁.reindex _) _ _)
    (NativeConcat.mapLine_filling (PropositionExtension.first E) _ _ FA₀ hFA₀ (fun _ _ _ => rfl) q)
    (NativeConcat.mapLine_filling (PropositionExtension.first E) _ _ FA₁ hFA₁ (fun _ _ _ => rfl) q)
    (NativeConcat.mapLine_filling (PropositionExtension.first D) _ _ FB₀ hFB₀ (fun _ _ _ => rfl) (homogeneousPathMap Φ q))
    (NativeConcat.mapLine_filling (PropositionExtension.first D) _ _ FB₁ hFB₁ (fun _ _ _ => rfl) (homogeneousPathMap Φ q)) Q
  rw [hb] at h
  exact h
theorem nativeBody_first :
    nativeBody f FA₀ FA₁ FB₀ FB₁ hFA₀ hFA₁ hFB₀ hFB₁
      (homogeneousPathMap (PropositionExtension.first E) p)
      (homogeneousPathMap (PropositionExtension.first E) q) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval (total (interval (total (interval Γ))))))) ≫
        projection (interval (total (interval (total (interval Γ))))) ≫
        projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements
      (PropositionExtension.first D))
      (nativeBody (DependentMappedPasting.totalMap E D f m)
        (sigmaFilling FA₀ hFA₀ FE₀) (sigmaFilling FA₁ hFA₁ FE₁)
        (sigmaFilling FB₀ hFB₀ FD₀) (sigmaFilling FB₁ hFB₁ FD₁)
        (sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀) (sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁)
        (sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀) (sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁) p q) := by
  have h := nativeRebuilt_first E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁
    hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q
  exact congrArg (fun t => pathApp (Term.map (pathReindexIso
    (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    ((Term.map f (Term.map (PropositionExtension.first E) a)).reindex (projection (interval Γ)))
    (pathApp (homogeneousPathMap f (homogeneousPathMap (PropositionExtension.first E) q)))
    (projection (interval (total (interval (total (interval Γ))))) ≫
      projection (interval (total (interval Γ))))).hom t)) h
end SquareKit.Cubical.Presheaf.RebuiltMappedComparison

namespace SquareKit.Cubical.Presheaf.RebuiltMappedComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F₀ F₁ : Filling A) (G₀ G₁ : Filling B)
    (hF₀ : F₀.Lawful) (hF₁ : F₁.Lawful) (hG₀ : G₀.Lawful) (hG₁ : G₁.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
noncomputable def nativeTopBody := Term.reindex (nativeBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
  (liftSub (interval (total (interval (total (interval (total (interval Γ)))))))
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))))
theorem nativeTopBody_zero : Term.reindex (nativeTopBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ false))) =
    RelativeComparison.squareBody (NativeConcat.mappedConcat f F₀ hF₀ G₀ hG₀ p q) :=
  (congrArg (fun t => Term.reindex t
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))))
    (nativeBody_zero f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)).trans (NativeConcat.comparisonCube_top f F₀ hF₀ G₀ hG₀ p q)
theorem nativeTopBody_one : Term.reindex (nativeTopBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))) =
    RelativeComparison.squareBody (NativeConcat.mappedConcat f F₁ hF₁ G₁ hG₁ p q) :=
  (congrArg (fun t => Term.reindex t
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))))
    (nativeBody_one f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)).trans (NativeConcat.comparisonCube_top f F₁ hF₁ G₁ hG₁ p q)
end SquareKit.Cubical.Presheaf.RebuiltMappedComparison

namespace SquareKit.Cubical.Presheaf.RebuiltMappedComparison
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
theorem nativeTopBody_first :
    nativeTopBody f FA₀ FA₁ FB₀ FB₁ hFA₀ hFA₁ hFB₀ hFB₁
      (homogeneousPathMap (PropositionExtension.first E) p)
      (homogeneousPathMap (PropositionExtension.first E) q) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval (total (interval Γ))))) ≫
        projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements
      (PropositionExtension.first D))
      (nativeTopBody (DependentMappedPasting.totalMap E D f m)
        (sigmaFilling FA₀ hFA₀ FE₀) (sigmaFilling FA₁ hFA₁ FE₁)
        (sigmaFilling FB₀ hFB₀ FD₀) (sigmaFilling FB₁ hFB₁ FD₁)
        (sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀) (sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁)
        (sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀) (sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁) p q) :=
  congrArg (fun t => Term.reindex t
    (liftSub (interval (total (interval (total (interval (total (interval Γ)))))))
      (liftSub (interval (total (interval (total (interval Γ)))))
        (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))))
    (nativeBody_first E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁
      hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q)
end SquareKit.Cubical.Presheaf.RebuiltMappedComparison

namespace SquareKit.Cubical.Presheaf.RebuiltMappedComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F₀ F₁ : Filling A) (G₀ G₁ : Filling B)
    (hF₀ : F₀.Lawful) (hF₁ : F₁.Lawful) (hG₀ : G₀.Lawful) (hG₁ : G₁.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
theorem nativeBody_left : Term.reindex (nativeBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (endpointSub (total (interval (total (interval (total (interval Γ)))))) false) =
    Term.reindex (Term.map f a)
      (projection (interval (total (interval (total (interval Γ))))) ≫
        projection (interval (total (interval Γ))) ≫ projection (interval Γ)) := pathApp_zero _
theorem nativeBody_right : Term.reindex (nativeBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (endpointSub (total (interval (total (interval (total (interval Γ)))))) true) =
    Term.reindex (pathApp (homogeneousPathMap f q))
      (projection (interval (total (interval (total (interval Γ))))) ≫
        projection (interval (total (interval Γ)))) := pathApp_one _
theorem nativeTopBody_left : Term.reindex (nativeTopBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (endpointSub (total (interval (total (interval Γ)))) false) =
    Term.reindex (Term.map f a) (projection (interval (total (interval Γ))) ≫ projection (interval Γ)) :=
  congrArg (fun t => Term.reindex t
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))))
    (nativeBody_left f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
theorem nativeTopBody_right : Term.reindex (nativeTopBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (endpointSub (total (interval (total (interval Γ)))) true) =
    Term.reindex (Term.map f c) (projection (interval (total (interval Γ))) ≫ projection (interval Γ)) :=
  (congrArg (fun t => Term.reindex t
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))))
    (nativeBody_right f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)).trans
    (congrArg (fun t => Term.reindex t (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
      (pathApp_one (homogeneousPathMap f q)))
noncomputable def nativeSourceCell := source (NativeConcat.mapLine (a := a) f q)
  (NativeConcat.filling q F₀ hF₀) (NativeConcat.filling q F₁ hF₁)
  (pathFilling_lawful _ (hF₀.reindex _) _ _) (pathFilling_lawful _ (hF₁.reindex _) _ _)
  (OpenBox.empty _ (Term.map (NativeConcat.startIso q).inv p))
noncomputable def nativeTargetCell := target (NativeConcat.mapLine (a := a) f q)
  (NativeConcat.filling (homogeneousPathMap f q) G₀ hG₀)
  (NativeConcat.filling (homogeneousPathMap f q) G₁ hG₁)
  (pathFilling_lawful _ (hG₀.reindex _) _ _) (pathFilling_lawful _ (hG₁.reindex _) _ _)
  (OpenBox.empty _ (Term.map (NativeConcat.startIso q).inv p))
noncomputable def nativeSourceCube := pathApp (Term.map (pathReindexIso
    (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    ((Term.map f a).reindex (projection (interval Γ))) (pathApp (homogeneousPathMap f q))
    (projection (interval (total (interval Γ))))).hom
    (pathApp (nativeSourceCell f F₀ F₁ hF₀ hF₁ p q)))
theorem nativeBody_source : Term.reindex (nativeBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (liftSub (interval (total (interval (total (interval (total (interval Γ)))))))
      (endpointSub (total (interval (total (interval Γ)))) false)) =
    nativeSourceCube f F₀ F₁ hF₀ hF₁ p q := by
  have h := body_source (nativeRebuilt f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
  exact congrArg (fun t => pathApp (Term.map (pathReindexIso
    (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    ((Term.map f a).reindex (projection (interval Γ))) (pathApp (homogeneousPathMap f q))
    (projection (interval (total (interval Γ))))).hom t)) h
noncomputable def nativeSourceTopBody := Term.reindex (nativeSourceCube f F₀ F₁ hF₀ hF₁ p q)
  (liftSub (interval (total (interval (total (interval Γ)))))
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
theorem nativeTopBody_source : Term.reindex (nativeTopBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (liftSub (interval (total (interval (total (interval Γ)))))
      (endpointSub (total (interval Γ)) false)) =
    nativeSourceTopBody f F₀ F₁ hF₀ hF₁ p q :=
  congrArg (fun t => Term.reindex t
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))))
    (nativeBody_source f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
noncomputable def nativeTargetCube := pathApp (Term.map (pathReindexIso
    (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    ((Term.map f a).reindex (projection (interval Γ))) (pathApp (homogeneousPathMap f q))
    (projection (interval (total (interval Γ))))).hom
    (pathApp (nativeTargetCell f G₀ G₁ hG₀ hG₁ p q)))
theorem nativeBody_target : Term.reindex (nativeBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (liftSub (interval (total (interval (total (interval (total (interval Γ)))))))
      (endpointSub (total (interval (total (interval Γ)))) true)) =
    nativeTargetCube f G₀ G₁ hG₀ hG₁ p q := by
  have h := body_target (nativeRebuilt f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
  exact congrArg (fun t => pathApp (Term.map (pathReindexIso
    (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    ((Term.map f a).reindex (projection (interval Γ))) (pathApp (homogeneousPathMap f q))
    (projection (interval (total (interval Γ))))).hom t)) h
noncomputable def nativeTargetTopBody := Term.reindex (nativeTargetCube f G₀ G₁ hG₀ hG₁ p q)
  (liftSub (interval (total (interval (total (interval Γ)))))
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
theorem nativeTopBody_target : Term.reindex (nativeTopBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (liftSub (interval (total (interval (total (interval Γ)))))
      (endpointSub (total (interval Γ)) true)) =
    nativeTargetTopBody f G₀ G₁ hG₀ hG₁ p q :=
  congrArg (fun t => Term.reindex t
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))))
    (nativeBody_target f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
end SquareKit.Cubical.Presheaf.RebuiltMappedComparison
