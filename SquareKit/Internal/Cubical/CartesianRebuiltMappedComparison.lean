import SquareKit.Internal.Cubical.CartesianDependentMappedPasting

/-! Comparisons of mapped composition with independently rebuilt source and target fillings.
The construction retains the changing boundary paths and its selected base comparison. -/
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.Cartesian.RebuiltMappedComparison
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
    Term.reindex (body W) (endpointSub (total (interval Ξ)) false) = pathApp S :=
  pathApp_zero (pathApp W)
theorem body_target (W : Term (square S T C₀ C₁)) :
    Term.reindex (body W) (endpointSub (total (interval Ξ)) true) = pathApp T :=
  pathApp_one (pathApp W)
theorem body_zero (W : Term (square S T C₀ C₁)) :
    Term.reindex (body W) (liftSub (interval (total (interval Ξ))) (endpointSub Ξ false)) = pathApp C₀ := by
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
    Term.reindex (body W) (liftSub (interval (total (interval Ξ))) (endpointSub Ξ true)) = pathApp C₁ := by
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
def empty {Γ : Context.{u}} (A : Family (total (interval Γ))) (ρ : Term (interval Γ))
    (a : Term (reindex A (graph ρ))) : OpenBox A (Subcontext.bot (Γ := Γ)) ρ where
  tube := { val := fun _ h => h.elim, natural := fun _ h => h.elim }
  base := a
  boundary _ h := h.elim
section Cap
variable {Γ : Context.{u}} {ρ : Term (interval Γ)} {A : Family (total (interval Γ))}
    {s₀ s₁ t₀ t₁ : Term A}
    (S : Term (homogeneousPath A s₀ s₁))
    (T : Term (homogeneousPath A t₀ t₁))
    (C₀ : Term (homogeneousPath A s₀ t₀))
    (C₁ : Term (homogeneousPath A s₁ t₁))
def constantCap {a b : Term A} (H : Term (homogeneousPath A a b)) (v : Term A) : Prop :=
  ∀ (x : Γ.Elements) {y : (total (interval Γ)).Elements}
    (f : (graph ρ).mapElements.obj x ⟶ y)
    (r : (interval (total (interval Γ))).obj y), (H.val _).val.val f r = v.val y
theorem constantCap_value {a b : Term A} {H : Term (homogeneousPath A a b)}
    {v : Term A} (h : constantCap (ρ := ρ) H v) (x : Γ.Elements)
    {y : (total (interval Γ)).Elements}
    (f : (graph ρ).mapElements.obj x ⟶ y)
    (r : (interval (total (interval Γ))).obj y) :
    (H.val y).val.val (𝟙 y) r = v.val y := by
  have e := congrArg (fun q => q.val.val (𝟙 y) r) (H.property f)
  change (H.val _).val.val (f ≫ 𝟙 y) r = _ at e
  simpa only [Category.comp_id] using e.symm.trans (h x (f ≫ 𝟙 y) r)
theorem constantCap_restrict {a b : Term A} {H : Term (homogeneousPath A a b)}
    {v : Term A} (h : constantCap (ρ := ρ) H v) (x : Γ.Elements)
    {y z : (total (interval Γ)).Elements}
    (f : (graph ρ).mapElements.obj x ⟶ y) (g : y ⟶ z)
    (r : (interval (total (interval Γ))).obj z) :
    (H.val y).val.val g r = v.val z := by
  exact (congrArg (fun q => q.val.val g r) (H.property f)).symm.trans (h x (f ≫ g) r)
variable (hS : constantCap (ρ := ρ) S s₀) (hT : constantCap (ρ := ρ) T s₀)
    (hC₀ : constantCap (ρ := ρ) C₀ s₀) (hC₁ : constantCap (ρ := ρ) C₁ s₀)
def initial : Term (reindex (square S T C₀ C₁) (graph ρ)) where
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
  (filling S T C₀ C₁ F hF).fill (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ
    (empty _ ρ (initial S T C₀ C₁ hS hT hC₀ hC₁))
theorem filled_cap (F : Filling A) (hF : F.Lawful) :
    Term.reindex (filled S T C₀ C₁ hS hT hC₀ hC₁ F hF) (graph ρ) =
      initial S T C₀ C₁ hS hT hC₀ hC₁ :=
  ((filling_lawful S T C₀ C₁ F hF).fills (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ
    (empty _ ρ (initial S T C₀ C₁ hS hT hC₀ hC₁))).1
end Cap
section ComparisonCaps
variable {Γ : Context.{u}} {ρ : Term (interval Γ)} {A B : Family (total (interval Γ))}
theorem comparison_cap (s t : Term A) (h : Term.reindex s (graph ρ) = Term.reindex t (graph ρ))
    (F : Filling A) (hF : F.Lawful) :
    constantCap (ρ := ρ) (RelativeFillingComparison.comparison (Subcontext.bot (Γ := Γ)) s t
      (fun _ hx => hx.elim) ρ h F hF) s := by
  intro x y f r
  exact congrArg (fun q => (q.val x).val.val f r)
    (RelativeFillingComparison.comparison_initial (Subcontext.bot (Γ := Γ)) s t _ ρ h F hF)
theorem fillers_cap (F G : Filling A) (hF : F.Lawful) (hG : G.Lawful)
    (b : OpenBox A (Subcontext.bot (Γ := Γ)) ρ) :
    constantCap (ρ := ρ) (RelativeFillingComparison.fillers F G hF hG (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ b)
      (F.fill (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ b) := by
  unfold RelativeFillingComparison.fillers
  exact comparison_cap _ _ _ _ _
theorem mapped_cap (f : A ⟶ B) (F : Filling A) (G : Filling B)
    (hF : F.Lawful) (hG : G.Lawful) (b : OpenBox A (Subcontext.bot (Γ := Γ)) ρ) :
    constantCap (ρ := ρ) (RelativeFillingComparison.mappedFillers f F G hF hG (Subcontext.bot (Γ := Γ)) ρ b)
      (Term.map f (F.fill (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ b)) := by
  unfold RelativeFillingComparison.mappedFillers
  exact comparison_cap _ _ _ _ _
theorem constantCap_map (f : A ⟶ B) {a b v : Term A}
    (H : Term (homogeneousPath A a b)) (h : constantCap (ρ := ρ) H v) :
    constantCap (ρ := ρ) (homogeneousPathMap f H) (Term.map f v) := by
  intro x y g r
  exact congrArg (f.app y) (constantCap_value h x g r)
theorem constantCap_change {a b v w : Term A} {H : Term (homogeneousPath A a b)}
    (h : constantCap (ρ := ρ) H v) (e : Term.reindex v (graph ρ) = Term.reindex w (graph ρ)) :
    constantCap (ρ := ρ) H w := by
  intro x y f r
  exact (h x f r).trans ((v.property f).symm.trans
    ((congrArg (A.map f) (congrArg (fun q => q.val x) e)).trans (w.property f)))
end ComparisonCaps
section ActualFillers
variable {Γ : Context.{u}} {ρ : Term (interval Γ)} {A B : Family (total (interval Γ))}
    (f : A ⟶ B) (F₀ F₁ : Filling A) (G₀ G₁ : Filling B)
    (hF₀ : F₀.Lawful) (hF₁ : F₁.Lawful) (hG₀ : G₀.Lawful) (hG₁ : G₁.Lawful)
    (b : OpenBox A (Subcontext.bot (Γ := Γ)) ρ)
noncomputable def source := homogeneousPathMap f
  (RelativeFillingComparison.fillers F₀ F₁ hF₀ hF₁ (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ b)
noncomputable def target :=
  RelativeFillingComparison.fillers G₀ G₁ hG₀ hG₁ (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ (b.map f)
noncomputable def rebuilt : Term (square
    (source f F₀ F₁ hF₀ hF₁ b) (target f G₀ G₁ hG₀ hG₁ b)
    (RelativeFillingComparison.mappedFillers f F₀ G₀ hF₀ hG₀ (Subcontext.bot (Γ := Γ)) ρ b)
    (RelativeFillingComparison.mappedFillers f F₁ G₁ hF₁ hG₁ (Subcontext.bot (Γ := Γ)) ρ b)) := by
  let S := source f F₀ F₁ hF₀ hF₁ b
  let T := target f G₀ G₁ hG₀ hG₁ b
  let C₀ := RelativeFillingComparison.mappedFillers f F₀ G₀ hF₀ hG₀ (Subcontext.bot (Γ := Γ)) ρ b
  let C₁ := RelativeFillingComparison.mappedFillers f F₁ G₁ hF₁ hG₁ (Subcontext.bot (Γ := Γ)) ρ b
  have hS := constantCap_map f _ (fillers_cap F₀ F₁ hF₀ hF₁ b)
  have hT := constantCap_change (w := Term.map f (F₀.fill (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ b)) (fillers_cap G₀ G₁ hG₀ hG₁ (b.map f))
    ((hG₀.fills (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ (b.map f)).1.trans
      (congrArg (Term.map (Functor.whiskerLeft (graph ρ).mapElements f))
        (hF₀.fills (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ b).1).symm)
  have hC₀ := mapped_cap f F₀ G₀ hF₀ hG₀ b
  have hC₁ := constantCap_change (w := Term.map f (F₀.fill (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ b)) (mapped_cap f F₁ G₁ hF₁ hG₁ b)
    (congrArg (Term.map (Functor.whiskerLeft (graph ρ).mapElements f))
      ((hF₁.fills (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ b).1.trans
        (hF₀.fills (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ b).1.symm))
  exact filled S T C₀ C₁ hS hT hC₀ hC₁ G₀ hG₀
end ActualFillers
section SelectedCartesian
variable {Γ : Context.{u}} {A : Family (total (interval Γ))}
    (l r : Term A) (ε : Bool)
    (b : Term (reindex A (endpointSub Γ ε)))
    (hl : Term.reindex l (endpointSub Γ ε) = b)
    (hr : Term.reindex r (endpointSub Γ ε) = b)
    (F : Filling A) (hF : F.Lawful)
noncomputable def selectedBody := Term.reindex
  (DependentLineEndpoint.filling l r ε b hl hr F) (swapIntervals Γ)
include hF in
theorem selectedBody_zero : Term.reindex (selectedBody l r ε b hl hr F)
    (endpointSub (total (interval Γ)) false) = l := by
  apply Term.ext
  intro x
  let z := (swapIntervals Γ).mapElements.obj
    ((endpointSub (total (interval Γ)) false).mapElements.obj x)
  exact ((hF.fills _ _ _ (DependentLineEndpoint.box l r ε b hl hr)).2 z (Or.inl rfl)).trans
    (DependentLineEndpoint.tube_left l r z rfl)
include hF in
theorem selectedBody_one : Term.reindex (selectedBody l r ε b hl hr F)
    (endpointSub (total (interval Γ)) true) = r := by
  apply Term.ext
  intro x
  let z := (swapIntervals Γ).mapElements.obj
    ((endpointSub (total (interval Γ)) true).mapElements.obj x)
  exact ((hF.fills _ _ _ (DependentLineEndpoint.box l r ε b hl hr)).2 z (Or.inr rfl)).trans
    (DependentLineEndpoint.tube_right l r z rfl)
noncomputable def selected : Term (homogeneousPath A l r) :=
  pathLam (selectedBody l r ε b hl hr F)
    (selectedBody_zero l r ε b hl hr F hF) (selectedBody_one l r ε b hl hr F hF)
theorem selected_cap : constantCap (ρ := endpoint Γ ε) (selected l r ε b hl hr F hF) l := by
  intro x y f t
  obtain ⟨⟨y', f'⟩, hf⟩ := (substitutionArrowEquiv (endpointSub Γ ε) x).surjective ⟨y, f⟩
  change (⟨(endpointSub Γ ε).mapElements.obj y', (endpointSub Γ ε).mapElements.map f'⟩ : Σ y, _ ⟶ y) = ⟨y, f⟩ at hf
  cases hf
  exact (congrArg (fun q => q.val (extendObj (interval Γ) y' t))
    (hF.fills _ _ _ (DependentLineEndpoint.box l r ε b hl hr)).1).trans
      (congrArg (fun q => q.val y') hl).symm
theorem selected_top : homogeneousReindex (selected l r ε b hl hr F hF)
    (endpointSub Γ (!ε)) = DependentLineEndpoint.comparison l r ε b hl hr F hF := by
  apply pathApp_injective
  rfl
theorem selected_cap_independent (b' : Term (reindex A (endpointSub Γ ε)))
    (hl' : Term.reindex l (endpointSub Γ ε) = b')
    (hr' : Term.reindex r (endpointSub Γ ε) = b') :
    selected l r ε b hl hr F hF = selected l r ε b' hl' hr' F hF := by
  have e := hl.symm.trans hl'
  cases e
  rfl
end SelectedCartesian
section RebuiltSelectedCartesian
variable {Γ : Context.{u}} {A B : Family (total (interval Γ))}
    (f : A ⟶ B) (s₀ s₁ : Term A) (t₀ t₁ : Term B) (ε : Bool)
    (b : Term (reindex A (endpointSub Γ ε)))
    (hs₀ : Term.reindex s₀ (endpointSub Γ ε) = b)
    (hs₁ : Term.reindex s₁ (endpointSub Γ ε) = b)
    (ht₀ : Term.reindex t₀ (endpointSub Γ ε) =
      Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f) b)
    (ht₁ : Term.reindex t₁ (endpointSub Γ ε) =
      Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f) b)
    (F : Filling A) (G G₀ G₁ : Filling B)
    (hF : F.Lawful) (hG : G.Lawful) (hG₀ : G₀.Lawful) (hG₁ : G₁.Lawful)
noncomputable def rebuiltSelected : Term (square
    (homogeneousPathMap f (selected s₀ s₁ ε b hs₀ hs₁ F hF))
    (selected t₀ t₁ ε (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f) b) ht₀ ht₁ G hG)
    (selected (Term.map f s₀) t₀ ε (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f) b)
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f)) hs₀) ht₀ G₀ hG₀)
    (selected (Term.map f s₁) t₁ ε (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f) b)
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f)) hs₁) ht₁ G₁ hG₁)) := by
  let b' := Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f) b
  have hs₀' : Term.reindex (Term.map f s₀) (endpointSub Γ ε) = b' :=
    congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f)) hs₀
  have hs₁' : Term.reindex (Term.map f s₁) (endpointSub Γ ε) = b' :=
    congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f)) hs₁
  let S := homogeneousPathMap f (selected s₀ s₁ ε b hs₀ hs₁ F hF)
  let T := selected t₀ t₁ ε b' ht₀ ht₁ G hG
  let C₀ := selected (Term.map f s₀) t₀ ε b' hs₀' ht₀ G₀ hG₀
  let C₁ := selected (Term.map f s₁) t₁ ε b' hs₁' ht₁ G₁ hG₁
  have hS := constantCap_map f _ (selected_cap s₀ s₁ ε b hs₀ hs₁ F hF)
  have hT := constantCap_change (w := Term.map f s₀)
    (selected_cap t₀ t₁ ε b' ht₀ ht₁ G hG) (ht₀.trans hs₀'.symm)
  have hC₀ := selected_cap (Term.map f s₀) t₀ ε b' hs₀' ht₀ G₀ hG₀
  have hC₁ := constantCap_change (w := Term.map f s₀)
    (selected_cap (Term.map f s₁) t₁ ε b' hs₁' ht₁ G₁ hG₁) (hs₁'.trans hs₀'.symm)
  exact filled S T C₀ C₁ hS hT hC₀ hC₁ G hG
end RebuiltSelectedCartesian

section NativeIdentityConsumer
variable {Γ : Context.{u}} {A : Family Γ}
    (F₀ F₁ G₀ G₁ : Filling A)
    (hF₀ : F₀.Lawful) (hF₁ : F₁.Lawful) (hG₀ : G₀.Lawful) (hG₁ : G₁.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
noncomputable def nativeIdentity :=
  let l := Term.reindex a (projection (interval Γ))
  let r := pathApp q
  let hb := (pathApp_one p).trans (pathApp_zero q).symm
  let zs₀ := NativeSquare.fill F₀ false l r (pathApp p) (pathApp_zero p) hb
  let hls₀ := NativeSquare.fill_left F₀ hF₀ false l r (pathApp p) (pathApp_zero p) hb
  let hrs₀ := NativeSquare.fill_right F₀ hF₀ false l r (pathApp p) (pathApp_zero p) hb
  let hcs₀ := NativeSquare.fill_source F₀ hF₀ false l r (pathApp p) (pathApp_zero p) hb
  let s₀ := SquareOutputComparison.line l r zs₀ hls₀ hrs₀
  let zs₁ := NativeSquare.fill F₁ false l r (pathApp p) (pathApp_zero p) hb
  let hls₁ := NativeSquare.fill_left F₁ hF₁ false l r (pathApp p) (pathApp_zero p) hb
  let hrs₁ := NativeSquare.fill_right F₁ hF₁ false l r (pathApp p) (pathApp_zero p) hb
  let hcs₁ := NativeSquare.fill_source F₁ hF₁ false l r (pathApp p) (pathApp_zero p) hb
  let s₁ := SquareOutputComparison.line l r zs₁ hls₁ hrs₁
  let zt₀ := NativeSquare.fill G₀ false l r (pathApp p) (pathApp_zero p) hb
  let hlt₀ := NativeSquare.fill_left G₀ hG₀ false l r (pathApp p) (pathApp_zero p) hb
  let hrt₀ := NativeSquare.fill_right G₀ hG₀ false l r (pathApp p) (pathApp_zero p) hb
  let hct₀ := NativeSquare.fill_source G₀ hG₀ false l r (pathApp p) (pathApp_zero p) hb
  let t₀ := SquareOutputComparison.line l r zt₀ hlt₀ hrt₀
  let zt₁ := NativeSquare.fill G₁ false l r (pathApp p) (pathApp_zero p) hb
  let hlt₁ := NativeSquare.fill_left G₁ hG₁ false l r (pathApp p) (pathApp_zero p) hb
  let hrt₁ := NativeSquare.fill_right G₁ hG₁ false l r (pathApp p) (pathApp_zero p) hb
  let hct₁ := NativeSquare.fill_source G₁ hG₁ false l r (pathApp p) (pathApp_zero p) hb
  let t₁ := SquareOutputComparison.line l r zt₁ hlt₁ hrt₁
  let hs₁ := SquareOutputComparison.source_eq l r zs₁ hls₁ hrs₁ zs₀ hls₀ hrs₀ false (hcs₁.trans hcs₀.symm)
  let ht₀ := SquareOutputComparison.source_eq l r zt₀ hlt₀ hrt₀ zs₀ hls₀ hrs₀ false (hct₀.trans hcs₀.symm)
  let ht₁ := SquareOutputComparison.source_eq l r zt₁ hlt₁ hrt₁ zs₀ hls₀ hrs₀ false (hct₁.trans hcs₀.symm)
  let K₀ := pathFilling (G₀.reindex (NativeSquare.squareBase Γ)) (hG₀.reindex _) l r
  let K₁ := pathFilling (G₁.reindex (NativeSquare.squareBase Γ)) (hG₁.reindex _) l r
  let J := pathFilling (F₁.reindex (NativeSquare.squareBase Γ)) (hF₁.reindex _) l r
  rebuiltSelected (𝟙 _) s₀ s₁ t₀ t₁ false (Term.reindex s₀ (endpointSub Γ false))
    rfl hs₁ ht₀ ht₁ J K₁ K₀ K₁
    (pathFilling_lawful _ (hF₁.reindex _) _ _)
    (pathFilling_lawful _ (hG₁.reindex _) _ _)
    (pathFilling_lawful _ (hG₀.reindex _) _ _)
    (pathFilling_lawful _ (hG₁.reindex _) _ _)
end NativeIdentityConsumer
section NativeMappedConsumer
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F₀ F₁ : Filling A) (G₀ G₁ : Filling B)
    (hF₀ : F₀.Lawful) (hF₁ : F₁.Lawful) (hG₀ : G₀.Lawful) (hG₁ : G₁.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
noncomputable def nativeMapped :=
  let l := Term.reindex a (projection (interval Γ))
  let r := pathApp q
  let hb := (pathApp_one p).trans (pathApp_zero q).symm
  let p' := homogeneousPathMap f p
  let q' := homogeneousPathMap f q
  let l' := Term.reindex (Term.map f a) (projection (interval Γ))
  let r' := pathApp q'
  let hb' := (pathApp_one p').trans (pathApp_zero q').symm
  let zs₀ := NativeSquare.fill F₀ false l r (pathApp p) (pathApp_zero p) hb
  let hls₀ := NativeSquare.fill_left F₀ hF₀ false l r (pathApp p) (pathApp_zero p) hb
  let hrs₀ := NativeSquare.fill_right F₀ hF₀ false l r (pathApp p) (pathApp_zero p) hb
  let hcs₀ := NativeSquare.fill_source F₀ hF₀ false l r (pathApp p) (pathApp_zero p) hb
  let s₀ := SquareOutputComparison.line l r zs₀ hls₀ hrs₀
  let zs₁ := NativeSquare.fill F₁ false l r (pathApp p) (pathApp_zero p) hb
  let hls₁ := NativeSquare.fill_left F₁ hF₁ false l r (pathApp p) (pathApp_zero p) hb
  let hrs₁ := NativeSquare.fill_right F₁ hF₁ false l r (pathApp p) (pathApp_zero p) hb
  let hcs₁ := NativeSquare.fill_source F₁ hF₁ false l r (pathApp p) (pathApp_zero p) hb
  let s₁ := SquareOutputComparison.line l r zs₁ hls₁ hrs₁
  let zt₀ := NativeSquare.fill G₀ false l' r' (pathApp p') (pathApp_zero p') hb'
  let hlt₀ := NativeSquare.fill_left G₀ hG₀ false l' r' (pathApp p') (pathApp_zero p') hb'
  let hrt₀ := NativeSquare.fill_right G₀ hG₀ false l' r' (pathApp p') (pathApp_zero p') hb'
  let hct₀ := NativeSquare.fill_source G₀ hG₀ false l' r' (pathApp p') (pathApp_zero p') hb'
  let t₀ := SquareOutputComparison.line l' r' zt₀ hlt₀ hrt₀
  let zt₁ := NativeSquare.fill G₁ false l' r' (pathApp p') (pathApp_zero p') hb'
  let hlt₁ := NativeSquare.fill_left G₁ hG₁ false l' r' (pathApp p') (pathApp_zero p') hb'
  let hrt₁ := NativeSquare.fill_right G₁ hG₁ false l' r' (pathApp p') (pathApp_zero p') hb'
  let hct₁ := NativeSquare.fill_source G₁ hG₁ false l' r' (pathApp p') (pathApp_zero p') hb'
  let t₁ := SquareOutputComparison.line l' r' zt₁ hlt₁ hrt₁
  let d := DependentPathMapping.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f) l r
  let z₀ := Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f) zs₀
  let hl₀ := congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hls₀
  let hr₀ := congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hrs₀
  let hc₀ := congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hcs₀
  let hm : Term.map d s₀ = SquareOutputComparison.line l' r' z₀ hl₀ hr₀ := by
    apply pathApp_injective
    rfl
  let hs₁ := SquareOutputComparison.source_eq l r zs₁ hls₁ hrs₁ zs₀ hls₀ hrs₀ false (hcs₁.trans hcs₀.symm)
  let ht₀ := (SquareOutputComparison.source_eq l' r' zt₀ hlt₀ hrt₀ z₀ hl₀ hr₀ false (hct₀.trans hc₀.symm)).trans
    (congrArg (fun t => Term.reindex t (endpointSub Γ false)) hm).symm
  let ht₁ := (SquareOutputComparison.source_eq l' r' zt₁ hlt₁ hrt₁ z₀ hl₀ hr₀ false (hct₁.trans hc₀.symm)).trans
    (congrArg (fun t => Term.reindex t (endpointSub Γ false)) hm).symm
  let K₀ := pathFilling (G₀.reindex (NativeSquare.squareBase Γ)) (hG₀.reindex _) l' r'
  let K₁ := pathFilling (G₁.reindex (NativeSquare.squareBase Γ)) (hG₁.reindex _) l' r'
  let J := pathFilling (F₁.reindex (NativeSquare.squareBase Γ)) (hF₁.reindex _) l r
  rebuiltSelected d s₀ s₁ t₀ t₁ false (Term.reindex s₀ (endpointSub Γ false))
    rfl hs₁ ht₀ ht₁ J K₁ K₀ K₁
    (pathFilling_lawful _ (hF₁.reindex _) _ _)
    (pathFilling_lawful _ (hG₁.reindex _) _ _)
    (pathFilling_lawful _ (hG₀.reindex _) _ _)
    (pathFilling_lawful _ (hG₁.reindex _) _ _)
end NativeMappedConsumer
end SquareKit.Cubical.Cartesian.RebuiltMappedComparison

namespace SquareKit.Cubical.Cartesian.RebuiltMappedComparison
open CategoryTheory
universe u
section Projection
variable {Ξ : Context.{u}} {A B : Family Ξ} (e : A ⟶ B)
    {s₀ s₁ t₀ t₁ : Term A}
    (S : Term (homogeneousPath A s₀ s₁)) (T : Term (homogeneousPath A t₀ t₁))
    (C₀ : Term (homogeneousPath A s₀ t₀))
def lineMap : line S T ⟶ line (homogeneousPathMap e S) (homogeneousPathMap e T) :=
  DependentPathMapping.map (Functor.whiskerLeft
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
    (DependentPathMapping.map_reindex m (pathApp S) (pathApp T) (endpointSub Ξ false))
  change Term.map j.hom (Term.map (Functor.whiskerLeft (endpointSub Ξ false).mapElements (lineMap e S T)) (left S T C₀)) = _ at hn
  apply hn.trans
  apply Eq.trans _ hj.symm
  have hh := congrArg (Term.map (DependentPathMapping.map
    (Functor.whiskerLeft (liftSub (interval (total (interval Ξ))) (endpointSub Ξ false)).mapElements m)
    (Term.reindex (pathApp S) (endpointSub Ξ false)) (Term.reindex (pathApp T) (endpointSub Ξ false)))) hi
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
    (DependentPathMapping.map_reindex m (pathApp S) (pathApp T) (endpointSub Ξ true))
  change Term.map j.hom (Term.map (Functor.whiskerLeft (endpointSub Ξ true).mapElements (lineMap e S T)) (right S T C₁)) = _ at hn
  apply hn.trans
  apply Eq.trans _ hj.symm
  have hh := congrArg (Term.map (DependentPathMapping.map
    (Functor.whiskerLeft (liftSub (interval (total (interval Ξ))) (endpointSub Ξ true)).mapElements m)
    (Term.reindex (pathApp S) (endpointSub Ξ true)) (Term.reindex (pathApp T) (endpointSub Ξ true)))) hi
  apply hh.trans
  apply pathApp_injective
  rfl
def squareMap : square S T C₀ C₁ ⟶ square
    (homogeneousPathMap e S) (homogeneousPathMap e T)
    (homogeneousPathMap e C₀) (homogeneousPathMap e C₁) where
  app x := TypeCat.ofHom (fun w =>
    let z := (DependentPathMapping.map (lineMap e S T) (left S T C₀) (right S T C₁)).app x w
    ⟨z.val, fun {y} f =>
      ⟨(z.property f).1.trans (congrArg (fun t => t.val y) (left_map e S T C₀)),
       (z.property f).2.trans (congrArg (fun t => t.val y) (right_map e S T C₁))⟩⟩)
  naturality _ _ _ := rfl
theorem squareMap_body (W : Term (square S T C₀ C₁)) :
    body (Term.map (squareMap e S T C₀ C₁) W) =
      Term.map (Functor.whiskerLeft
        (projection (interval (total (interval Ξ))) ≫ projection (interval Ξ)).mapElements e) (body W) := rfl
end Projection
end SquareKit.Cubical.Cartesian.RebuiltMappedComparison

namespace SquareKit.Cubical.Cartesian.RebuiltMappedComparison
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
    let z := (DependentPathMapping.map e l r).app x w
    ⟨z.val, fun {y} f =>
      ⟨(z.property f).1.trans (congrArg (fun t => t.val y) hl),
       (z.property f).2.trans (congrArg (fun t => t.val y) hr)⟩⟩)
  naturality _ _ _ := rfl
variable (F : Filling A) (G : Filling B) (hF : F.Lawful) (hG : G.Lawful)
    (he : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Ξ))
      (φ : Subcontext Δ) (ρ : Term (interval Δ)) (b : OpenBox (reindex A p) φ ρ),
      G.fill p φ ρ (b.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) (F.fill p φ ρ b))
include he in
theorem aligned_filling_map {Δ : Context.{u}} (p : total (interval Δ) ⟶ Ξ)
    (φ : Subcontext Δ) (ρ : Term (interval Δ)) (b : OpenBox (reindex (path A l r) p) φ ρ) :
    (pathFilling G hG l' r').fill p φ ρ
      (b.map (Functor.whiskerLeft p.mapElements (alignedMap e l r l' r' hl hr))) =
    Term.map (Functor.whiskerLeft p.mapElements (alignedMap e l r l' r' hl hr))
      ((pathFilling F hF l r).fill p φ ρ b) := by
  cases hl
  cases hr
  exact DependentPathMapping.filling_map e l r F hF G hG he p φ ρ b
end AlignedMap
end SquareKit.Cubical.Cartesian.RebuiltMappedComparison

namespace SquareKit.Cubical.Cartesian.RebuiltMappedComparison
open CategoryTheory
universe u
section FilledMap
variable {Γ : Context.{u}} {ρ : Term (interval Γ)} {A B : Family (total (interval Γ))} (e : A ⟶ B)
    {s₀ s₁ t₀ t₁ : Term A}
    (S : Term (homogeneousPath A s₀ s₁)) (T : Term (homogeneousPath A t₀ t₁))
    (C₀ : Term (homogeneousPath A s₀ t₀)) (C₁ : Term (homogeneousPath A s₁ t₁))
    (hS : constantCap (ρ := ρ) S s₀) (hT : constantCap (ρ := ρ) T s₀)
    (hC₀ : constantCap (ρ := ρ) C₀ s₀) (hC₁ : constantCap (ρ := ρ) C₁ s₀)
theorem initial_map : Term.map (Functor.whiskerLeft (graph ρ).mapElements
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
      (φ : Subcontext Δ) (ρ : Term (interval Δ)) (b : OpenBox (reindex A p) φ ρ),
      G.fill p φ ρ (b.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) (F.fill p φ ρ b))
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
    (fun p φ ρ' b => DependentPathMapping.filling_map m (pathApp S) (pathApp T)
      (F.reindex ππ) (hF.reindex _) (G.reindex ππ) (hG.reindex _)
      (fun q ψ ρ'' c => he (q ≫ ππ) ψ ρ'' c) p φ ρ' b)
    (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ (empty _ ρ (initial S T C₀ C₁ hS hT hC₀ hC₁))
  have hb : (empty _ ρ (initial S T C₀ C₁ hS hT hC₀ hC₁)).map (squareMap e S T C₀ C₁) =
      empty _ ρ (initial (homogeneousPathMap e S) (homogeneousPathMap e T)
        (homogeneousPathMap e C₀) (homogeneousPathMap e C₁)
        (constantCap_map e S hS) (constantCap_map e T hT)
        (constantCap_map e C₀ hC₀) (constantCap_map e C₁ hC₁)) := by
    apply OpenBox.ext
    · apply PartialSection.ext
      intro x hx
      exact hx.elim
    · exact initial_map e S T C₀ C₁ hS hT hC₀ hC₁
  exact (congrArg ((filling (homogeneousPathMap e S) (homogeneousPathMap e T)
    (homogeneousPathMap e C₀) (homogeneousPathMap e C₁) G hG).fill (𝟙 _) (Subcontext.bot (Γ := Γ)) ρ) hb).symm.trans hm
end FilledMap
end SquareKit.Cubical.Cartesian.RebuiltMappedComparison

namespace SquareKit.Cubical.Cartesian.RebuiltMappedComparison
open CategoryTheory
universe u
section SigmaProjection
variable {Γ : Context.{u}} {ρ : Term (interval Γ)} {A : Family (total (interval Γ))} (E : Family (total A))
    {s₀ s₁ t₀ t₁ : Term (sigma A E)}
    (S : Term (homogeneousPath (sigma A E) s₀ s₁))
    (T : Term (homogeneousPath (sigma A E) t₀ t₁))
    (C₀ : Term (homogeneousPath (sigma A E) s₀ t₀))
    (C₁ : Term (homogeneousPath (sigma A E) s₁ t₁))
    (hS : constantCap (ρ := ρ) S s₀) (hT : constantCap (ρ := ρ) T s₀)
    (hC₀ : constantCap (ρ := ρ) C₀ s₀) (hC₁ : constantCap (ρ := ρ) C₁ s₀)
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
    (fun _ _ _ _ => rfl))).symm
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
end SquareKit.Cubical.Cartesian.RebuiltMappedComparison

namespace SquareKit.Cubical.Cartesian.RebuiltMappedComparison
open CategoryTheory
universe u
theorem filled_body_congr {Γ : Context.{u}} {A : Family (total (interval Γ))} (ρ : Term (interval Γ))
    {s₀ s₁ t₀ t₁ s₀' s₁' t₀' t₁' : Term A}
    (S : Term (homogeneousPath A s₀ s₁)) (T : Term (homogeneousPath A t₀ t₁))
    (C₀ : Term (homogeneousPath A s₀ t₀)) (C₁ : Term (homogeneousPath A s₁ t₁))
    (S' : Term (homogeneousPath A s₀' s₁')) (T' : Term (homogeneousPath A t₀' t₁'))
    (C₀' : Term (homogeneousPath A s₀' t₀')) (C₁' : Term (homogeneousPath A s₁' t₁'))
    (hS : constantCap (ρ := ρ) S s₀) (hT : constantCap (ρ := ρ) T s₀)
    (hC₀ : constantCap (ρ := ρ) C₀ s₀) (hC₁ : constantCap (ρ := ρ) C₁ s₀)
    (hS' : constantCap (ρ := ρ) S' s₀') (hT' : constantCap (ρ := ρ) T' s₀')
    (hC₀' : constantCap (ρ := ρ) C₀' s₀') (hC₁' : constantCap (ρ := ρ) C₁' s₀')
    (F : Filling A) (hF : F.Lawful)
    (eS : pathApp S = pathApp S') (eT : pathApp T = pathApp T')
    (eC₀ : pathApp C₀ = pathApp C₀') (eC₁ : pathApp C₁ = pathApp C₁') :
    body (filled (ρ := ρ) S T C₀ C₁ hS hT hC₀ hC₁ F hF) =
      body (filled (ρ := ρ) S' T' C₀' C₁' hS' hT' hC₀' hC₁' F hF) := by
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
end SquareKit.Cubical.Cartesian.RebuiltMappedComparison

namespace SquareKit.Cubical.Cartesian.RebuiltMappedComparison
open CategoryTheory
universe u
theorem filled_body_map_congr {Γ : Context.{u}} {A B : Family (total (interval Γ))}
    (ρ : Term (interval Γ)) (e : A ⟶ B)
    {s₀ s₁ t₀ t₁ : Term A} {s₀' s₁' t₀' t₁' : Term B}
    (S : Term (homogeneousPath A s₀ s₁)) (T : Term (homogeneousPath A t₀ t₁))
    (C₀ : Term (homogeneousPath A s₀ t₀)) (C₁ : Term (homogeneousPath A s₁ t₁))
    (S' : Term (homogeneousPath B s₀' s₁')) (T' : Term (homogeneousPath B t₀' t₁'))
    (C₀' : Term (homogeneousPath B s₀' t₀')) (C₁' : Term (homogeneousPath B s₁' t₁'))
    (hS : constantCap (ρ := ρ) S s₀) (hT : constantCap (ρ := ρ) T s₀)
    (hC₀ : constantCap (ρ := ρ) C₀ s₀) (hC₁ : constantCap (ρ := ρ) C₁ s₀)
    (hS' : constantCap (ρ := ρ) S' s₀') (hT' : constantCap (ρ := ρ) T' s₀')
    (hC₀' : constantCap (ρ := ρ) C₀' s₀') (hC₁' : constantCap (ρ := ρ) C₁' s₀')
    (F : Filling A) (G : Filling B) (hF : F.Lawful) (hG : G.Lawful)
    (he : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Subcontext Δ) (η : Term (interval Δ)) (b : OpenBox (reindex A p) φ η),
      G.fill p φ η (b.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) (F.fill p φ η b))
    (eS : pathApp S' = Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ)))).mapElements e) (pathApp S))
    (eT : pathApp T' = Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ)))).mapElements e) (pathApp T))
    (eC₀ : pathApp C₀' = Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ)))).mapElements e) (pathApp C₀))
    (eC₁ : pathApp C₁' = Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ)))).mapElements e) (pathApp C₁))
    : body (filled (ρ := ρ) S' T' C₀' C₁' hS' hT' hC₀' hC₁' G hG) =
      Term.map (Functor.whiskerLeft (projection (interval (total (interval (total (interval Γ))))) ≫
        projection (interval (total (interval Γ)))).mapElements e)
        (body (filled (ρ := ρ) S T C₀ C₁ hS hT hC₀ hC₁ F hF)) := by
  have hc := filled_body_congr ρ S' T' C₀' C₁'
    (homogeneousPathMap e S) (homogeneousPathMap e T)
    (homogeneousPathMap e C₀) (homogeneousPathMap e C₁)
    hS' hT' hC₀' hC₁'
    (constantCap_map e S hS) (constantCap_map e T hT)
    (constantCap_map e C₀ hC₀) (constantCap_map e C₁ hC₁) G hG eS eT eC₀ eC₁
  exact hc.trans (congrArg body (filled_map (ρ := ρ) e S T C₀ C₁ hS hT hC₀ hC₁ F G hF hG he))
end SquareKit.Cubical.Cartesian.RebuiltMappedComparison

namespace SquareKit.Cubical.Cartesian.RebuiltMappedComparison
open CategoryTheory
universe u
section SelectedMap
variable {Γ : Context.{u}} {A B : Family (total (interval Γ))} (e : A ⟶ B)
    (l r : Term A) (ε : Bool) (b : Term (reindex A (endpointSub Γ ε)))
    (hl : Term.reindex l (endpointSub Γ ε) = b) (hr : Term.reindex r (endpointSub Γ ε) = b)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (he : ∀ {Ξ : Context.{u}} (p : total (interval Ξ) ⟶ total (interval Γ)) (φ : Subcontext Ξ)
      (ρ : Term (interval Ξ)) (c : OpenBox (reindex A p) φ ρ),
      G.fill p φ ρ (c.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) (F.fill p φ ρ c))
include he in
theorem selected_body_map :
    pathApp (selected (Term.map e l) (Term.map e r) ε
      (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements e) b)
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements e)) hl)
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements e)) hr) G hG) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ)))).mapElements e)
      (pathApp (selected l r ε b hl hr F hF)) := by
  have h := (congrArg (G.fill (NativeSquare.vertical Γ) (NativeSquare.sides Γ)
    (endpoint (total (interval Γ)) ε)) (DependentLineEndpoint.box_map e l r ε b hl hr).symm).trans
      (he _ _ _ (DependentLineEndpoint.box l r ε b hl hr))
  exact congrArg (fun t => Term.reindex t (swapIntervals Γ)) h
include he in
theorem selected_body_map_congr (l' r' : Term B) (b' : Term (reindex B (endpointSub Γ ε)))
    (hl' : Term.reindex l' (endpointSub Γ ε) = b') (hr' : Term.reindex r' (endpointSub Γ ε) = b')
    (el : l' = Term.map e l) (er : r' = Term.map e r) :
    pathApp (selected l' r' ε b' hl' hr' G hG) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ)))).mapElements e)
      (pathApp (selected l r ε b hl hr F hF)) := by
  have eb : b' = Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements e) b :=
    hl'.symm.trans ((congrArg (fun t => Term.reindex t (endpointSub Γ ε)) el).trans
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements e)) hl))
  cases el
  cases er
  cases eb
  exact selected_body_map e l r ε b hl hr F hF G hG he
end SelectedMap
end SquareKit.Cubical.Cartesian.RebuiltMappedComparison

namespace SquareKit.Cubical.Cartesian.RebuiltMappedComparison
open CategoryTheory
universe u
section SelectedSquare
variable {Γ : Context.{u}} {A A' B B' : Family (total (interval Γ))}
    (f : A ⟶ B) (f' : A' ⟶ B') (e : A ⟶ A') (d : B ⟶ B')
    (he : e ≫ f' = f ≫ d)
    (s₀ s₁ : Term A) (t₀ t₁ : Term B) (s₀' s₁' : Term A') (t₀' t₁' : Term B') (ε : Bool)
    (b : Term (reindex A (endpointSub Γ ε))) (b' : Term (reindex A' (endpointSub Γ ε)))
    (hs₀ : Term.reindex s₀ (endpointSub Γ ε) = b) (hs₁ : Term.reindex s₁ (endpointSub Γ ε) = b)
    (ht₀ : Term.reindex t₀ (endpointSub Γ ε) = Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f) b)
    (ht₁ : Term.reindex t₁ (endpointSub Γ ε) = Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f) b)
    (hs₀' : Term.reindex s₀' (endpointSub Γ ε) = b') (hs₁' : Term.reindex s₁' (endpointSub Γ ε) = b')
    (ht₀' : Term.reindex t₀' (endpointSub Γ ε) = Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f') b')
    (ht₁' : Term.reindex t₁' (endpointSub Γ ε) = Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f') b')
    (F : Filling A) (F' : Filling A') (G G₀ G₁ : Filling B) (G' G₀' G₁' : Filling B')
    (hF : F.Lawful) (hF' : F'.Lawful) (hG : G.Lawful) (hG₀ : G₀.Lawful) (hG₁ : G₁.Lawful)
    (hG' : G'.Lawful) (hG₀' : G₀'.Lawful) (hG₁' : G₁'.Lawful)
    (hE : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Subcontext Δ) (ρ : Term (interval Δ)) (box : OpenBox (reindex A p) φ ρ),
      F'.fill p φ ρ (box.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) (F.fill p φ ρ box))
    (hD : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Subcontext Δ) (ρ : Term (interval Δ)) (box : OpenBox (reindex B p) φ ρ),
      G'.fill p φ ρ (box.map (Functor.whiskerLeft p.mapElements d)) =
        Term.map (Functor.whiskerLeft p.mapElements d) (G.fill p φ ρ box))
    (hD₀ : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Subcontext Δ) (ρ : Term (interval Δ)) (box : OpenBox (reindex B p) φ ρ),
      G₀'.fill p φ ρ (box.map (Functor.whiskerLeft p.mapElements d)) =
        Term.map (Functor.whiskerLeft p.mapElements d) (G₀.fill p φ ρ box))
    (hD₁ : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total (interval Γ))
      (φ : Subcontext Δ) (ρ : Term (interval Δ)) (box : OpenBox (reindex B p) φ ρ),
      G₁'.fill p φ ρ (box.map (Functor.whiskerLeft p.mapElements d)) =
        Term.map (Functor.whiskerLeft p.mapElements d) (G₁.fill p φ ρ box))
    (es₀ : s₀' = Term.map e s₀) (es₁ : s₁' = Term.map e s₁)
    (et₀ : t₀' = Term.map d t₀) (et₁ : t₁' = Term.map d t₁)
include he hE hD hD₀ hD₁ es₀ es₁ et₀ et₁ in
theorem rebuiltSelected_body_square :
    body (rebuiltSelected f' s₀' s₁' t₀' t₁' ε b' hs₀' hs₁' ht₀' ht₁'
      F' G' G₀' G₁' hF' hG' hG₀' hG₁') =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval (total (interval Γ))))) ≫
        projection (interval (total (interval Γ)))).mapElements d)
      (body (rebuiltSelected f s₀ s₁ t₀ t₁ ε b hs₀ hs₁ ht₀ ht₁ F G G₀ G₁ hF hG hG₀ hG₁)) := by
  have hm (x : Term A) : Term.map f' (Term.map e x) = Term.map d (Term.map f x) := by
    apply Term.ext
    intro z
    exact congrArg (fun k : A ⟶ B' => k.app z (x.val z)) he
  unfold rebuiltSelected
  apply filled_body_map_congr (endpoint Γ ε) d
  · exact hD
  · have h := congrArg (Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ)))).mapElements f'))
      (selected_body_map_congr e s₀ s₁ ε b hs₀ hs₁ F hF F' hF' hE s₀' s₁' b' hs₀' hs₁' es₀ es₁)
    apply h.trans
    apply Term.ext
    intro z
    exact congrArg (fun k : A ⟶ B' => k.app ((projection (interval (total (interval Γ)))).mapElements.obj z)
      ((pathApp (selected s₀ s₁ ε b hs₀ hs₁ F hF)).val z)) he
  · exact selected_body_map_congr d t₀ t₁ ε _ ht₀ ht₁ G hG G' hG' hD
      t₀' t₁' _ ht₀' ht₁' et₀ et₁
  · exact selected_body_map_congr d (Term.map f s₀) t₀ ε _
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f)) hs₀) ht₀
      G₀ hG₀ G₀' hG₀' hD₀ (Term.map f' s₀') t₀' _
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f')) hs₀') ht₀'
      ((congrArg (Term.map f') es₀).trans (hm s₀)) et₀
  · exact selected_body_map_congr d (Term.map f s₁) t₁ ε _
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f)) hs₁) ht₁
      G₁ hG₁ G₁' hG₁' hD₁ (Term.map f' s₁') t₁' _
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements f')) hs₁') ht₁'
      ((congrArg (Term.map f') es₁).trans (hm s₁)) et₁
end SelectedSquare
end SquareKit.Cubical.Cartesian.RebuiltMappedComparison

namespace SquareKit.Cubical.Cartesian.RebuiltMappedComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
    (F : Filling A) (hF : F.Lawful) {a b c : Term A}
    (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
noncomputable def concatLine := SquareOutputComparison.line
  (Term.reindex a (projection (interval Γ))) (pathApp q)
  (DependentPasting.square F p q)
  (NativeSquare.fill_left F hF false _ _ _ _ _)
  (NativeSquare.fill_right F hF false _ _ _ _ _)
theorem concatLine_map (f : A ⟶ B) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ)
      (ρ : Term (interval Ξ)) (box : OpenBox (reindex A s) φ ρ),
      G.fill s φ ρ (box.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ ρ box)) :
    concatLine G hG (homogeneousPathMap f p) (homogeneousPathMap f q) =
      Term.map (DependentPathMapping.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f)
        (Term.reindex a (projection (interval Γ))) (pathApp q)) (concatLine F hF p q) := by
  apply pathApp_injective
  exact congrArg (fun t => Term.reindex t (swapIntervals Γ))
    (NativeSquare.fill_map f false (Term.reindex a (projection (interval Γ)))
      (pathApp q) (pathApp p) (pathApp_zero p) ((pathApp_one p).trans (pathApp_zero q).symm) F G hf)
end SquareKit.Cubical.Cartesian.RebuiltMappedComparison

namespace SquareKit.Cubical.Cartesian.RebuiltMappedComparison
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
set_option backward.isDefEq.respectTransparency false in
theorem nativeMapped_first :
    body (nativeMapped f FA₀ FA₁ FB₀ FB₁ hFA₀ hFA₁ hFB₀ hFB₁
      (homogeneousPathMap (PropositionExtension.first E) p)
      (homogeneousPathMap (PropositionExtension.first E) q)) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval (total (interval Γ))))) ≫
        projection (interval (total (interval Γ)))).mapElements
      (DependentPathMapping.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements (PropositionExtension.first D))
        (Term.reindex (Term.map (DependentMappedPasting.totalMap E D f m) a) (projection (interval Γ)))
        (pathApp (homogeneousPathMap (DependentMappedPasting.totalMap E D f m) q))))
      (body (nativeMapped (DependentMappedPasting.totalMap E D f m)
        (sigmaFilling FA₀ hFA₀ FE₀) (sigmaFilling FA₁ hFA₁ FE₁)
        (sigmaFilling FB₀ hFB₀ FD₀) (sigmaFilling FB₁ hFB₁ FD₁)
        (sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀) (sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁)
        (sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀) (sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁) p q)) := by
  let Φ := DependentMappedPasting.totalMap E D f m
  let e := DependentPathMapping.map
    (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements (PropositionExtension.first E))
    (Term.reindex a (projection (interval Γ))) (pathApp q)
  let d := DependentPathMapping.map
    (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements (PropositionExtension.first D))
    (Term.reindex (Term.map Φ a) (projection (interval Γ))) (pathApp (homogeneousPathMap Φ q))
  unfold nativeMapped
  apply rebuiltSelected_body_square (e := e) (d := d)
  · ext x : 2
    rfl
  · intro Ξ s φ ρ box
    exact DependentPathMapping.filling_map
      (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements (PropositionExtension.first E))
      (Term.reindex a (projection (interval Γ))) (pathApp q)
      ((sigmaFilling FA₁ hFA₁ FE₁).reindex (NativeSquare.squareBase Γ)) ((sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁).reindex _)
      (FA₁.reindex (NativeSquare.squareBase Γ)) (hFA₁.reindex _)
      (fun _ _ _ _ => rfl) s φ ρ box
  · intro Ξ s φ ρ box
    exact DependentPathMapping.filling_map
      (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements (PropositionExtension.first D))
      (Term.reindex (Term.map Φ a) (projection (interval Γ))) (pathApp (homogeneousPathMap Φ q))
      ((sigmaFilling FB₁ hFB₁ FD₁).reindex (NativeSquare.squareBase Γ)) ((sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁).reindex _)
      (FB₁.reindex (NativeSquare.squareBase Γ)) (hFB₁.reindex _)
      (fun _ _ _ _ => rfl) s φ ρ box
  · intro Ξ s φ ρ box
    exact DependentPathMapping.filling_map
      (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements (PropositionExtension.first D))
      (Term.reindex (Term.map Φ a) (projection (interval Γ))) (pathApp (homogeneousPathMap Φ q))
      ((sigmaFilling FB₀ hFB₀ FD₀).reindex (NativeSquare.squareBase Γ)) ((sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀).reindex _)
      (FB₀.reindex (NativeSquare.squareBase Γ)) (hFB₀.reindex _)
      (fun _ _ _ _ => rfl) s φ ρ box
  · intro Ξ s φ ρ box
    exact DependentPathMapping.filling_map
      (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements (PropositionExtension.first D))
      (Term.reindex (Term.map Φ a) (projection (interval Γ))) (pathApp (homogeneousPathMap Φ q))
      ((sigmaFilling FB₁ hFB₁ FD₁).reindex (NativeSquare.squareBase Γ)) ((sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁).reindex _)
      (FB₁.reindex (NativeSquare.squareBase Γ)) (hFB₁.reindex _)
      (fun _ _ _ _ => rfl) s φ ρ box
  · exact concatLine_map (sigmaFilling FA₀ hFA₀ FE₀) (sigmaFilling_lawful FA₀ hFA₀ FE₀ hFE₀)
      p q (PropositionExtension.first E) FA₀ hFA₀ (fun _ _ _ _ => rfl)
  · exact concatLine_map (sigmaFilling FA₁ hFA₁ FE₁) (sigmaFilling_lawful FA₁ hFA₁ FE₁ hFE₁)
      p q (PropositionExtension.first E) FA₁ hFA₁ (fun _ _ _ _ => rfl)
  · exact concatLine_map (sigmaFilling FB₀ hFB₀ FD₀) (sigmaFilling_lawful FB₀ hFB₀ FD₀ hFD₀)
      (homogeneousPathMap Φ p) (homogeneousPathMap Φ q) (PropositionExtension.first D) FB₀ hFB₀ (fun _ _ _ _ => rfl)
  · exact concatLine_map (sigmaFilling FB₁ hFB₁ FD₁) (sigmaFilling_lawful FB₁ hFB₁ FD₁ hFD₁)
      (homogeneousPathMap Φ p) (homogeneousPathMap Φ q) (PropositionExtension.first D) FB₁ hFB₁ (fun _ _ _ _ => rfl)
end SquareKit.Cubical.Cartesian.RebuiltMappedComparison

namespace SquareKit.Cubical.Cartesian.RebuiltMappedComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F₀ F₁ : Filling A) (G₀ G₁ : Filling B)
    (hF₀ : F₀.Lawful) (hF₁ : F₁.Lawful) (hG₀ : G₀.Lawful) (hG₁ : G₁.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
noncomputable def nativeCell (F : Filling A) (G : Filling B) (hF : F.Lawful) (hG : G.Lawful) :=
  let l := Term.reindex a (projection (interval Γ))
  let l' := Term.reindex (Term.map f a) (projection (interval Γ))
  let r' := pathApp (homogeneousPathMap f q)
  let zs := DependentPasting.square F p q
  let z₀ := Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f) zs
  let z₁ := DependentPasting.square G (homogeneousPathMap f p) (homogeneousPathMap f q)
  let hl₀ := congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f))
    (NativeSquare.fill_left F hF false l (pathApp q) (pathApp p) _ _)
  let hr₀ := congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f))
    (NativeSquare.fill_right F hF false l (pathApp q) (pathApp p) _ _)
  let hs₀ := congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f))
    (NativeSquare.fill_source F hF false l (pathApp q) (pathApp p) _ _)
  let hl₁ := NativeSquare.fill_left G hG false l' r' (pathApp (homogeneousPathMap f p)) _ _
  let hr₁ := NativeSquare.fill_right G hG false l' r' (pathApp (homogeneousPathMap f p)) _ _
  let hs₁ := NativeSquare.fill_source G hG false l' r' (pathApp (homogeneousPathMap f p)) _ _
  let s := SquareOutputComparison.line l' r' z₀ hl₀ hr₀
  let t := SquareOutputComparison.line l' r' z₁ hl₁ hr₁
  let ht := SquareOutputComparison.source_eq l' r' z₁ hl₁ hr₁ z₀ hl₀ hr₀ false (hs₁.trans hs₀.symm)
  selected s t false (Term.reindex s (endpointSub Γ false)) rfl ht
    (pathFilling (G.reindex (NativeSquare.squareBase Γ)) (hG.reindex _) l' r')
    (pathFilling_lawful _ (hG.reindex _) _ _)
noncomputable def nativeCellBody (F : Filling A) (G : Filling B) (hF : F.Lawful) (hG : G.Lawful) :=
  pathApp (Term.map (EquivalenceFamilies.homogeneousReindexIso
    (intervalCoefficient B) (Term.reindex (Term.map f a) (projection (interval Γ)))
    (pathApp (homogeneousPathMap f q)) (projection (interval (total (interval Γ))))).hom
    (pathApp (nativeCell f p q F G hF hG)))
noncomputable def nativeBody := pathApp (Term.map (EquivalenceFamilies.homogeneousReindexIso
    (intervalCoefficient B) (Term.reindex (Term.map f a) (projection (interval Γ)))
    (pathApp (homogeneousPathMap f q))
    (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))))).hom
    (body (nativeMapped f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)))
theorem nativeBody_zero : Term.reindex (nativeBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (liftSub (interval (total (interval (total (interval (total (interval Γ)))))))
      (liftSub (interval (total (interval (total (interval Γ)))))
        (endpointSub (total (interval Γ)) false))) = nativeCellBody f p q F₀ G₀ hF₀ hG₀ := by
  have h := body_zero (nativeMapped f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
  exact congrArg (fun t => pathApp (Term.map (EquivalenceFamilies.homogeneousReindexIso
    (intervalCoefficient B) (Term.reindex (Term.map f a) (projection (interval Γ)))
    (pathApp (homogeneousPathMap f q)) (projection (interval (total (interval Γ))))).hom t)) h
theorem nativeCellBody_top (F : Filling A) (G : Filling B) (hF : F.Lawful) (hG : G.Lawful) :
    Term.reindex (nativeCellBody f p q F G hF hG)
      (liftSub (interval (total (interval (total (interval Γ)))))
        (liftSub (interval (total (interval Γ))) (endpointSub Γ true))) =
    RelativeComparison.squareBody (PathMapCoherence.concat F hF G hG f p q) := by
  apply Term.ext
  intro x
  rfl
theorem nativeBody_one : Term.reindex (nativeBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (liftSub (interval (total (interval (total (interval (total (interval Γ)))))))
      (liftSub (interval (total (interval (total (interval Γ)))))
        (endpointSub (total (interval Γ)) true))) = nativeCellBody f p q F₁ G₁ hF₁ hG₁ := by
  have h := body_one (nativeMapped f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
  have hc : Term.reindex (body (nativeMapped f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q))
      (liftSub (interval (total (interval (total (interval Γ))))) (endpointSub (total (interval Γ)) true)) =
      pathApp (nativeCell f p q F₁ G₁ hF₁ hG₁) := by
    apply h.trans
    apply congrArg pathApp
    unfold nativeCell
    apply selected_cap_independent
  exact congrArg (fun t => pathApp (Term.map (EquivalenceFamilies.homogeneousReindexIso
    (intervalCoefficient B) (Term.reindex (Term.map f a) (projection (interval Γ)))
    (pathApp (homogeneousPathMap f q)) (projection (interval (total (interval Γ))))).hom t)) hc
noncomputable def nativeTopBody := Term.reindex (nativeBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
  (liftSub (interval (total (interval (total (interval (total (interval Γ)))))))
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))))
theorem nativeTopBody_zero : Term.reindex (nativeTopBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ false))) =
    RelativeComparison.squareBody (PathMapCoherence.concat F₀ hF₀ G₀ hG₀ f p q) :=
  (congrArg (fun t => Term.reindex t
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))))
    (nativeBody_zero f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)).trans (nativeCellBody_top f p q F₀ G₀ hF₀ hG₀)
theorem nativeTopBody_one : Term.reindex (nativeTopBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))) =
    RelativeComparison.squareBody (PathMapCoherence.concat F₁ hF₁ G₁ hG₁ f p q) :=
  (congrArg (fun t => Term.reindex t
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))))
    (nativeBody_one f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)).trans (nativeCellBody_top f p q F₁ G₁ hF₁ hG₁)
end SquareKit.Cubical.Cartesian.RebuiltMappedComparison

namespace SquareKit.Cubical.Cartesian.RebuiltMappedComparison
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
  have h := nativeMapped_first E D f m FA₀ FA₁ FE₀ FE₁ FB₀ FB₁ FD₀ FD₁
    hFA₀ hFA₁ hFE₀ hFE₁ hFB₀ hFB₁ hFD₀ hFD₁ p q
  exact congrArg (fun t => pathApp (Term.map (pathReindexIso
    (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (Term.reindex (Term.map f (Term.map (PropositionExtension.first E) a)) (projection (interval Γ)))
    (pathApp (homogeneousPathMap f (homogeneousPathMap (PropositionExtension.first E) q)))
    (projection (interval (total (interval (total (interval Γ))))) ≫
      projection (interval (total (interval Γ))))).hom t)) h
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
end SquareKit.Cubical.Cartesian.RebuiltMappedComparison

namespace SquareKit.Cubical.Cartesian.RebuiltMappedComparison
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
noncomputable def nativeRebuildLine :=
  let l := Term.reindex a (projection (interval Γ))
  let r := pathApp q
  let s₀ := concatLine F₀ hF₀ p q
  let s₁ := concatLine F₁ hF₁ p q
  let hs := SquareOutputComparison.source_eq l r
    (DependentPasting.square F₁ p q) (NativeSquare.fill_left F₁ hF₁ false _ _ _ _ _)
    (NativeSquare.fill_right F₁ hF₁ false _ _ _ _ _)
    (DependentPasting.square F₀ p q) (NativeSquare.fill_left F₀ hF₀ false _ _ _ _ _)
    (NativeSquare.fill_right F₀ hF₀ false _ _ _ _ _) false
    ((NativeSquare.fill_source F₁ hF₁ false l r (pathApp p) _ _).trans
      (NativeSquare.fill_source F₀ hF₀ false l r (pathApp p) _ _).symm)
  selected s₀ s₁ false (Term.reindex s₀ (endpointSub Γ false)) rfl hs
    (pathFilling (F₁.reindex (NativeSquare.squareBase Γ)) (hF₁.reindex _) l r)
    (pathFilling_lawful _ (hF₁.reindex _) _ _)
noncomputable def nativeSourceCell := homogeneousPathMap
  (DependentPathMapping.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f)
    (Term.reindex a (projection (interval Γ))) (pathApp q)) (nativeRebuildLine F₀ F₁ hF₀ hF₁ p q)
noncomputable def nativeTargetCell := nativeRebuildLine G₀ G₁ hG₀ hG₁ (homogeneousPathMap f p) (homogeneousPathMap f q)
noncomputable def nativeSourceCube := pathApp (Term.map (EquivalenceFamilies.homogeneousReindexIso
    (intervalCoefficient B) (Term.reindex (Term.map f a) (projection (interval Γ)))
    (pathApp (homogeneousPathMap f q)) (projection (interval (total (interval Γ))))).hom
    (pathApp (nativeSourceCell f F₀ F₁ hF₀ hF₁ p q)))
theorem nativeBody_source : Term.reindex (nativeBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (liftSub (interval (total (interval (total (interval (total (interval Γ)))))))
      (endpointSub (total (interval (total (interval Γ)))) false)) =
    nativeSourceCube f F₀ F₁ hF₀ hF₁ p q := by
  have h := body_source (nativeMapped f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
  exact congrArg (fun t => pathApp (Term.map (EquivalenceFamilies.homogeneousReindexIso
    (intervalCoefficient B) (Term.reindex (Term.map f a) (projection (interval Γ)))
    (pathApp (homogeneousPathMap f q)) (projection (interval (total (interval Γ))))).hom t)) h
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
noncomputable def nativeTargetCube := pathApp (Term.map (EquivalenceFamilies.homogeneousReindexIso
    (intervalCoefficient B) (Term.reindex (Term.map f a) (projection (interval Γ)))
    (pathApp (homogeneousPathMap f q)) (projection (interval (total (interval Γ))))).hom
    (pathApp (nativeTargetCell f G₀ G₁ hG₀ hG₁ p q)))
theorem nativeBody_target : Term.reindex (nativeBody f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
    (liftSub (interval (total (interval (total (interval (total (interval Γ)))))))
      (endpointSub (total (interval (total (interval Γ)))) true)) =
    nativeTargetCube f G₀ G₁ hG₀ hG₁ p q := by
  have h := body_target (nativeMapped f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q)
  have hc : Term.reindex (body (nativeMapped f F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ p q))
      (endpointSub (total (interval (total (interval Γ)))) true) =
      pathApp (nativeTargetCell f G₀ G₁ hG₀ hG₁ p q) := by
    apply h.trans
    apply congrArg pathApp
    unfold nativeTargetCell nativeRebuildLine
    apply selected_cap_independent
  exact congrArg (fun t => pathApp (Term.map (EquivalenceFamilies.homogeneousReindexIso
    (intervalCoefficient B) (Term.reindex (Term.map f a) (projection (interval Γ)))
    (pathApp (homogeneousPathMap f q)) (projection (interval (total (interval Γ))))).hom t)) hc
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
end SquareKit.Cubical.Cartesian.RebuiltMappedComparison
