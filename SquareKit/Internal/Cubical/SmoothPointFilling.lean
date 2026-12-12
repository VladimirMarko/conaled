import SquareKit.Internal.Cubical.SmoothModes
import SquareKit.Internal.Cubical.IndexedProduct

/-! Stagewise dependent point products. Compare generalized sections with
the equation for the dependent right adjoint, preserving the entire
section under both cube substitution and smooth restriction. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite Presheaf
universe u
variable {A : Ordinary.{u}} (Z : Family (A.obj (op point))) (U : Siteᵒᵖ)

/-- The fiber over x has one component over each point restriction of x. -/
def atPoints : Family (A.obj U) :=
  IndexedProduct.family (fun p : U ⟶ op point => reindex Z (A.map p))

variable {Z}

def atPointsFilling (F : Filling Z) : Filling (atPoints Z U) :=
  IndexedProduct.filling (A := fun p : U ⟶ op point => reindex Z (A.map p))
    (fun p => F.reindex (A.map p))

theorem atPointsFilling_lawful (F : Filling Z) (h : F.Lawful) : (atPointsFilling U F).Lawful :=
  IndexedProduct.lawful _ fun p => h.reindex (A.map p)

variable {U}

private def overTerm {Γ Δ : Context.{u}} (B : Family Γ) (a : Δ ⟶ Γ) :
    Term (reindex B a) ≃ {f : Δ ⟶ total B // f ≫ projection B = a} where
  toFun t := ⟨pair a t, rfl⟩
  invFun f := by
    rcases f with ⟨f, rfl⟩
    exact (generic B).reindex f
  left_inv t := rfl
  right_inv := by
    rintro ⟨f, rfl⟩
    rfl

/-- The equation defining `displayedPoints` at a single smooth stage.
The test context and map into that stage are arbitrary. -/
def compareStage (Z : Family (A.obj (op point))) {Δ : Context.{u}} (a : Δ ⟶ A.obj U) :
    Term (reindex (atPoints Z U) a) ≃
    {f : Δ ⟶ (pointMode.directImage.obj (total Z)).obj U //
      f ≫ (pointMode.directImage.map (projection Z)).app U =
        a ≫ (pointMode.adjunction.unit.app A).app U} := by
  change _ ≃ {f : Δ ⟶ ∏ᶜ fun _ : U ⟶ op point => total Z //
    f ≫ Pi.lift (fun p => Pi.π _ p ≫ projection Z) =
      a ≫ Pi.lift (fun p => A.map p)}
  let B := fun p : U ⟶ op point => reindex Z (a ≫ A.map p)
  let split : Term (reindex (atPoints Z U) a) ≃ (∀ p, Term (B p)) :=
    { toFun := fun t p => Term.map (IndexedProduct.coord B p) t
      invFun := IndexedProduct.tuple
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine split.trans ((Equiv.piCongrRight (fun p => overTerm Z (a ≫ A.map p))).trans ?_)
  refine {
    toFun := fun g => ⟨Pi.lift (fun p => (g p).val), ?_⟩
    invFun := fun f p => ⟨f.val ≫ Pi.π _ p, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · apply Pi.hom_ext
    intro p
    simp [(g p).property]
  · have h := congrArg (fun k => k ≫ Pi.π _ p) f.property
    simpa using h
  · intro g
    funext p
    exact Subtype.ext (Pi.lift_comp_π _ _)
  · intro f
    apply Subtype.ext
    exact Pi.hom_ext _ _ fun p => Pi.lift_comp_π _ _

section Changes
variable {Γ Δ : Context.{u}} {ι κ : Type} {B : Family Γ}

private def chooseOver (s : κ → ι) {r : ι → (Δ ⟶ Γ)} {t : κ → (Δ ⟶ Γ)}
    (e : (fun j => r (s j)) = t) :
    IndexedProduct.family (fun i => reindex B (r i)) ⟶
    IndexedProduct.family (fun j => reindex B (t j)) := by
  subst t
  exact IndexedProduct.select _ s

private theorem fill_chooseOver (F : Filling B) (s : κ → ι)
    {r : ι → (Δ ⟶ Γ)} {t : κ → (Δ ⟶ Γ)} (e : (fun j => r (s j)) = t)
    {Θ : Context.{u}} (p : total (interval Θ) ⟶ Δ) (φ : Cofibration Θ)
    (b : OpenBox (reindex (IndexedProduct.family (fun i => reindex B (r i))) p) φ) :
    (IndexedProduct.filling (A := fun j => reindex B (t j)) (fun j => F.reindex (t j))).fill p φ
      (b.map (Functor.whiskerLeft p.mapElements (chooseOver s e))) =
      Term.map (Functor.whiskerLeft p.mapElements (chooseOver s e))
        ((IndexedProduct.filling (A := fun i => reindex B (r i))
          (fun i => F.reindex (r i))).fill p φ b) := by
  subst t
  exact IndexedProduct.fill_select (A := fun i => reindex B (r i))
    (fun i => F.reindex (r i)) s p φ b

end Changes

variable {V : Siteᵒᵖ} (f : U ⟶ V)

/-- A point q of the new stage selects the old component at f ≫ q in
the opposite site. Functoriality identifies the two dependent bases. -/
def restrictPoints (Z : Family (A.obj (op point))) :
    atPoints Z U ⟶ reindex (atPoints Z V) (A.map f) :=
  chooseOver (B := Z) (r := fun p => A.map p) (t := fun q => A.map f ≫ A.map q)
    (fun q : V ⟶ op point => f ≫ q) (funext fun q => A.map_comp f q)

/-- Smooth restriction preserves the chosen section on the entire box. -/
theorem fill_restrictPoints (F : Filling Z)
    {Δ : Context.{u}} (p : total (interval Δ) ⟶ A.obj U) (φ : Cofibration Δ)
    (b : OpenBox (reindex (atPoints Z U) p) φ) :
    (atPointsFilling V F).fill (p ≫ A.map f) φ
      (b.map (Functor.whiskerLeft p.mapElements (restrictPoints f Z))) =
    Term.map (Functor.whiskerLeft p.mapElements (restrictPoints f Z))
      ((atPointsFilling U F).fill p φ b) :=
  fill_chooseOver F (r := fun p => A.map p) (t := fun q => A.map f ≫ A.map q)
    (fun q : V ⟶ op point => f ≫ q) (funext fun q => A.map_comp f q) p φ b

variable {Δ : Context.{u}} {a : Δ ⟶ A.obj U}

theorem compareStage_coord (t : Term (reindex (atPoints Z U) a)) (p : U ⟶ op point) :
    (compareStage Z a t).val ≫ Pi.π (fun _ : U ⟶ op point => total Z) p =
      pair (A := Z) (a ≫ A.map p)
        (Term.map (IndexedProduct.coord (fun q => reindex Z (a ≫ A.map q)) p) t) :=
  Pi.lift_comp_π (fun q => pair (A := Z) (a ≫ A.map q)
    (Term.map (IndexedProduct.coord (fun w => reindex Z (a ≫ A.map w)) q) t)) p

theorem compareStage_reindex (t : Term (reindex (atPoints Z U) a))
    {Θ : Context.{u}} (σ : Θ ⟶ Δ) :
    (compareStage Z (σ ≫ a) (t.reindex σ)).val = σ ≫ (compareStage Z a t).val := by
  apply Pi.hom_ext
  intro p
  refine (compareStage_coord (a := σ ≫ a) (Z := Z) (t.reindex σ) p).trans ?_
  exact ((Category.assoc σ (compareStage Z a t).val _).trans
    (congrArg (fun k => σ ≫ k) (compareStage_coord (Z := Z) (a := a) t p))).symm

private theorem choose_pair {Γ Ω : Context.{u}} {B : Family Γ} {ι κ : Type}
    (s : κ → ι) {r : ι → (Ω ⟶ Γ)} {v : κ → (Ω ⟶ Γ)}
    (e : (fun j => r (s j)) = v) (a : Δ ⟶ Ω)
    (t : Term (reindex (IndexedProduct.family (fun i => reindex B (r i))) a)) (q : κ) :
    pair (A := B) (a ≫ v q)
      (Term.map (IndexedProduct.coord (fun j => reindex B (a ≫ v j)) q)
        (Term.map (Functor.whiskerLeft a.mapElements (chooseOver s e)) t)) =
    pair (A := B) (a ≫ r (s q))
      (Term.map (IndexedProduct.coord (fun i => reindex B (a ≫ r i)) (s q)) t) := by
  subst v
  rfl

theorem compareStage_restrict (t : Term (reindex (atPoints Z U) a)) :
    (compareStage Z (a ≫ A.map f)
      (Term.map (Functor.whiskerLeft a.mapElements (restrictPoints f Z)) t)).val =
    (compareStage Z a t).val ≫ (pointMode.directImage.obj (total Z)).map f := by
  apply Pi.hom_ext
  intro q
  refine (compareStage_coord (a := a ≫ A.map f) (Z := Z)
    (Term.map (Functor.whiskerLeft a.mapElements (restrictPoints f Z)) t) q).trans ?_
  have step : (pointMode.directImage.obj (total Z)).map f ≫
      Pi.π (fun _ : V ⟶ op point => total Z) q =
      Pi.π (fun _ : U ⟶ op point => total Z) (f ≫ q) :=
    Pi.lift_comp_π (fun p => Pi.π (fun _ : U ⟶ op point => total Z) (f ≫ p)) q
  refine Eq.trans ?_ ((Category.assoc (compareStage Z a t).val
    ((pointMode.directImage.obj (total Z)).map f) _).trans
      ((congrArg (fun k => (compareStage Z a t).val ≫ k) step).trans
        (compareStage_coord (Z := Z) (a := a) t (f ≫ q)))).symm
  exact choose_pair (B := Z) (r := fun p => A.map p) (v := fun q => A.map f ≫ A.map q)
    (fun q : V ⟶ op point => f ≫ q) (funext fun q => A.map_comp f q) a t q

theorem atPointsFilling_injective_at_point {Γ : Context.{u}} (B : Family Γ) :
    Function.Injective (fun F : Filling B =>
      atPointsFilling (A := constantMode.inverseImage.obj Γ) (Z := B) (op point) F) :=
  IndexedProduct.filling_injective (𝟙 (op point)) B

end SquareKit.Cubical.SmoothModes
