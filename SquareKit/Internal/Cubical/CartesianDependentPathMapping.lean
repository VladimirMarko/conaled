import SquareKit.Internal.Cubical.CartesianTwoPathBody
import SquareKit.Internal.Cubical.CartesianPathMapCoherence
import SquareKit.Internal.Cubical.CartesianRelativeFillingComparison
import SquareKit.Internal.Cubical.CartesianTransportConcatenation

set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.DependentPathMapping
open CategoryTheory
universe u
variable {Γ : Context.{u}} {B C : Family (total (interval Γ))}
    (f : B ⟶ C)
    (l : Term (reindex B (endpointSub Γ false)))
    (r : Term (reindex B (endpointSub Γ true)))

def map : path B l r ⟶ path C
    (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements f) l)
    (Term.map (Functor.whiskerLeft (endpointSub Γ true).mapElements f) r) where
  app x := TypeCat.ofHom (fun p => ⟨{
    val := fun {y} g z => f.app (extendObj (interval Γ) y z) (p.val.val g z)
    naturality := fun g h z => (f.naturality_apply (extendHom (interval Γ) h z) _).symm.trans
      (congrArg (f.app _) (p.val.naturality g h z)) },
    fun g => ⟨congrArg (f.app _) (p.property g).1, congrArg (f.app _) (p.property g).2⟩⟩)
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext
    intro p
    rfl

theorem map_body (p : Term (path B l r)) :
    pathApp (Term.map (map f l r) p) = Term.map f (pathApp p) := rfl

theorem map_reindex {Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft σ.mapElements (map f l r) ≫
      (pathReindexIso C
        (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements f) l)
        (Term.map (Functor.whiskerLeft (endpointSub Γ true).mapElements f) r) σ).hom =
    (pathReindexIso B l r σ).hom ≫
      map (Functor.whiskerLeft (liftSub (interval Γ) σ).mapElements f)
        (Term.reindex l σ) (Term.reindex r σ) := by
  ext x p
  rfl

end SquareKit.Cubical.Cartesian.DependentPathMapping
namespace SquareKit.Cubical.Cartesian.DependentSquare
open CategoryTheory
universe u
variable {Γ : Context.{u}} {D E : Family (total (interval (total (interval Γ))))}
    (e : D ⟶ E)
    (l : Term (reindex D (side false))) (r : Term (reindex D (side true)))
    (b : Term (reindex D (endpointSub (total (interval Γ)) false)))
    (h₀ : Term.reindex b (endpointSub Γ false) = Term.reindex l (endpointSub Γ false))
    (h₁ : Term.reindex b (endpointSub Γ true) = Term.reindex r (endpointSub Γ false))

theorem box_map : OpenBox.map e (box D l r b h₀ h₁) =
    box E
      (Term.map (Functor.whiskerLeft (side false).mapElements e) l)
      (Term.map (Functor.whiskerLeft (side true).mapElements e) r)
      (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements e) b)
      (congrArg (Term.map (Functor.whiskerLeft
        (endpointSub Γ false ≫ endpointSub (total (interval Γ)) false).mapElements e)) h₀)
      (congrArg (Term.map (Functor.whiskerLeft
        (endpointSub Γ true ≫ endpointSub (total (interval Γ)) false).mapElements e)) h₁) := by
  apply OpenBox.ext
  · apply PartialSection.ext
    intro x hx
    rcases hx with hx | hx
    · rcases x with @⟨I, ⟨γ, i⟩, k⟩
      change i = (endpoint Γ false).val (Γ.elementsMk I γ) at hx
      subst i
      exact (congrArg (e.app _) (eq_of_heq (tube_left D l r ((side false).mapElements.obj ((total (interval Γ)).elementsMk I ⟨γ, k⟩)) rfl))).trans
        (eq_of_heq (tube_left E
          (Term.map (Functor.whiskerLeft (side false).mapElements e) l)
          (Term.map (Functor.whiskerLeft (side true).mapElements e) r) ((side false).mapElements.obj ((total (interval Γ)).elementsMk I ⟨γ, k⟩)) rfl)).symm
    · rcases x with @⟨I, ⟨γ, i⟩, k⟩
      change i = (endpoint Γ true).val (Γ.elementsMk I γ) at hx
      subst i
      exact (congrArg (e.app _) (eq_of_heq (tube_right D l r ((side true).mapElements.obj ((total (interval Γ)).elementsMk I ⟨γ, k⟩)) rfl))).trans
        (eq_of_heq (tube_right E
          (Term.map (Functor.whiskerLeft (side false).mapElements e) l)
          (Term.map (Functor.whiskerLeft (side true).mapElements e) r) ((side true).mapElements.obj ((total (interval Γ)).elementsMk I ⟨γ, k⟩)) rfl)).symm
  · rfl

noncomputable def mapComparison (F : Filling D) (G : Filling E) (hF : F.Lawful) (hG : G.Lawful) :
    Term (homogeneousPath E (Term.map e (fill D F l r b h₀ h₁))
      (fill E G
        (Term.map (Functor.whiskerLeft (side false).mapElements e) l)
        (Term.map (Functor.whiskerLeft (side true).mapElements e) r)
        (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements e) b)
        (congrArg (Term.map (Functor.whiskerLeft
          (endpointSub Γ false ≫ endpointSub (total (interval Γ)) false).mapElements e)) h₀)
        (congrArg (Term.map (Functor.whiskerLeft
          (endpointSub Γ true ≫ endpointSub (total (interval Γ)) false).mapElements e)) h₁))) := by
  let c := RelativeFillingComparison.mappedFillers e F G hF hG
    (face (Γ := Γ)) (endpoint (total (interval Γ)) false) (box D l r b h₀ h₁)
  exact pathLam (pathApp c) (pathApp_zero c)
    ((pathApp_one c).trans (congrArg (G.fill (𝟙 _) (face (Γ := Γ))
      (endpoint (total (interval Γ)) false)) (box_map e l r b h₀ h₁)))

theorem mapComparison_tube (F : Filling D) (G : Filling E) (hF : F.Lawful) (hG : G.Lawful)
    (x : (total (interval (total (interval Γ)))).Elements)
    (hx : ((face (Γ := Γ)).reindex (projection (interval (total (interval Γ))))).Holds x)
    {y : (total (interval (total (interval Γ)))).Elements} (f : x ⟶ y)
    (t : (interval (total (interval (total (interval Γ))))).obj y) :
    ((mapComparison e l r b h₀ h₁ F G hF hG).val x).val.val f t =
      e.app y ((tube D l r).val y
        (((face (Γ := Γ)).reindex (projection (interval (total (interval Γ))))).natural f hx)) :=
  RelativeFillingComparison.mappedFillers_tube e F G hF hG
    (face (Γ := Γ)) (endpoint (total (interval Γ)) false) (box D l r b h₀ h₁) y
    (((face (Γ := Γ)).reindex (projection (interval (total (interval Γ))))).natural f hx) (𝟙 y) t

theorem mapComparison_cap (F : Filling D) (G : Filling E) (hF : F.Lawful) (hG : G.Lawful)
    (x : (total (interval Γ)).Elements)
    (t : (interval (total (interval (total (interval Γ))))).obj
      ((endpointSub (total (interval Γ)) false).mapElements.obj x)) :
    ((mapComparison e l r b h₀ h₁ F G hF hG).val
      ((endpointSub (total (interval Γ)) false).mapElements.obj x)).val.val (𝟙 _) t =
      e.app ((endpointSub (total (interval Γ)) false).mapElements.obj x) (b.val x) :=
  RelativeFillingComparison.mappedFillers_cap e F G hF hG
    (face (Γ := Γ)) (endpoint (total (interval Γ)) false) (box D l r b h₀ h₁) x t

end SquareKit.Cubical.Cartesian.DependentSquare

namespace SquareKit.Cubical.Cartesian.NativeSquare
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (ε : Bool) (l r b : Term (intervalCoefficient A))
    (h₀ : Term.reindex b (endpointSub Γ false) = Term.reindex l (endpointSub Γ ε))
    (h₁ : Term.reindex b (endpointSub Γ true) = Term.reindex r (endpointSub Γ ε))

theorem box_map_hom :
    (box ε l r b h₀ h₁).map (Functor.whiskerLeft (squareBase Γ).mapElements f) =
    box ε
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) l)
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) r)
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) b)
      (congrArg (Term.map f) h₀) (congrArg (Term.map f) h₁) := by
  apply OpenBox.ext
  · apply PartialSection.ext
    intro x hx
    rcases hx with hx | hx
    · exact (congrArg (f.app ((squareBase Γ).mapElements.obj x)) (tube_left l r x hx)).trans
        (tube_left
          (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) l)
          (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) r) x hx).symm
    · exact (congrArg (f.app ((squareBase Γ).mapElements.obj x)) (tube_right l r x hx)).trans
        (tube_right
          (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) l)
          (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) r) x hx).symm
  · rfl

variable (F : Filling A) (G : Filling B)
    (hf : ∀ {Ξ : Context.{u}} (p : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ)
      (ρ : Term (interval Ξ)) (c : OpenBox (reindex A p) φ ρ),
      G.fill p φ ρ (c.map (Functor.whiskerLeft p.mapElements f)) =
        Term.map (Functor.whiskerLeft p.mapElements f) (F.fill p φ ρ c))

include hf in
theorem fill_map :
    fill G ε
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) l)
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) r)
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) b)
      (congrArg (Term.map f) h₀) (congrArg (Term.map f) h₁) =
    Term.map (Functor.whiskerLeft (squareBase Γ).mapElements f) (fill F ε l r b h₀ h₁) :=
  (congrArg (G.fill (squareBase Γ) (sides Γ) (endpoint (total (interval Γ)) ε))
    (box_map_hom f ε l r b h₀ h₁).symm).trans
    (hf _ _ _ (box ε l r b h₀ h₁))

include hf in
theorem concat_map (hF : F.Lawful) (hG : G.Lawful) {a b c : Term A}
    (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c)) :
    homogeneousPathMap f (homogeneousConcat F hF p q) =
      homogeneousConcat G hG (homogeneousPathMap f p) (homogeneousPathMap f q) := by
  have h := fill_map f false (Term.reindex a (projection (interval Γ)))
    (pathApp q) (pathApp p) (pathApp_zero p) ((pathApp_one p).trans (pathApp_zero q).symm) F G hf
  apply pathApp_injective
  exact (congrArg (fun t => Term.reindex t (endpointSub (total (interval Γ)) true)) h).symm

end SquareKit.Cubical.Cartesian.NativeSquare

namespace SquareKit.Cubical.Cartesian.DependentPathMapping
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family (total (interval Γ))}
    (e : A ⟶ B)
    (l : Term (reindex A (endpointSub Γ false))) (r : Term (reindex A (endpointSub Γ true)))

theorem endpointBoundary_map :
    endpointBoundary B
      (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements e) l)
      (Term.map (Functor.whiskerLeft (endpointSub Γ true).mapElements e) r) =
      (endpointBoundary A l r).map e := by
  apply PartialSection.ext
  intro x hx
  rcases hx with hx | hx
  · rcases x with @⟨I, γ, i⟩
    change i = (endpoint Γ false).val (Γ.elementsMk I γ) at hx
    subst i
    let z := (endpointSub Γ false).mapElements.obj (Γ.elementsMk I γ)
    have ho := (heq_of_eq (endpointBoundary_zero A l r z (Or.inl rfl) rfl)).trans
      (endpointSection_val A false l z rfl)
    have hn := (heq_of_eq (endpointBoundary_zero B
      (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements e) l)
      (Term.map (Functor.whiskerLeft (endpointSub Γ true).mapElements e) r) z (Or.inl rfl) rfl)).trans
      (endpointSection_val B false
        (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements e) l) z rfl)
    exact (eq_of_heq hn).trans (congrArg (e.app z) (eq_of_heq ho).symm)
  · rcases x with @⟨I, γ, i⟩
    change i = (endpoint Γ true).val (Γ.elementsMk I γ) at hx
    subst i
    let z := (endpointSub Γ true).mapElements.obj (Γ.elementsMk I γ)
    have ho := (heq_of_eq (endpointBoundary_one A l r z (Or.inr rfl) rfl)).trans
      (endpointSection_val A true r z rfl)
    have hn := (heq_of_eq (endpointBoundary_one B
      (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements e) l)
      (Term.map (Functor.whiskerLeft (endpointSub Γ true).mapElements e) r) z (Or.inr rfl) rfl)).trans
      (endpointSection_val B true
        (Term.map (Functor.whiskerLeft (endpointSub Γ true).mapElements e) r) z rfl)
    exact (eq_of_heq hn).trans (congrArg (e.app z) (eq_of_heq ho).symm)

theorem boundary_map {φ : Subcontext Γ} (s : PartialSection (path A l r) φ) :
    (s.map (map e l r)).pathBoundary = s.pathBoundary.map e := by
  have ha : (s.map (map e l r)).pathApp = s.pathApp.map e := by
    apply PartialSection.ext
    intro x hx
    rfl
  exact (PartialSection.glue_congr ha (endpointBoundary_map e l r) _ _).trans
    (Glue.partial_glue_map e s.pathApp (endpointBoundary A l r) s.pathApp_boundary_compatible).symm

theorem box_map {Δ : Context.{u}} (p : total (interval Δ) ⟶ Γ) (φ : Subcontext Δ)
    (ρ : Term (interval Δ)) (b : OpenBox (reindex (path A l r) p) φ ρ) :
    pathFillingBox p φ ρ (b.map (Functor.whiskerLeft p.mapElements (map e l r))) =
      (pathFillingBox p φ ρ b).map (Functor.whiskerLeft (pathFillingContext p).mapElements e) := by
  apply OpenBox.ext
  · exact congrArg (fun s => s.reindex (swapIntervals Δ))
      (boundary_map (Functor.whiskerLeft (liftSub (interval Γ) p).mapElements e)
        (Term.reindex l p) (Term.reindex r p) (b.tube.map (pathReindex A l r p)))
  · rfl

theorem filling_map (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (he : ∀ {Ξ : Context.{u}} (q : total (interval Ξ) ⟶ total (interval Γ)) (ψ : Subcontext Ξ)
      (ρ : Term (interval Ξ)) (c : OpenBox (reindex A q) ψ ρ),
      G.fill q ψ ρ (c.map (Functor.whiskerLeft q.mapElements e)) =
        Term.map (Functor.whiskerLeft q.mapElements e) (F.fill q ψ ρ c))
    {Δ : Context.{u}} (p : total (interval Δ) ⟶ Γ) (φ : Subcontext Δ)
    (ρ : Term (interval Δ)) (b : OpenBox (reindex (path A l r) p) φ ρ) :
    (pathFilling G hG
      (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements e) l)
      (Term.map (Functor.whiskerLeft (endpointSub Γ true).mapElements e) r)).fill p φ ρ
      (b.map (Functor.whiskerLeft p.mapElements (map e l r))) =
    Term.map (Functor.whiskerLeft p.mapElements (map e l r))
      ((pathFilling F hF l r).fill p φ ρ b) := by
  let b' := b.map (Functor.whiskerLeft p.mapElements (map e l r))
  have hg := pathFillingResult_normalize p φ ρ b' _ (hG.fills _ _ _ (pathFillingBox p φ ρ b'))
  have hf := pathFillingResult_normalize p φ ρ b _ (hF.fills _ _ _ (pathFillingBox p φ ρ b))
  have hb := (congrArg (G.fill (pathFillingContext p) (pathBoundaryFace φ)
    (Term.reindex ρ (projection (interval Δ)))) (box_map e l r p φ ρ b)).trans
      (he _ _ _ (pathFillingBox p φ ρ b))
  have h := congrArg (fun t => Term.reindex t (swapIntervals Δ)) hb
  apply Term.map_injective_of_iso (pathReindexIso B _ _ p)
  apply pathApp_injective
  exact (congrArg pathApp hg).trans (h.trans
    (congrArg (fun t => Term.map (Functor.whiskerLeft (liftSub (interval Γ) p).mapElements e)
      (pathApp t)) hf).symm)

end SquareKit.Cubical.Cartesian.DependentPathMapping

namespace SquareKit.Cubical.Cartesian.DependentLineEndpoint
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family (total (interval Γ))} (e : A ⟶ B)
    (l r : Term A) (ε : Bool) (b : Term (reindex A (endpointSub Γ ε)))
    (hl : Term.reindex l (endpointSub Γ ε) = b) (hr : Term.reindex r (endpointSub Γ ε) = b)

theorem box_map : (box l r ε b hl hr).map (Functor.whiskerLeft (NativeSquare.vertical Γ).mapElements e) =
    box (Term.map e l) (Term.map e r) ε
      (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements e) b)
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements e)) hl)
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements e)) hr) := by
  apply OpenBox.ext
  · apply PartialSection.ext
    intro x hx
    rcases hx with hx | hx
    · exact (congrArg (e.app ((NativeSquare.vertical Γ).mapElements.obj x)) (tube_left l r x hx)).trans
        (tube_left (Term.map e l) (Term.map e r) x hx).symm
    · exact (congrArg (e.app ((NativeSquare.vertical Γ).mapElements.obj x)) (tube_right l r x hx)).trans
        (tube_right (Term.map e l) (Term.map e r) x hx).symm
  · rfl

variable (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (he : ∀ {Ξ : Context.{u}} (p : total (interval Ξ) ⟶ total (interval Γ)) (φ : Subcontext Ξ)
      (ρ : Term (interval Ξ)) (c : OpenBox (reindex A p) φ ρ),
      G.fill p φ ρ (c.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) (F.fill p φ ρ c))

include he in
theorem comparison_body_map :
    pathApp (comparison (Term.map e l) (Term.map e r) ε
      (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements e) b)
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements e)) hl)
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ ε).mapElements e)) hr) G hG) =
    Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
      (Functor.whiskerLeft (endpointSub Γ (!ε)).mapElements e))
      (pathApp (comparison l r ε b hl hr F hF)) := by
  have h := (congrArg (G.fill (NativeSquare.vertical Γ) (NativeSquare.sides Γ)
    (endpoint (total (interval Γ)) ε)) (box_map e l r ε b hl hr).symm).trans
      (he _ _ _ (box l r ε b hl hr))
  exact congrArg (fun t => Term.reindex t (endpointSub (total (interval Γ)) (!ε))) h

end SquareKit.Cubical.Cartesian.DependentLineEndpoint

namespace SquareKit.Cubical.Cartesian.SquareOutputComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (l r : Term (intervalCoefficient A))
    (q : Term (reindex A (NativeSquare.squareBase Γ)))
    (hl : Term.reindex q (intervalSub (endpointSub Γ false)) = l)
    (hr : Term.reindex q (intervalSub (endpointSub Γ true)) = r)
    (q' : Term (reindex A (NativeSquare.squareBase Γ)))
    (hl' : Term.reindex q' (intervalSub (endpointSub Γ false)) = l)
    (hr' : Term.reindex q' (intervalSub (endpointSub Γ true)) = r)
    (ε : Bool)
    (hs : Term.reindex q (endpointSub (total (interval Γ)) ε) =
      Term.reindex q' (endpointSub (total (interval Γ)) ε))
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (p : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ)
      (ρ : Term (interval Ξ)) (c : OpenBox (reindex A p) φ ρ),
      G.fill p φ ρ (c.map (Functor.whiskerLeft p.mapElements f)) =
        Term.map (Functor.whiskerLeft p.mapElements f) (F.fill p φ ρ c))

include hf in
theorem comparison_body_map :
    pathApp (comparison
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) l)
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) r)
      (Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f) q)
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hl)
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hr)
      (Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f) q')
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hl')
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hr') ε
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hs) G hG) =
    Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
      (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)
        (Term.reindex l (endpointSub Γ (!ε))) (Term.reindex r (endpointSub Γ (!ε)))))
      (pathApp (comparison l r q hl hr q' hl' hr' ε hs F hF)) := by
  let π := projection (interval Γ)
  let ππ := projection (interval (total (interval Γ))) ≫ π
  let e := Functor.whiskerLeft ππ.mapElements f
  let d := DependentPathMapping.map e l r
  let K := pathFilling (F.reindex ππ) (hF.reindex _) l r
  let L := pathFilling (G.reindex ππ) (hG.reindex _)
    (Term.map (Functor.whiskerLeft π.mapElements f) l)
    (Term.map (Functor.whiskerLeft π.mapElements f) r)
  have hK := pathFilling_lawful (F.reindex ππ) (hF.reindex _) l r
  have hL := pathFilling_lawful (G.reindex ππ) (hG.reindex _)
    (Term.map (Functor.whiskerLeft π.mapElements f) l)
    (Term.map (Functor.whiskerLeft π.mapElements f) r)
  have hd : ∀ {Ξ : Context.{u}} (p : total (interval Ξ) ⟶ total (interval Γ)) (φ : Subcontext Ξ)
      (ρ : Term (interval Ξ)) (b : OpenBox (reindex (homogeneousPath (intervalCoefficient A) l r) p) φ ρ),
      L.fill p φ ρ (b.map (Functor.whiskerLeft p.mapElements d)) =
        Term.map (Functor.whiskerLeft p.mapElements d) (K.fill p φ ρ b) :=
    fun p φ ρ b => DependentPathMapping.filling_map e l r
      (F.reindex ππ) (hF.reindex _) (G.reindex ππ) (hG.reindex _)
      (fun p φ ρ b => hf (p ≫ ππ) φ ρ b) p φ ρ b
  have h := DependentLineEndpoint.comparison_body_map d
    (line l r q hl hr) (line l r q' hl' hr') ε
    (Term.reindex (line l r q hl hr) (endpointSub Γ ε)) rfl
    (source_eq l r q hl hr q' hl' hr' ε hs).symm K hK L hL hd
  exact congrArg (Term.map (Functor.whiskerLeft π.mapElements
    (EquivalenceFamilies.homogeneousReindexIso (intervalCoefficient B)
      (Term.map (Functor.whiskerLeft π.mapElements f) l)
      (Term.map (Functor.whiskerLeft π.mapElements f) r) (endpointSub Γ (!ε))).hom)) h

private theorem pathApp_cast {Ξ : Context.{u}} {X : Family Ξ}
    {a b a' b' : Term X} (ha : a = a') (hb : b = b')
    (P : Term (homogeneousPath X a b)) :
    pathApp (Term.map (eqToHom (congrArg₂ (homogeneousPath X) ha hb)) P) = pathApp P := by
  cases ha
  cases hb
  rfl

theorem outputs_body : pathApp (outputs l r q hl hr q' hl' hr' ε hs F hF) =
    pathApp (comparison l r q hl hr q' hl' hr' ε hs F hF) :=
  pathApp_cast (line_output l r q hl hr (!ε)) (line_output l r q' hl' hr' (!ε)) _

include hf in
theorem outputs_body_map :
    pathApp (outputs
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) l)
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) r)
      (Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f) q)
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hl)
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hr)
      (Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f) q')
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hl')
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hr') ε
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hs) G hG) =
    Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
      (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)
        (Term.reindex l (endpointSub Γ (!ε))) (Term.reindex r (endpointSub Γ (!ε)))))
      (pathApp (outputs l r q hl hr q' hl' hr' ε hs F hF)) := by
  exact (outputs_body _ _ _ _ _ _ _ _ _ _ _ _).trans
    ((comparison_body_map f l r q hl hr q' hl' hr' ε hs F hF G hG hf).trans
      (congrArg (Term.map _) (outputs_body l r q hl hr q' hl' hr' ε hs F hF)).symm)

end SquareKit.Cubical.Cartesian.SquareOutputComparison

namespace SquareKit.Cubical.Cartesian.SquareOutputComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (l r : Term (intervalCoefficient A))
    (q : Term (reindex A (NativeSquare.squareBase Γ)))
    (hl : Term.reindex q (intervalSub (endpointSub Γ false)) = l)
    (hr : Term.reindex q (intervalSub (endpointSub Γ true)) = r)
    (q' : Term (reindex A (NativeSquare.squareBase Γ)))
    (hl' : Term.reindex q' (intervalSub (endpointSub Γ false)) = l)
    (hr' : Term.reindex q' (intervalSub (endpointSub Γ true)) = r)
    (ε : Bool)
    (hs : Term.reindex q (endpointSub (total (interval Γ)) ε) =
      Term.reindex q' (endpointSub (total (interval Γ)) ε))
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (p : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ)
      (ρ : Term (interval Ξ)) (c : OpenBox (reindex A p) φ ρ),
      G.fill p φ ρ (c.map (Functor.whiskerLeft p.mapElements f)) =
        Term.map (Functor.whiskerLeft p.mapElements f) (F.fill p φ ρ c))

include hf in
theorem outputs_square_map :
    RelativeComparison.squareBody (outputs
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) l)
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) r)
      (Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f) q)
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hl)
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hr)
      (Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f) q')
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hl')
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hr') ε
      (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) hs) G hG) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f)
      (RelativeComparison.squareBody (outputs l r q hl hr q' hl' hr' ε hs F hF)) := by
  exact congrArg (fun t => pathApp (Term.map
    (EquivalenceFamilies.homogeneousReindexIso B
      (Term.map f (Term.reindex l (endpointSub Γ (!ε))))
      (Term.map f (Term.reindex r (endpointSub Γ (!ε))))
      (projection (interval Γ))).hom t))
    (outputs_body_map f l r q hl hr q' hl' hr' ε hs F hF G hG hf)

theorem outputs_square_congr
    (Q Q' : Term (reindex A (NativeSquare.squareBase Γ)))
    (hQ : q = Q) (hQ' : q' = Q')
    (hL : Term.reindex Q (intervalSub (endpointSub Γ false)) = l)
    (hR : Term.reindex Q (intervalSub (endpointSub Γ true)) = r)
    (hL' : Term.reindex Q' (intervalSub (endpointSub Γ false)) = l)
    (hR' : Term.reindex Q' (intervalSub (endpointSub Γ true)) = r)
    (hS : Term.reindex Q (endpointSub (total (interval Γ)) ε) =
      Term.reindex Q' (endpointSub (total (interval Γ)) ε)) :
    RelativeComparison.squareBody (outputs l r q hl hr q' hl' hr' ε hs F hF) =
    RelativeComparison.squareBody (outputs l r Q hL hR Q' hL' hR' ε hS F hF) := by
  cases hQ
  cases hQ'
  rfl

end SquareKit.Cubical.Cartesian.SquareOutputComparison

namespace SquareKit.Cubical.Cartesian.PathMapCoherence
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
    (f : A ⟶ B) {a b c : Term A}
    (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
noncomputable def concatSquareRaw : Term (reindex B
    (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) := by
  let π := projection (interval Γ)
  let k := Functor.whiskerLeft π.mapElements f
  let p' := homogeneousPathMap f p
  let q' := homogeneousPathMap f q
  let l := Term.reindex a π
  let l' := Term.reindex (Term.map f a) π
  let h := (pathApp_one p).trans (pathApp_zero q).symm
  let h' := (pathApp_one p').trans (pathApp_zero q').symm
  let z := NativeSquare.fill FA false l (pathApp q) (pathApp p) (pathApp_zero p) h
  let z₀ := Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f) z
  let z₁ := NativeSquare.fill FB false l' (pathApp q') (pathApp p') (pathApp_zero p') h'
  have hl₀ : Term.reindex z₀ (intervalSub (endpointSub Γ false)) = l' :=
    congrArg (Term.map k) (NativeSquare.fill_left FA hFA false l (pathApp q) (pathApp p) (pathApp_zero p) h)
  have hr₀ : Term.reindex z₀ (intervalSub (endpointSub Γ true)) = pathApp q' :=
    congrArg (Term.map k) (NativeSquare.fill_right FA hFA false l (pathApp q) (pathApp p) (pathApp_zero p) h)
  have hs₀ : Term.reindex z₀ (endpointSub (total (interval Γ)) false) = pathApp p' :=
    congrArg (Term.map k) (NativeSquare.fill_source FA hFA false l (pathApp q) (pathApp p) (pathApp_zero p) h)
  have hl₁ := NativeSquare.fill_left FB hFB false l' (pathApp q') (pathApp p') (pathApp_zero p') h'
  have hr₁ := NativeSquare.fill_right FB hFB false l' (pathApp q') (pathApp p') (pathApp_zero p') h'
  have hs₁ := NativeSquare.fill_source FB hFB false l' (pathApp q') (pathApp p') (pathApp_zero p') h'
  let H := SquareOutputComparison.outputs l' (pathApp q') z₀ hl₀ hr₀ z₁ hl₁ hr₁ false
    (hs₀.trans hs₁.symm) FB hFB
  exact RelativeComparison.squareBody H

theorem concat_square_raw : RelativeComparison.squareBody (concat FA hFA FB hFB f p q) =
    concatSquareRaw FA hFA FB hFB f p q := rfl
theorem concatSquareRaw_postmap {C : Family Γ} (g : B ⟶ C) (FC : Filling C) (hFC : FC.Lawful)
    (hg : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ)
      (ρ : Term (interval Ξ)) (b : OpenBox (reindex B s) φ ρ),
      FC.fill s φ ρ (b.map (Functor.whiskerLeft s.mapElements g)) =
        Term.map (Functor.whiskerLeft s.mapElements g) (FB.fill s φ ρ b)) :
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements g)
      (concatSquareRaw FA hFA FB hFB f p q) = concatSquareRaw FA hFA FC hFC (f ≫ g) p q := by
  dsimp only [concatSquareRaw]
  refine (SquareOutputComparison.outputs_square_map g _ _ _ _ _ _ _ _ false _ FB hFB FC hFC hg).symm.trans ?_
  apply SquareOutputComparison.outputs_square_congr
  · rfl
  · exact (NativeSquare.fill_map g false (Term.reindex (Term.map f a) (projection (interval Γ)))
      (pathApp (homogeneousPathMap f q)) (pathApp (homogeneousPathMap f p))
      (pathApp_zero (homogeneousPathMap f p))
      ((pathApp_one (homogeneousPathMap f p)).trans (pathApp_zero (homogeneousPathMap f q)).symm)
      FB FC hg).symm

theorem concatSquareRaw_premap {X : Family Γ} (u : X ⟶ A) (FX : Filling X) (hFX : FX.Lawful)
    (hu : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ)
      (ρ : Term (interval Ξ)) (b : OpenBox (reindex X s) φ ρ),
      FA.fill s φ ρ (b.map (Functor.whiskerLeft s.mapElements u)) =
        Term.map (Functor.whiskerLeft s.mapElements u) (FX.fill s φ ρ b))
    {x y z : Term X} (P : Term (homogeneousPath X x y)) (Q : Term (homogeneousPath X y z)) :
    concatSquareRaw FX hFX FB hFB (u ≫ f) P Q =
      concatSquareRaw FA hFA FB hFB f (homogeneousPathMap u P) (homogeneousPathMap u Q) := by
  dsimp only [concatSquareRaw]
  apply SquareOutputComparison.outputs_square_congr
  · exact congrArg (Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f))
      (NativeSquare.fill_map u false (Term.reindex x (projection (interval Γ)))
        (pathApp Q) (pathApp P) (pathApp_zero P) ((pathApp_one P).trans (pathApp_zero Q).symm)
        FX FA hu).symm
  · rfl

end SquareKit.Cubical.Cartesian.PathMapCoherence


namespace SquareKit.Cubical.Cartesian.DependentLineEndpoint
open CategoryTheory
universe u
variable {Γ Δ : Context.{u}} {A : Family (total (interval Γ))}
    (l r : Term A) (ε : Bool) (b : Term (reindex A (endpointSub Γ ε)))
    (hl : Term.reindex l (endpointSub Γ ε) = b)
    (hr : Term.reindex r (endpointSub Γ ε) = b)
    (F : Filling A) (hF : F.Lawful) (σ : Δ ⟶ Γ)
include hF in
theorem filling_reindex :
    filling (Term.reindex l (intervalSub σ)) (Term.reindex r (intervalSub σ)) ε
      (Term.reindex b σ) (congrArg (fun t => Term.reindex t σ) hl)
      (congrArg (fun t => Term.reindex t σ) hr) (F.reindex (intervalSub σ)) =
    Term.reindex (filling l r ε b hl hr F) (intervalSub (intervalSub σ)) := by
  exact hF.uniform (NativeSquare.vertical Γ) (NativeSquare.sides Γ)
    (endpoint (total (interval Γ)) ε) (box l r ε b hl hr) (intervalSub σ)
include hF in
theorem opposite_reindex :
    opposite (Term.reindex l (intervalSub σ)) (Term.reindex r (intervalSub σ)) ε
      (Term.reindex b σ) (congrArg (fun t => Term.reindex t σ) hl)
      (congrArg (fun t => Term.reindex t σ) hr) (F.reindex (intervalSub σ)) =
    Term.reindex (opposite l r ε b hl hr F) (intervalSub σ) :=
  congrArg (fun t => Term.reindex t (endpointSub (total (interval Δ)) (!ε)))
    (filling_reindex l r ε b hl hr F hF σ)
end SquareKit.Cubical.Cartesian.DependentLineEndpoint
namespace SquareKit.Cubical.Cartesian.SquareOutputComparison
open CategoryTheory
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ}
    (l r : Term (intervalCoefficient A))
    (q : Term (reindex A (NativeSquare.squareBase Γ)))
    (hl : Term.reindex q (intervalSub (endpointSub Γ false)) = l)
    (hr : Term.reindex q (intervalSub (endpointSub Γ true)) = r)
    (q' : Term (reindex A (NativeSquare.squareBase Γ)))
    (hl' : Term.reindex q' (intervalSub (endpointSub Γ false)) = l)
    (hr' : Term.reindex q' (intervalSub (endpointSub Γ true)) = r)
    (ε : Bool)
    (hs : Term.reindex q (endpointSub (total (interval Γ)) ε) =
      Term.reindex q' (endpointSub (total (interval Γ)) ε))
    (F : Filling A) (hF : F.Lawful) (σ : Δ ⟶ Γ)
theorem outputs_square_reindex :
    RelativeComparison.squareBody (outputs
      (Term.reindex l (intervalSub σ)) (Term.reindex r (intervalSub σ))
      (Term.reindex q (intervalSub (intervalSub σ)))
      (congrArg (fun t => Term.reindex t (intervalSub σ)) hl)
      (congrArg (fun t => Term.reindex t (intervalSub σ)) hr)
      (Term.reindex q' (intervalSub (intervalSub σ)))
      (congrArg (fun t => Term.reindex t (intervalSub σ)) hl')
      (congrArg (fun t => Term.reindex t (intervalSub σ)) hr') ε
      (congrArg (fun t => Term.reindex t (intervalSub σ)) hs) (F.reindex σ) (hF.reindex σ)) =
    Term.reindex (RelativeComparison.squareBody (outputs l r q hl hr q' hl' hr' ε hs F hF))
      (intervalSub (intervalSub σ)) := by
  let τ := intervalSub σ
  let ππ := projection (interval (total (interval Γ))) ≫ projection (interval Γ)
  let K := pathFilling (F.reindex ππ) (hF.reindex _) l r
  have hK := pathFilling_lawful (F.reindex ππ) (hF.reindex _) l r
  let L := pathFilling ((F.reindex ππ).reindex (intervalSub τ)) ((hF.reindex ππ).reindex _)
    (Term.reindex l τ) (Term.reindex r τ)
  have hL := pathFilling_lawful ((F.reindex ππ).reindex (intervalSub τ)) ((hF.reindex ππ).reindex _)
    (Term.reindex l τ) (Term.reindex r τ)
  let e := (pathReindexIso (reindex A ππ) l r τ).hom
  have he : ∀ {Ξ : Context.{u}} (p : total (interval Ξ) ⟶ total (interval Δ)) (φ : Subcontext Ξ)
      (ρ : Term (interval Ξ)) (b : OpenBox (reindex (reindex (homogeneousPath (intervalCoefficient A) l r) τ) p) φ ρ),
      L.fill p φ ρ (b.map (Functor.whiskerLeft p.mapElements e)) =
        Term.map (Functor.whiskerLeft p.mapElements e) ((K.reindex τ).fill p φ ρ b) :=
    fun p φ ρ b => pathFilling_reindex_family (F.reindex ππ) (hF.reindex _) l r τ p φ ρ b
  have hm := DependentLineEndpoint.comparison_body_map e
    (Term.reindex (line l r q hl hr) τ) (Term.reindex (line l r q' hl' hr') τ) ε
    (Term.reindex (Term.reindex (line l r q hl hr) (endpointSub Γ ε)) σ) rfl
    (congrArg (fun t => Term.reindex t σ) (source_eq l r q hl hr q' hl' hr' ε hs).symm)
    (K.reindex τ) (hK.reindex _) L hL he
  have hn := DependentLineEndpoint.opposite_reindex
    (line l r q hl hr) (line l r q' hl' hr') ε
    (Term.reindex (line l r q hl hr) (endpointSub Γ ε)) rfl
    (source_eq l r q hl hr q' hl' hr' ε hs).symm K hK σ
  change DependentLineEndpoint.opposite _ _ _ _ _ _ L =
    Term.map _ (DependentLineEndpoint.opposite _ _ _ _ _ _ (K.reindex τ)) at hm
  have hc := hm.trans (congrArg (Term.map _) hn)
  have ho := outputs_body (Term.reindex l (intervalSub σ)) (Term.reindex r (intervalSub σ))
      (Term.reindex q (intervalSub (intervalSub σ)))
      (congrArg (fun t => Term.reindex t (intervalSub σ)) hl)
      (congrArg (fun t => Term.reindex t (intervalSub σ)) hr)
      (Term.reindex q' (intervalSub (intervalSub σ)))
      (congrArg (fun t => Term.reindex t (intervalSub σ)) hl')
      (congrArg (fun t => Term.reindex t (intervalSub σ)) hr') ε
      (congrArg (fun t => Term.reindex t (intervalSub σ)) hs) (F.reindex σ) (hF.reindex σ)
  have hi := outputs_body l r q hl hr q' hl' hr' ε hs F hF
  apply Term.ext
  intro x
  let y := (projection (interval (total (interval Δ)))).mapElements.obj x
  let z := (intervalSub (intervalSub σ)).mapElements.obj x
  let w := (projection (interval (total (interval Γ)))).mapElements.obj z
  let y₀ := (projection (interval Δ)).mapElements.obj y
  let yε := (endpointSub Δ (!ε)).mapElements.obj y₀
  let w₀ := (projection (interval Γ)).mapElements.obj w
  exact (congrArg (fun t => (t.val y).val.val (𝟙 y₀) x.val.2) ho).trans
    ((congrArg (fun t => (t.val y).val.val (𝟙 yε) x.val.2) hc).trans
      (congrArg (fun t => (t.val w).val.val (𝟙 w₀) z.val.2) hi).symm)
end SquareKit.Cubical.Cartesian.SquareOutputComparison
namespace SquareKit.Cubical.Cartesian.PathMapCoherence
open CategoryTheory
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ}
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
    (f : A ⟶ B) {a b c : Term A}
    (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (σ : Δ ⟶ Γ)
theorem concatSquareRaw_reindex :
    concatSquareRaw (FA.reindex σ) (hFA.reindex σ) (FB.reindex σ) (hFB.reindex σ)
      (Functor.whiskerLeft σ.mapElements f) (homogeneousReindex p σ) (homogeneousReindex q σ) =
    Term.reindex (concatSquareRaw FA hFA FB hFB f p q) (intervalSub (intervalSub σ)) := by
  dsimp only [concatSquareRaw]
  refine Eq.trans ?_ (SquareOutputComparison.outputs_square_reindex _ _ _ _ _ _ _ _ false _ FB hFB σ)
  apply SquareOutputComparison.outputs_square_congr
  · exact congrArg (Term.map (Functor.whiskerLeft (NativeSquare.squareBase Δ).mapElements
      (Functor.whiskerLeft σ.mapElements f)))
      (NativeSquare.fill_reindex FA hFA false (Term.reindex a (projection (interval Γ)))
        (pathApp q) (pathApp p) (pathApp_zero p) ((pathApp_one p).trans (pathApp_zero q).symm) σ)
  · exact NativeSquare.fill_reindex FB hFB false
      (Term.reindex (Term.map f a) (projection (interval Γ)))
      (pathApp (homogeneousPathMap f q)) (pathApp (homogeneousPathMap f p))
      (pathApp_zero (homogeneousPathMap f p))
      ((pathApp_one (homogeneousPathMap f p)).trans (pathApp_zero (homogeneousPathMap f q)).symm) σ
end SquareKit.Cubical.Cartesian.PathMapCoherence
