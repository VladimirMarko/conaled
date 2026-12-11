import SquareKit.Internal.Cubical.NativeTwoPathBody
import SquareKit.Internal.Cubical.RelativeFillingComparison
import SquareKit.Internal.Cubical.DependentTransportComposition

set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.SelectedPathTransport
open CategoryTheory
universe u
variable {Γ : Context.{u}} {B C : Family (total (interval Γ))}
    (f : B ⟶ C)
    (l : Term (reindex B (endpointSub Γ false)))
    (r : Term (reindex B (endpointSub Γ true)))

theorem map_body (p : Term (path B l r)) :
    pathApp (Term.map (map f l r) p) = Term.map f (pathApp p) := rfl

theorem map_reindex {Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft σ.mapElements (map f l r) ≫
      (pathReindexIso C
        (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements f) l)
        (Term.map (Functor.whiskerLeft (endpointSub Γ true).mapElements f) r) σ).hom =
    (pathReindexIso B l r σ).hom ≫
      map (Functor.whiskerLeft (liftSub (interval Γ) σ).mapElements f)
        (l.reindex σ) (r.reindex σ) := by
  ext x p
  rfl

end SquareKit.Cubical.Presheaf.SelectedPathTransport



namespace SquareKit.Cubical.Presheaf.DependentPathMapping
open CategoryTheory SelectedPathTransport
universe u
variable {Γ : Context.{u}}
    {B C : Family (total (interval (total (interval Γ))))}
    (f : B ⟶ C) (F : Filling B) (G : Filling C) (hF : F.Lawful) (hG : G.Lawful)
    (l : Term (reindex B (endpointSub (total (interval Γ)) false)))
    (r : Term (reindex B (endpointSub (total (interval Γ)) true)))
    (p : Term (reindex (path B l r) (endpointSub Γ false)))

/-- Compare actual dependent square lifts through a family map. -/
noncomputable def squareComparison : Term (homogeneousPath
    (path C
      (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements f) l)
      (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements f) r))
    (Term.map (map f l r) (NativeTransportComposition.squareLift F hF l r p))
    (NativeTransportComposition.squareLift G hG
      (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements f) l)
      (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements f) r)
      (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements (map f l r)) p))) :=
  RelativeFillingComparison.mappedFillers (map f l r)
    (pathFilling F hF l r)
    (pathFilling G hG
      (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements f) l)
      (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements f) r))
    (pathFilling_lawful F hF l r) (pathFilling_lawful G hG _ _)
    (Cofibration.bot Γ) (OpenBox.empty _ p)

/-- Restrict the square comparison to its upper dependent paths. -/
noncomputable def topComparison :=
  homogeneousPathMap (pathReindexIso C
    (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements f) l)
    (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements f) r)
    (endpointSub Γ true)).hom
    (homogeneousReindex (squareComparison f F G hF hG l r p) (endpointSub Γ true))

end SquareKit.Cubical.Presheaf.DependentPathMapping

namespace SquareKit.Cubical.Presheaf.NativeConcat
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ)
      (c : OpenBox (reindex A s) φ),
      G.fill s φ (c.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ c))
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))

def mapLine : line (a := a) q ⟶ line (a := Term.map f a) (homogeneousPathMap f q) :=
  SelectedPathTransport.map (Functor.whiskerLeft
    (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f)
    (a.reindex (projection (interval Γ))) (pathApp q)

theorem initial_map :
    Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements (mapLine (a := a) f q))
      (Term.map (startIso q).inv p) =
    Term.map (startIso (homogeneousPathMap f q)).inv (homogeneousPathMap f p) := by
  apply Term.map_injective_of_iso (startIso (homogeneousPathMap f q))
  apply pathApp_injective
  have h := (startIso_app q (Term.map (startIso q).inv p)).symm.trans
    (congrArg pathApp (Term.map_iso_roundtrip (startIso q).symm p))
  exact (startIso_app (homogeneousPathMap f q) _).trans
    ((congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)) h).trans
      (congrArg pathApp (Term.map_iso_roundtrip
        (startIso (homogeneousPathMap f q)).symm (homogeneousPathMap f p))).symm)

include hf in
theorem squarePath_map :
    squarePath G hG (homogeneousPathMap f p) (homogeneousPathMap f q) =
      Term.map (mapLine (a := a) f q) (squarePath F hF p q) := by
  let ππ := projection (interval (total (interval Γ))) ≫ projection (interval Γ)
  let t := Term.map (startIso q).inv p
  let K := filling (a := Term.map f a) (homogeneousPathMap f q) G hG
  have hm := SelectedPathTransport.filling_map (Functor.whiskerLeft ππ.mapElements f)
    (F.reindex ππ) (hF.reindex _) (G.reindex ππ) (hG.reindex _)
    (fun s φ c => hf (s ≫ ππ) φ c)
    (a.reindex (projection (interval Γ))) (pathApp q) (𝟙 _) (Cofibration.bot Γ)
    (OpenBox.empty (line (a := a) q) t)
  have hb := congrArg (K.fill (𝟙 _) (Cofibration.bot Γ))
    (OpenBox.map_empty (mapLine (a := a) f q) t).symm
  have hi := congrArg (IntervalTransport.forward K (𝟙 Γ)) (initial_map f p q).symm
  exact hi.trans (hb.trans hm)

include hf in
theorem square_map :
    square G hG (homogeneousPathMap f p) (homogeneousPathMap f q) =
      Term.map (Functor.whiskerLeft
        (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f)
        (square F hF p q) := congrArg pathApp (squarePath_map f F hF G hG hf p q)

include hf in
theorem concat_map : homogeneousConcat G hG (homogeneousPathMap f p) (homogeneousPathMap f q) =
    homogeneousPathMap f (homogeneousConcat F hF p q) := by
  apply pathApp_injective
  have h := congrArg (fun t => t.reindex
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true))) (square_map f F hF G hG hf p q)
  exact (square_one G hG (homogeneousPathMap f p) (homogeneousPathMap f q)).symm.trans
    (h.trans (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f))
      (square_one F hF p q)))

end SquareKit.Cubical.Presheaf.NativeConcat

namespace SquareKit.Cubical.Presheaf.DependentPathMapping
open CategoryTheory SelectedPathTransport
universe u
variable {Γ : Context.{u}} {B C : Family (total (interval (total (interval Γ))))}
    (f : B ⟶ C) (F : Filling B) (G : Filling C) (hF : F.Lawful) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ total (interval (total (interval Γ))))
      (φ : Cofibration Ξ) (c : OpenBox (reindex B s) φ),
      G.fill s φ (c.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ c))
    (l : Term (reindex B (endpointSub (total (interval Γ)) false)))
    (r : Term (reindex B (endpointSub (total (interval Γ)) true)))
    (p : Term (reindex (path B l r) (endpointSub Γ false)))

include hf in
theorem squareLift_map : NativeTransportComposition.squareLift G hG
    (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements f) l)
    (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements f) r)
    (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements (map f l r)) p) =
    Term.map (map f l r) (NativeTransportComposition.squareLift F hF l r p) := by
  have hb := congrArg ((pathFilling G hG
    (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements f) l)
    (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements f) r)).fill
    (𝟙 _) (Cofibration.bot Γ)) (OpenBox.map_empty (map f l r) p).symm
  exact hb.trans (filling_map f F hF G hG hf l r (𝟙 _) (Cofibration.bot Γ) (OpenBox.empty _ p))

include hf in
theorem squareTop_body_map : pathApp (NativeTransportComposition.squareTop G hG
    (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements f) l)
    (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements f) r)
    (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements (map f l r)) p)) =
    Term.map (Functor.whiskerLeft
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)).mapElements f)
      (pathApp (NativeTransportComposition.squareTop F hF l r p)) := by
  exact congrArg (fun t => pathApp (Term.map (pathReindexIso C
    (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements f) l)
    (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements f) r)
    (endpointSub Γ true)).hom (t.reindex (endpointSub Γ true))))
    (squareLift_map f F G hF hG hf l r p)

end SquareKit.Cubical.Presheaf.DependentPathMapping

namespace SquareKit.Cubical.Presheaf.DependentPathMapping
open CategoryTheory SelectedPathTransport
universe u
variable {Γ : Context.{u}} {B C : Family (total (interval (total (interval Γ))))}
    (f : B ⟶ C) (F : Filling B) (G : Filling C) (hF : F.Lawful) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ total (interval (total (interval Γ))))
      (φ : Cofibration Ξ) (c : OpenBox (reindex B s) φ),
      G.fill s φ (c.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ c))
    (l : Term (reindex B (endpointSub (total (interval Γ)) false)))
    (r : Term (reindex B (endpointSub (total (interval Γ)) true)))
    (z : Term (reindex B (liftSub (interval (total (interval Γ))) (endpointSub Γ false))))
    (h₀ : z.reindex (endpointSub Γ false) = l.reindex (endpointSub Γ false))
    (h₁ : z.reindex (endpointSub Γ true) = r.reindex (endpointSub Γ false))

include hf in
theorem squareTopOfSection_body_map : pathApp (NativeTransportComposition.squareTopOfSection G hG
    (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements f) l)
    (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements f) r)
    (Term.map (Functor.whiskerLeft (liftSub (interval (total (interval Γ))) (endpointSub Γ false)).mapElements f) z)
    (congrArg (Term.map (Functor.whiskerLeft
      (endpointSub Γ false ≫ liftSub (interval (total (interval Γ))) (endpointSub Γ false)).mapElements f)) h₀)
    (congrArg (Term.map (Functor.whiskerLeft
      (endpointSub Γ true ≫ liftSub (interval (total (interval Γ))) (endpointSub Γ false)).mapElements f)) h₁)) =
    Term.map (Functor.whiskerLeft
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)).mapElements f)
      (pathApp (NativeTransportComposition.squareTopOfSection F hF l r z h₀ h₁)) := by
  let l' := Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements f) l
  let r' := Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements f) r
  let z' := Term.map (Functor.whiskerLeft
    (liftSub (interval (total (interval Γ))) (endpointSub Γ false)).mapElements f) z
  have h₀' : z'.reindex (endpointSub Γ false) = l'.reindex (endpointSub Γ false) :=
    congrArg (Term.map (Functor.whiskerLeft
      (endpointSub Γ false ≫ liftSub (interval (total (interval Γ))) (endpointSub Γ false)).mapElements f)) h₀
  have h₁' : z'.reindex (endpointSub Γ true) = r'.reindex (endpointSub Γ false) :=
    congrArg (Term.map (Functor.whiskerLeft
      (endpointSub Γ true ≫ liftSub (interval (total (interval Γ))) (endpointSub Γ false)).mapElements f)) h₁
  let p := Term.map (pathReindexIso B l r (endpointSub Γ false)).inv (pathLam z h₀ h₁)
  let p' := Term.map (pathReindexIso C l' r' (endpointSub Γ false)).inv (pathLam z' h₀' h₁')
  have hi : Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements (map f l r)) p = p' := by
    apply Term.map_injective_of_iso (pathReindexIso C l' r' (endpointSub Γ false))
    apply pathApp_injective
    exact (congrArg pathApp (reindex_inverse_map f l r (endpointSub Γ false) (pathLam z h₀ h₁))).trans
      (congrArg pathApp (Term.map_iso_roundtrip (pathReindexIso C l' r' (endpointSub Γ false)).symm
        (pathLam z' h₀' h₁'))).symm
  exact (congrArg (fun t => pathApp (NativeTransportComposition.squareTop G hG l' r' t)) hi.symm).trans
    (squareTop_body_map f F G hF hG hf l r p)

end SquareKit.Cubical.Presheaf.DependentPathMapping

namespace SquareKit.Cubical.Presheaf.DependentPathMapping
open CategoryTheory SelectedPathTransport
universe u
variable {Γ : Context.{u}} {B C : Family (total (interval (total (interval Γ))))}
    (f : B ⟶ C) (F : Filling B) (G : Filling C) (hF : F.Lawful) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ total (interval (total (interval Γ))))
      (φ : Cofibration Ξ) (c : OpenBox (reindex B s) φ),
      G.fill s φ (c.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ c))
    (l : Term (reindex B (endpointSub (total (interval Γ)) false)))
    (r : Term (reindex B (endpointSub (total (interval Γ)) true)))
    (z : Term (reindex B (liftSub (interval (total (interval Γ))) (endpointSub Γ false))))
    (h₀ : z.reindex (endpointSub Γ false) = l.reindex (endpointSub Γ false))
    (h₁ : z.reindex (endpointSub Γ true) = r.reindex (endpointSub Γ false))

include hf in
theorem squareTopOfSection_body_map_congr
    (l' : Term (reindex C (endpointSub (total (interval Γ)) false)))
    (r' : Term (reindex C (endpointSub (total (interval Γ)) true)))
    (z' : Term (reindex C (liftSub (interval (total (interval Γ))) (endpointSub Γ false))))
    (h₀' : z'.reindex (endpointSub Γ false) = l'.reindex (endpointSub Γ false))
    (h₁' : z'.reindex (endpointSub Γ true) = r'.reindex (endpointSub Γ false))
    (hl : Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements f) l = l')
    (hr : Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements f) r = r')
    (hz : Term.map (Functor.whiskerLeft
      (liftSub (interval (total (interval Γ))) (endpointSub Γ false)).mapElements f) z = z') :
    pathApp (NativeTransportComposition.squareTopOfSection G hG l' r' z' h₀' h₁') =
    Term.map (Functor.whiskerLeft
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)).mapElements f)
      (pathApp (NativeTransportComposition.squareTopOfSection F hF l r z h₀ h₁)) := by
  cases hl
  cases hr
  cases hz
  exact squareTopOfSection_body_map f F G hF hG hf l r z h₀ h₁

end SquareKit.Cubical.Presheaf.DependentPathMapping

namespace SquareKit.Cubical.Presheaf.RelativeFillingComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family (total (interval Γ))}
    (e : A ⟶ B) (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (he : ∀ {Ξ : Context.{u}} (q : total (interval Ξ) ⟶ total (interval Γ)) (ψ : Cofibration Ξ)
      (c : OpenBox (reindex A q) ψ),
      G.fill q ψ (c.map (Functor.whiskerLeft q.mapElements e)) =
        Term.map (Functor.whiskerLeft q.mapElements e) (F.fill q ψ c))
    (φ : Cofibration Γ) (s t : Term A)
    (hs : ∀ x, (φ.reindex (projection (interval Γ))).Full x → s.val x = t.val x)
    (h : s.reindex (endpointSub Γ false) = t.reindex (endpointSub Γ false))

private theorem box_map :
    (box φ s t hs h).map (SelectedPathTransport.map
      (Functor.whiskerLeft (projection (interval (total (interval Γ)))).mapElements e) s t) =
    box φ (Term.map e s) (Term.map e t)
      (fun x hx => congrArg (e.app x) (hs x hx))
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements e)) h) := by
  apply OpenBox.ext
  · apply PartialSection.ext
    intro x hx
    apply Subtype.ext
    apply PiElement.ext
    intro y f r
    rfl
  · apply Term.ext
    intro x
    apply Subtype.ext
    apply PiElement.ext
    intro y f r
    rfl

include he in
/-- Primitive filling preservation maps the entire relative comparison. -/
theorem comparison_body_map : pathApp (comparison φ (Term.map e s) (Term.map e t)
      (fun x hx => congrArg (e.app x) (hs x hx))
      (congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements e)) h) G hG) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ)))).mapElements e)
      (pathApp (comparison φ s t hs h F hF)) := by
  let π := projection (interval (total (interval Γ)))
  have hm := SelectedPathTransport.filling_map (Functor.whiskerLeft π.mapElements e)
    (F.reindex π) (hF.reindex _) (G.reindex π) (hG.reindex _)
    (fun q ψ c => he (q ≫ π) ψ c) s t (𝟙 _) φ (box φ s t hs h)
  have hb := congrArg ((pathFilling (G.reindex π) (hG.reindex _)
    (Term.map e s) (Term.map e t)).fill (𝟙 _) φ) (box_map e φ s t hs h)
  exact congrArg pathApp (hb.symm.trans hm)

end SquareKit.Cubical.Presheaf.RelativeFillingComparison

namespace SquareKit.Cubical.Presheaf.NativeConcat
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))

noncomputable def mappedSquareComparison :=
  RelativeFillingComparison.mappedFillers (mapLine (a := a) f q)
    (filling (a := a) q F hF) (filling (a := Term.map f a) (homogeneousPathMap f q) G hG)
    (pathFilling_lawful _ (hF.reindex _) _ _) (pathFilling_lawful _ (hG.reindex _) _ _)
    (Cofibration.bot Γ) (OpenBox.empty _ (Term.map (startIso q).inv p))

theorem mappedSquareComparison_zero :
    (pathApp (mappedSquareComparison f F hF G hG p q)).reindex
      (endpointSub (total (interval Γ)) false) =
    Term.map (mapLine (a := a) f q) (squarePath F hF p q) := pathApp_zero _

theorem mappedSquareComparison_one :
    (pathApp (mappedSquareComparison f F hF G hG p q)).reindex
      (endpointSub (total (interval Γ)) true) =
    squarePath G hG (homogeneousPathMap f p) (homogeneousPathMap f q) := by
  have hb := (OpenBox.map_empty (mapLine (a := a) f q) (Term.map (startIso q).inv p)).trans
    (congrArg (OpenBox.empty (line (a := Term.map f a) (homogeneousPathMap f q)))
      (initial_map f p q))
  exact (pathApp_one _).trans (congrArg
    ((filling (a := Term.map f a) (homogeneousPathMap f q) G hG).fill
      (𝟙 _) (Cofibration.bot Γ)) hb)

theorem finish_map (t : Term (reindex (line (a := a) q) (endpointSub Γ true))) :
    Term.map (finishIso (homogeneousPathMap f q)).hom
      (Term.map (Functor.whiskerLeft (endpointSub Γ true).mapElements (mapLine (a := a) f q)) t) =
    homogeneousPathMap f (Term.map (finishIso q).hom t) := by
  apply pathApp_injective
  exact (finishIso_app (homogeneousPathMap f q) _).trans
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f))
      (finishIso_app q t)).symm

theorem finish_square : Term.map (finishIso q).hom
    ((squarePath F hF p q).reindex (endpointSub Γ true)) = homogeneousConcat F hF p q :=
  congrArg (Term.map (finishIso q).hom) (IntervalTransport.map_section (filling q F hF)
    (pathFilling_lawful _ (hF.reindex _) _ _) (Term.map (startIso q).inv p)).symm

noncomputable def mappedConcatRaw := homogeneousPathMap (finishIso (homogeneousPathMap f q)).hom
  (homogeneousReindex (mappedSquareComparison f F hF G hG p q) (endpointSub Γ true))

theorem mappedConcatRaw_zero :
    (pathApp (mappedConcatRaw f F hF G hG p q)).reindex (endpointSub Γ false) =
    homogeneousPathMap f (homogeneousConcat F hF p q) :=
  (pathApp_zero _).trans ((finish_map f q ((squarePath F hF p q).reindex (endpointSub Γ true))).trans
    (congrArg (homogeneousPathMap f) (finish_square F hF p q)))

theorem mappedConcatRaw_one :
    (pathApp (mappedConcatRaw f F hF G hG p q)).reindex (endpointSub Γ true) =
    homogeneousConcat G hG (homogeneousPathMap f p) (homogeneousPathMap f q) := by
  have h := congrArg (fun t => Term.map (finishIso (homogeneousPathMap f q)).hom
    (t.reindex (endpointSub Γ true)))
    ((pathApp_one (mappedSquareComparison f F hF G hG p q)).symm.trans
      (mappedSquareComparison_one f F hF G hG p q))
  exact (pathApp_one _).trans (h.trans
    (finish_square G hG (homogeneousPathMap f p) (homogeneousPathMap f q)))

noncomputable def mappedConcat : Term (homogeneousPath
    (homogeneousPath B (Term.map f a) (Term.map f c))
    (homogeneousPathMap f (homogeneousConcat F hF p q))
    (homogeneousConcat G hG (homogeneousPathMap f p) (homogeneousPathMap f q))) :=
  pathLam (pathApp (mappedConcatRaw f F hF G hG p q))
    (mappedConcatRaw_zero f F hF G hG p q) (mappedConcatRaw_one f F hF G hG p q)

end SquareKit.Cubical.Presheaf.NativeConcat

namespace SquareKit.Cubical.Presheaf.NativeConcat
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))

noncomputable def comparisonCube : Term (reindex B
    (projection (interval (total (interval (total (interval Γ)))) ) ≫
      projection (interval (total (interval Γ))) ≫ projection (interval Γ))) :=
  pathApp (Term.map (pathReindexIso
    (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    ((Term.map f a).reindex (projection (interval Γ))) (pathApp (homogeneousPathMap f q))
    (projection (interval (total (interval Γ))))).hom
    (pathApp (mappedSquareComparison f F hF G hG p q)))

theorem comparisonCube_left : (comparisonCube f F hF G hG p q).reindex
    (endpointSub (total (interval (total (interval Γ)))) false) =
    (Term.map f a).reindex (projection (interval (total (interval Γ))) ≫ projection (interval Γ)) :=
  pathApp_zero _

theorem comparisonCube_right : (comparisonCube f F hF G hG p q).reindex
    (endpointSub (total (interval (total (interval Γ)))) true) =
    (pathApp (homogeneousPathMap f q)).reindex (projection (interval (total (interval Γ)))) :=
  pathApp_one _

theorem comparisonCube_zero : (comparisonCube f F hF G hG p q).reindex
    (liftSub (interval (total (interval (total (interval Γ)))))
      (endpointSub (total (interval Γ)) false)) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f)
      (square F hF p q) := by
  exact congrArg pathApp (mappedSquareComparison_zero f F hF G hG p q)

theorem comparisonCube_one : (comparisonCube f F hF G hG p q).reindex
    (liftSub (interval (total (interval (total (interval Γ)))))
      (endpointSub (total (interval Γ)) true)) =
    square G hG (homogeneousPathMap f p) (homogeneousPathMap f q) := by
  exact congrArg pathApp (mappedSquareComparison_one f F hF G hG p q)

private theorem cast_body {Ξ Δ : Context.{u}} {X : Family Ξ} {a b c : Term X}
    (h : b = c) (σ : Δ ⟶ Ξ) (s : Term (reindex (homogeneousPath X a b) σ)) :
    pathApp (Term.map (EquivalenceFamilies.homogeneousReindexIso X a c σ).hom
      (Term.map (Functor.whiskerLeft σ.mapElements
        (eqToIso (congrArg (homogeneousPath X a) h)).hom) s)) =
    pathApp (Term.map (EquivalenceFamilies.homogeneousReindexIso X a b σ).hom s) := by
  cases h
  rfl

theorem comparisonCube_top : (comparisonCube f F hF G hG p q).reindex
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))) =
    RelativeComparison.squareBody (mappedConcat f F hF G hG p q) := by
  exact (cast_body (pathApp_one (homogeneousPathMap f q)) (projection (interval Γ))
    (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
      (endpointIso (homogeneousPathMap f q) true).hom)
      (pathApp (homogeneousReindex (mappedSquareComparison f F hF G hG p q)
        (endpointSub Γ true))))).symm

theorem comparisonCube_cap : (comparisonCube f F hF G hG p q).reindex
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ false))) =
    (pathApp (homogeneousPathMap f p)).reindex
      (liftSub (interval Γ) (projection (interval Γ))) := by
  apply Term.ext
  intro w
  rcases w with @⟨I, ⟨⟨γ, j⟩, i⟩⟩
  let z := Γ.elementsMk I γ
  let y := (endpointSub Γ false).mapElements.obj z
  let v := (total (interval Γ)).elementsMk I ⟨γ, i⟩
  have hc := RelativeFillingComparison.mappedFillers_cap (mapLine (a := a) f q)
    (filling (a := a) q F hF) (filling (a := Term.map f a) (homogeneousPathMap f q) G hG)
    (pathFilling_lawful _ (hF.reindex _) _ _) (pathFilling_lawful _ (hG.reindex _) _ _)
    (Cofibration.bot Γ) (OpenBox.empty _ (Term.map (startIso q).inv p)) z j
  have hd := congrArg (fun t => t.val.val (𝟙 y) i) hc
  have hb := (startIso_app q (Term.map (startIso q).inv p)).symm.trans
    (congrArg pathApp (Term.map_iso_roundtrip (startIso q).symm p))
  exact hd.trans (congrArg (f.app z) (congrArg (fun t => t.val v) hb))

end SquareKit.Cubical.Presheaf.NativeConcat

namespace SquareKit.Cubical.Presheaf.NativeConcat
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ)
      (c : OpenBox (reindex A s) φ),
      G.fill s φ (c.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ c))
    {a b c : Term A} (q : Term (homogeneousPath A b c))

include hf in
theorem mapLine_filling {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ total (interval Γ))
    (φ : Cofibration Ξ) (box : OpenBox (reindex (line (a := a) q) s) φ) :
    (filling (a := Term.map f a) (homogeneousPathMap f q) G hG).fill s φ
      (box.map (Functor.whiskerLeft s.mapElements (mapLine (a := a) f q))) =
    Term.map (Functor.whiskerLeft s.mapElements (mapLine (a := a) f q))
      ((filling (a := a) q F hF).fill s φ box) := by
  let ππ := projection (interval (total (interval Γ))) ≫ projection (interval Γ)
  exact SelectedPathTransport.filling_map (Functor.whiskerLeft ππ.mapElements f)
    (F.reindex ππ) (hF.reindex _) (G.reindex ππ) (hG.reindex _)
    (fun k ψ b => hf (k ≫ ππ) ψ b) (a.reindex (projection (interval Γ))) (pathApp q) s φ box
end SquareKit.Cubical.Presheaf.NativeConcat

namespace SquareKit.Cubical.Presheaf.RelativeFillingComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family (total (interval Γ))}
    (e : A ⟶ B) (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (he : ∀ {Ξ : Context.{u}} (q : total (interval Ξ) ⟶ total (interval Γ)) (ψ : Cofibration Ξ)
      (c : OpenBox (reindex A q) ψ),
      G.fill q ψ (c.map (Functor.whiskerLeft q.mapElements e)) =
        Term.map (Functor.whiskerLeft q.mapElements e) (F.fill q ψ c))
    (φ : Cofibration Γ) (s t : Term A)
    (hs : ∀ x, (φ.reindex (projection (interval Γ))).Full x → s.val x = t.val x)
    (h : s.reindex (endpointSub Γ false) = t.reindex (endpointSub Γ false))
    (s' t' : Term B)
    (hs' : ∀ x, (φ.reindex (projection (interval Γ))).Full x → s'.val x = t'.val x)
    (h' : s'.reindex (endpointSub Γ false) = t'.reindex (endpointSub Γ false))
    (es : s' = Term.map e s) (et : t' = Term.map e t)

include he es et in
theorem comparison_body_map_congr :
    pathApp (comparison φ s' t' hs' h' G hG) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ)))).mapElements e)
      (pathApp (comparison φ s t hs h F hF)) := by
  subst s'
  subst t'
  exact comparison_body_map e F hF G hG he φ s t hs h
end SquareKit.Cubical.Presheaf.RelativeFillingComparison


namespace SquareKit.Cubical.Presheaf.NativeConcat
open CategoryTheory
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (σ : Δ ⟶ Γ)
theorem mappedSquareComparison_body_reindex :
    pathApp (mappedSquareComparison (Functor.whiskerLeft σ.mapElements f)
      (F.reindex σ) (hF.reindex σ) (G.reindex σ) (hG.reindex σ)
      (homogeneousReindex p σ) (homogeneousReindex q σ)) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Δ)))).mapElements
      (lineIso (a := Term.map f a) (homogeneousPathMap f q) σ).hom)
      ((pathApp (mappedSquareComparison f F hF G hG p q)).reindex
        (liftSub (interval (total (interval Γ))) (liftSub (interval Γ) σ))) := by
  let τ := liftSub (interval Γ) σ
  let fσ := Functor.whiskerLeft σ.mapElements f
  let pσ := homogeneousReindex p σ
  let qσ := homogeneousReindex q σ
  let δ := (lineIso (a := Term.map f a) (homogeneousPathMap f q) σ).hom
  let K := filling (a := Term.map f a) (homogeneousPathMap f q) G hG
  let L := filling (a := Term.map fσ (a.reindex σ)) (homogeneousPathMap fσ qσ)
    (G.reindex σ) (hG.reindex σ)
  have hK : K.Lawful := pathFilling_lawful _ (hG.reindex _) _ _
  have hL : L.Lawful := pathFilling_lawful _ ((hG.reindex σ).reindex _) _ _
  have hδ : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ total (interval Δ)) (φ : Cofibration Ξ)
      (box : OpenBox (reindex (reindex (line (a := Term.map f a) (homogeneousPathMap f q)) τ) s) φ),
      L.fill s φ (box.map (Functor.whiskerLeft s.mapElements δ)) =
        Term.map (Functor.whiskerLeft s.mapElements δ) ((K.reindex τ).fill s φ box) :=
    fun s φ box => pathFilling_reindex_family
      (G.reindex (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
      (hG.reindex _) ((Term.map f a).reindex (projection (interval Γ)))
      (pathApp (homogeneousPathMap f q)) τ s φ box
  have hn := RelativeFillingComparison.mappedFillers_body_reindex (mapLine (a := a) f q)
    (filling (a := a) q F hF) K (pathFilling_lawful _ (hF.reindex _) _ _) hK
    (Cofibration.bot Γ) (OpenBox.empty _ (Term.map (startIso q).inv p)) σ
  refine Eq.trans ?_ (congrArg (Term.map (Functor.whiskerLeft
    (projection (interval (total (interval Δ)))).mapElements δ)) hn)
  apply RelativeFillingComparison.comparison_body_map_congr δ (K.reindex τ) (hK.reindex _) L hL hδ
    (Cofibration.bot Δ)
  · have hN := squarePath_reindex F hF p q σ
    have hU := (pathFilling_lawful
      (F.reindex (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
      (hF.reindex _) (a.reindex (projection (interval Γ))) (pathApp q)).uniform (𝟙 _)
      (Cofibration.bot Γ) (OpenBox.empty (line (a := a) q) (Term.map (startIso q).inv p)) σ
    exact (congrArg (Term.map (mapLine (a := a.reindex σ) fσ qσ)) hN).symm.trans
      (congrArg (fun t => Term.map δ
        (Term.map (Functor.whiskerLeft τ.mapElements (mapLine (a := a) f q)) t)) hU).symm
  · have hb := (pathApp_one (mappedSquareComparison fσ (F.reindex σ) (hF.reindex σ)
        (G.reindex σ) (hG.reindex σ) pσ qσ)).symm.trans
      (mappedSquareComparison_one fσ (F.reindex σ) (hF.reindex σ) (G.reindex σ) (hG.reindex σ) pσ qσ)
    have ht := (pathApp_one (mappedSquareComparison f F hF G hG p q)).symm.trans
      (mappedSquareComparison_one f F hF G hG p q)
    have hN := squarePath_reindex G hG (homogeneousPathMap f p) (homogeneousPathMap f q) σ
    have hU := hK.uniform (𝟙 _) (Cofibration.bot Γ)
      ((OpenBox.empty (line (a := a) q) (Term.map (startIso q).inv p)).map (mapLine (a := a) f q)) σ
    exact hb.trans (hN.symm.trans
      ((congrArg (fun t => Term.map δ (t.reindex τ)) ht.symm).trans
        (congrArg (Term.map δ) hU).symm))
theorem comparisonCube_reindex :
    comparisonCube (Functor.whiskerLeft σ.mapElements f)
      (F.reindex σ) (hF.reindex σ) (G.reindex σ) (hG.reindex σ)
      (homogeneousReindex p σ) (homogeneousReindex q σ) =
    (comparisonCube f F hF G hG p q).reindex
      (liftSub (interval (total (interval (total (interval Γ)))))
        (liftSub (interval (total (interval Γ))) (liftSub (interval Γ) σ))) := by
  have h := mappedSquareComparison_body_reindex f F hF G hG p q σ
  apply Term.ext
  intro z
  let w := (projection (interval (total (interval (total (interval Δ)))))).mapElements.obj z
  let v := (projection (interval (total (interval Δ)))).mapElements.obj w
  exact congrArg (fun t => (t.val w).val.val (𝟙 v) z.val.2) h

theorem mappedConcat_square_reindex :
    RelativeComparison.squareBody (mappedConcat (Functor.whiskerLeft σ.mapElements f)
      (F.reindex σ) (hF.reindex σ) (G.reindex σ) (hG.reindex σ)
      (homogeneousReindex p σ) (homogeneousReindex q σ)) =
    (RelativeComparison.squareBody (mappedConcat f F hF G hG p q)).reindex
      (liftSub (interval (total (interval Γ))) (liftSub (interval Γ) σ)) := by
  have h := congrArg (fun t => t.reindex
    (liftSub (interval (total (interval (total (interval Δ)))))
      (liftSub (interval (total (interval Δ))) (endpointSub Δ true))))
    (comparisonCube_reindex f F hF G hG p q σ)
  have hn := comparisonCube_top (Functor.whiskerLeft σ.mapElements f)
    (F.reindex σ) (hF.reindex σ) (G.reindex σ) (hG.reindex σ)
    (homogeneousReindex p σ) (homogeneousReindex q σ)
  have ho := congrArg (fun t => t.reindex
    (liftSub (interval (total (interval Γ))) (liftSub (interval Γ) σ)))
    (comparisonCube_top f F hF G hG p q)
  exact hn.symm.trans (h.trans ho)

end SquareKit.Cubical.Presheaf.NativeConcat
