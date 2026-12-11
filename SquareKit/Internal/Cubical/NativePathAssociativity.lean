import SquareKit.Internal.Cubical.DependentPathMapping
import SquareKit.Internal.Cubical.DependentTransportComposition
import SquareKit.Internal.Cubical.NativeTwoPathBody
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.NativeAssociativity
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    (a : Term A)
abbrev rooted := homogeneousPath (reindex A (projection A))
  (a.reindex (projection A)) (generic A)
noncomputable def filling : Filling (rooted a) :=
  pathFilling (F.reindex (projection (interval (total A)) ≫ projection A))
    (hF.reindex _) (a.reindex (projection A)) (generic A)
theorem filling_lawful : (filling F hF a).Lawful := pathFilling_lawful _ _ _ _
def fiberIso (b : Term A) : NativeTransportComposition.fiber (rooted a) b ≅ homogeneousPath A a b :=
  pathReindexIso _ _ _ (pair (𝟙 Γ) b)
variable {b c : Term A} (q : Term (homogeneousPath A b c))
def lineIso : NativeTransportComposition.line (rooted a) q ≅ NativeConcat.line (a := a) q :=
  pathReindexIso _ _ _ (NativeTransportComposition.lineMap q)
theorem filling_line :
    ((filling F hF a).reindex (NativeTransportComposition.lineMap q)).transport (lineIso a q) =
      NativeConcat.filling (a := a) q F hF :=
  pathFilling_reindex_iso _ _ _ _ _

theorem fiberIso_congr {v w : Term A} (h : v = w) :
    eqToHom (congrArg (NativeTransportComposition.fiber (rooted a)) h) ≫ (fiberIso a w).hom =
      (fiberIso a v).hom ≫ eqToHom (congrArg (homogeneousPath A a) h) := by
  cases h
  rfl

theorem start_commute :
    Functor.whiskerLeft (endpointSub Γ false).mapElements (lineIso a q).hom ≫
      (NativeConcat.startIso (a := a) q).hom =
    eqToHom (NativeTransportComposition.line_zero (rooted a) q) ≫ (fiberIso a b).hom :=
  (fiberIso_congr a (pathApp_zero q)).symm

theorem finish_commute :
    Functor.whiskerLeft (endpointSub Γ true).mapElements (lineIso a q).hom ≫
      (NativeConcat.finishIso (a := a) q).hom =
    eqToHom (NativeTransportComposition.line_one (rooted a) q) ≫ (fiberIso a c).hom :=
  (fiberIso_congr a (pathApp_one q)).symm

private theorem transport_conjugacy {Ξ : Context.{u}} {X Y A₀ A₁ B₀ B₁ : Family Ξ}
    (a : A₀ ≅ X) (b : A₁ ≅ Y) (c : B₀ ≅ X) (d : B₁ ≅ Y)
    (e₀ : A₀ ⟶ B₀) (e₁ : A₁ ⟶ B₁) (f : A₀ ⟶ A₁) (g : B₀ ⟶ B₁)
    (h₀ : e₀ ≫ c.hom = a.hom) (h₁ : e₁ ≫ d.hom = b.hom)
    (hf : f ≫ e₁ = e₀ ≫ g) :
    a.inv ≫ f ≫ b.hom = c.inv ≫ g ≫ d.hom := by
  have hc : a.inv ≫ e₀ = c.inv := by
    apply (cancel_mono c.hom).1
    simp only [Category.assoc, h₀, Iso.inv_hom_id]
  calc
    a.inv ≫ f ≫ b.hom = a.inv ≫ f ≫ e₁ ≫ d.hom := by rw [h₁]
    _ = (a.inv ≫ e₀) ≫ g ≫ d.hom := by rw [← Category.assoc f, hf]; simp only [Category.assoc]
    _ = c.inv ≫ g ≫ d.hom := congrArg (fun k => k ≫ g ≫ d.hom) hc

theorem along_concat (p : Term (homogeneousPath A a b)) :
    Term.map (fiberIso a c).hom
      (Term.map (NativeTransportComposition.along (rooted a) q (filling F hF a))
        (Term.map (fiberIso a b).inv p)) = homogeneousConcat F hF p q := by
  have hm := SelectedIntervalTransport.map_commute (lineIso a q)
    ((filling F hF a).reindex (NativeTransportComposition.lineMap q))
    ((filling_lawful F hF a).reindex _)
  have hm' : IntervalTransport.map ((filling F hF a).reindex (NativeTransportComposition.lineMap q)) ≫
      Functor.whiskerLeft (endpointSub Γ true).mapElements (lineIso a q).hom =
    Functor.whiskerLeft (endpointSub Γ false).mapElements (lineIso a q).hom ≫
      IntervalTransport.map (NativeConcat.filling q F hF) :=
    hm.trans (congrArg (fun k => Functor.whiskerLeft (endpointSub Γ false).mapElements
      (lineIso a q).hom ≫ IntervalTransport.map k) (filling_line F hF a q))
  have e := transport_conjugacy
    (eqToIso (NativeTransportComposition.line_zero (rooted a) q) ≪≫ fiberIso a b)
    (eqToIso (NativeTransportComposition.line_one (rooted a) q) ≪≫ fiberIso a c)
    (NativeConcat.startIso (a := a) q) (NativeConcat.finishIso (a := a) q)
    _ _ _ _ (start_commute a q) (finish_commute a q) hm'
  exact congrArg (fun f => Term.map f p) e

/-- The selected native concatenation is associative without a sethood hypothesis. -/
noncomputable def associator {d : Term A} (p : Term (homogeneousPath A a b))
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) :
    Term (homogeneousPath (homogeneousPath A a d)
      (homogeneousConcat F hF p (homogeneousConcat F hF q r))
      (homogeneousConcat F hF (homogeneousConcat F hF p q) r)) := by
  let K := filling F hF a
  let start := Term.map (fiberIso a b).inv p
  let C := homogeneousPathMap (fiberIso a d).hom
    (NativeTransportComposition.concatComparison F hF (rooted a) K (filling_lawful F hF a)
      q r start)
  let middle := Term.map (NativeTransportComposition.along (rooted a) q K) start
  have hm : middle = Term.map (fiberIso a c).inv (homogeneousConcat F hF p q) :=
    (Term.map_iso_roundtrip (fiberIso a c) middle).symm.trans
      (congrArg (Term.map (fiberIso a c).inv) (along_concat F hF a q p))
  have he : Term.map (fiberIso a d).hom
      (Term.map (NativeTransportComposition.along (rooted a) r K) middle) =
      homogeneousConcat F hF (homogeneousConcat F hF p q) r :=
    (congrArg (fun t => Term.map (fiberIso a d).hom
      (Term.map (NativeTransportComposition.along (rooted a) r K) t)) hm).trans
      (along_concat F hF a r (homogeneousConcat F hF p q))
  exact pathLam (pathApp C)
    ((pathApp_zero C).trans (along_concat F hF a (homogeneousConcat F hF q r) p))
    ((pathApp_one C).trans he)

noncomputable def square {d : Term A} (p : Term (homogeneousPath A a b))
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) := RelativeComparison.squareBody (associator F hF a p q r)

theorem square_left {d : Term A} (p : Term (homogeneousPath A a b))
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) :
    (square F hF a p q r).reindex (endpointSub (total (interval Γ)) false) =
      a.reindex (projection (interval Γ)) := RelativeComparison.squareBody_start _
theorem square_right {d : Term A} (p : Term (homogeneousPath A a b))
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) :
    (square F hF a p q r).reindex (endpointSub (total (interval Γ)) true) =
      d.reindex (projection (interval Γ)) := RelativeComparison.squareBody_finish _
theorem square_zero {d : Term A} (p : Term (homogeneousPath A a b))
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) :
    (square F hF a p q r).reindex
      (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
      pathApp (homogeneousConcat F hF p (homogeneousConcat F hF q r)) :=
  RelativeComparison.squareBody_zero _
theorem square_one {d : Term A} (p : Term (homogeneousPath A a b))
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) :
    (square F hF a p q r).reindex
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
      pathApp (homogeneousConcat F hF (homogeneousConcat F hF p q) r) :=
  RelativeComparison.squareBody_one _

end SquareKit.Cubical.Presheaf.NativeAssociativity

namespace SquareKit.Cubical.Presheaf.NativeAssociativity
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ)
      (c : OpenBox (reindex A s) φ),
      G.fill s φ (c.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ c))
    (a : Term A)

def rootBaseMap : total A ⟶ total B :=
  pair (projection A) (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))

def rootReindexIso := pathReindexIso
  (reindex B (projection (interval (total B)) ≫ projection B))
  ((Term.map f a).reindex (projection B)) (generic B) (rootBaseMap f)

def mapRooted : rooted a ⟶ reindex (rooted (Term.map f a)) (rootBaseMap f) :=
  SelectedPathTransport.map
    (Functor.whiskerLeft (projection (interval (total A)) ≫ projection A).mapElements f)
    (a.reindex (projection A)) (generic A) ≫ (rootReindexIso f a).inv

private theorem filling_preservation_inverse {Ξ : Context.{u}} {X Y Z : Family Ξ}
    (m : X ⟶ Z) (e : Y ≅ Z) (H : Filling X) (K : Filling Y) (L : Filling Z)
    (hKL : K.transport e = L)
    (hm : ∀ {Ω : Context.{u}} (s : total (interval Ω) ⟶ Ξ) (φ : Cofibration Ω)
      (b : OpenBox (reindex X s) φ),
      L.fill s φ (b.map (Functor.whiskerLeft s.mapElements m)) =
        Term.map (Functor.whiskerLeft s.mapElements m) (H.fill s φ b))
    {Ω : Context.{u}} (s : total (interval Ω) ⟶ Ξ) (φ : Cofibration Ω)
    (b : OpenBox (reindex X s) φ) :
    K.fill s φ (b.map (Functor.whiskerLeft s.mapElements (m ≫ e.inv))) =
      Term.map (Functor.whiskerLeft s.mapElements (m ≫ e.inv)) (H.fill s φ b) := by
  let E := Functor.isoWhiskerLeft s.mapElements e
  have h := (congrArg (fun J => J.fill s φ (b.map (Functor.whiskerLeft s.mapElements m))) hKL).trans
    (hm s φ b)
  have hh := congrArg (Term.map E.inv) h
  exact (Term.map_iso_roundtrip E _).symm.trans hh

include hf in
theorem mapRooted_filling {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ total A) (φ : Cofibration Ξ)
    (b : OpenBox (reindex (rooted a) s) φ) :
    ((filling G hG (Term.map f a)).reindex (rootBaseMap f)).fill s φ
      (b.map (Functor.whiskerLeft s.mapElements (mapRooted f a))) =
    Term.map (Functor.whiskerLeft s.mapElements (mapRooted f a)) ((filling F hF a).fill s φ b) := by
  let π := projection (interval (total A)) ≫ projection A
  let π' := projection (interval (total B)) ≫ projection B
  let m := SelectedPathTransport.map (Functor.whiskerLeft π.mapElements f)
    (a.reindex (projection A)) (generic A)
  let L := pathFilling (G.reindex π) (hG.reindex _)
    ((Term.map f a).reindex (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
  have hKL : ((filling G hG (Term.map f a)).reindex (rootBaseMap f)).transport (rootReindexIso f a) = L :=
    pathFilling_reindex_iso (G.reindex π') (hG.reindex _)
      ((Term.map f a).reindex (projection B)) (generic B) (rootBaseMap f)
  apply filling_preservation_inverse m (rootReindexIso f a) (filling F hF a)
    ((filling G hG (Term.map f a)).reindex (rootBaseMap f)) L hKL
  intro Ω t ψ c
  exact SelectedPathTransport.filling_map (Functor.whiskerLeft π.mapElements f)
    (F.reindex π) (hF.reindex _) (G.reindex π) (hG.reindex _)
    (fun t ψ c => hf (t ≫ π) ψ c) (a.reindex (projection A)) (generic A) t ψ c

def mapFiber (b : Term A) : NativeTransportComposition.fiber (rooted a) b ⟶
    NativeTransportComposition.fiber (rooted (Term.map f a)) (Term.map f b) :=
  Functor.whiskerLeft (pair (𝟙 Γ) b).mapElements (mapRooted f a)

theorem mapFiber_body (b : Term A) (v : Term (NativeTransportComposition.fiber (rooted a) b)) :
    Term.map (fiberIso (Term.map f a) (Term.map f b)).hom (Term.map (mapFiber f a b) v) =
    homogeneousPathMap f (Term.map (fiberIso a b).hom v) := by
  apply pathApp_injective
  apply Term.ext
  intro x
  exact piInverseValue_map (A := interval (total B))
    (B := reindex B (projection (interval (total B)) ≫ projection B))
    (rootBaseMap f) _ (𝟙 ((pair (𝟙 Γ) b).mapElements.obj ((projection (interval Γ)).mapElements.obj x))) x.val.2

theorem mapFiber_initial (b : Term A) (v : Term (homogeneousPath A a b)) :
    Term.map (mapFiber f a b) (Term.map (fiberIso a b).inv v) =
    Term.map (fiberIso (Term.map f a) (Term.map f b)).inv (homogeneousPathMap f v) := by
  apply Term.map_injective_of_iso (fiberIso (Term.map f a) (Term.map f b))
  exact (mapFiber_body f a b _).trans
    ((congrArg (homogeneousPathMap f) (Term.map_iso_roundtrip (fiberIso a b).symm v)).trans
      (Term.map_iso_roundtrip (fiberIso (Term.map f a) (Term.map f b)).symm _).symm)

def mapLine {b c : Term A} (q : Term (homogeneousPath A b c)) :
    NativeTransportComposition.line (rooted a) q ⟶
      NativeTransportComposition.line (rooted (Term.map f a)) (homogeneousPathMap f q) :=
  Functor.whiskerLeft (NativeTransportComposition.lineMap q).mapElements (mapRooted f a)

include hf in
theorem mapLine_filling {b c : Term A} (q : Term (homogeneousPath A b c))
    {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ total (interval Γ)) (φ : Cofibration Ξ)
    (box : OpenBox (reindex (NativeTransportComposition.line (rooted a) q) s) φ) :
    ((filling G hG (Term.map f a)).reindex
      (NativeTransportComposition.lineMap (homogeneousPathMap f q))).fill s φ
        (box.map (Functor.whiskerLeft s.mapElements (mapLine f a q))) =
      Term.map (Functor.whiskerLeft s.mapElements (mapLine f a q))
        (((filling F hF a).reindex (NativeTransportComposition.lineMap q)).fill s φ box) :=
  mapRooted_filling f F hF G hG hf a (s ≫ NativeTransportComposition.lineMap q) φ box

theorem mapLine_body {b c : Term A} (q : Term (homogeneousPath A b c))
    (v : Term (NativeTransportComposition.line (rooted a) q)) :
    Term.map (lineIso (Term.map f a) (homogeneousPathMap f q)).hom (Term.map (mapLine f a q) v) =
      Term.map (NativeConcat.mapLine (a := a) f q) (Term.map (lineIso a q).hom v) := by
  apply pathApp_injective
  apply Term.ext
  intro x
  exact piInverseValue_map (A := interval (total B))
    (B := reindex B (projection (interval (total B)) ≫ projection B))
    (rootBaseMap f) _ (𝟙 ((NativeTransportComposition.lineMap q).mapElements.obj
      ((projection (interval (total (interval Γ)))).mapElements.obj x))) x.val.2

private theorem convert_map {Ξ : Context.{u}} {T : Type u} (H K : T → Family Ξ)
    (e : ∀ t, H t ⟶ K t) {v w : T} (h : v = w) (x : Term (H v)) :
    Term.map (e w) (x.convert (congrArg H h)) =
      (Term.map (e v) x).convert (congrArg K h) := by cases h; rfl

theorem mapLine_initial {b c : Term A} (q : Term (homogeneousPath A b c))
    (v : Term (NativeTransportComposition.fiber (rooted a) b)) :
    Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements (mapLine f a q))
      (v.convert (NativeTransportComposition.line_zero (rooted a) q).symm) =
    (Term.map (mapFiber f a b) v).convert
      (NativeTransportComposition.line_zero (rooted (Term.map f a)) (homogeneousPathMap f q)).symm :=
  convert_map (NativeTransportComposition.fiber (rooted a))
    (fun t => NativeTransportComposition.fiber (rooted (Term.map f a)) (Term.map f t))
    (mapFiber f a) (pathApp_zero q).symm v

include hf in
theorem alongSection_map {b c : Term A} (q : Term (homogeneousPath A b c))
    (v : Term (NativeTransportComposition.fiber (rooted a) b)) :
    NativeTransportComposition.alongSection (rooted (Term.map f a)) (homogeneousPathMap f q)
      (filling G hG (Term.map f a)) (Term.map (mapFiber f a b) v) =
    Term.map (mapLine f a q) (NativeTransportComposition.alongSection (rooted a) q (filling F hF a) v) := by
  let K := (filling G hG (Term.map f a)).reindex
    (NativeTransportComposition.lineMap (homogeneousPathMap f q))
  let t := v.convert (NativeTransportComposition.line_zero (rooted a) q).symm
  have hi := congrArg (IntervalTransport.forward K (𝟙 Γ)) (mapLine_initial f a q v).symm
  have hb := congrArg (K.fill (𝟙 _) (Cofibration.bot Γ)) (OpenBox.map_empty (mapLine f a q) t).symm
  exact hi.trans (hb.trans (mapLine_filling f F hF G hG hf a q (𝟙 _) (Cofibration.bot Γ) (OpenBox.empty _ t)))

include hf in
theorem along_map {b c : Term A} (q : Term (homogeneousPath A b c))
    (v : Term (NativeTransportComposition.fiber (rooted a) b)) :
    Term.map (NativeTransportComposition.along (rooted (Term.map f a)) (homogeneousPathMap f q)
      (filling G hG (Term.map f a))) (Term.map (mapFiber f a b) v) =
    Term.map (mapFiber f a c) (Term.map (NativeTransportComposition.along (rooted a) q (filling F hF a)) v) := by
  have h := congrArg (fun t => (t.reindex (endpointSub Γ true)).convert
    (NativeTransportComposition.line_one (rooted (Term.map f a)) (homogeneousPathMap f q)))
    (alongSection_map f F hF G hG hf a q v)
  have he := convert_map (NativeTransportComposition.fiber (rooted a))
    (fun t => NativeTransportComposition.fiber (rooted (Term.map f a)) (Term.map f t))
    (mapFiber f a) (pathApp_one q)
    ((NativeTransportComposition.alongSection (rooted a) q (filling F hF a) v).reindex (endpointSub Γ true))
  exact (NativeTransportComposition.alongSection_one (rooted (Term.map f a)) (homogeneousPathMap f q)
    (filling G hG (Term.map f a)) (filling_lawful G hG (Term.map f a)) _).symm.trans
      (h.trans (he.symm.trans (congrArg (Term.map (mapFiber f a c))
        (NativeTransportComposition.alongSection_one (rooted a) q (filling F hF a) (filling_lawful F hF a) v))))

end SquareKit.Cubical.Presheaf.NativeAssociativity

namespace SquareKit.Cubical.Presheaf.NativeAssociativity
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ)
      (c : OpenBox (reindex A s) φ),
      G.fill s φ (c.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ c))
    (a : Term A)

private theorem filling_reindex_map {Ξ Ω Λ : Context.{u}} {D : Family Ξ} {E : Family Ω}
    (τ : Ξ ⟶ Ω) (m : D ⟶ reindex E τ) (H : Filling D) (K : Filling E)
    (hm : ∀ {Θ : Context.{u}} (p : total (interval Θ) ⟶ Ξ) (φ : Cofibration Θ)
      (b : OpenBox (reindex D p) φ),
      (K.reindex τ).fill p φ (b.map (Functor.whiskerLeft p.mapElements m)) =
        Term.map (Functor.whiskerLeft p.mapElements m) (H.fill p φ b))
    (s : Λ ⟶ Ξ) (t : Λ ⟶ Ω) (hs : s ≫ τ = t)
    {Θ : Context.{u}} (p : total (interval Θ) ⟶ Λ) (φ : Cofibration Θ)
    (b : OpenBox (reindex (reindex D s) p) φ) :
    (K.reindex t).fill p φ (b.map (Functor.whiskerLeft p.mapElements
      (Functor.whiskerLeft s.mapElements m ≫ eqToHom (congrArg (reindex E) hs)))) =
    Term.map (Functor.whiskerLeft p.mapElements
      (Functor.whiskerLeft s.mapElements m ≫ eqToHom (congrArg (reindex E) hs)))
      ((H.reindex s).fill p φ b) := by
  cases hs
  exact hm (p ≫ s) φ b

include hf in
theorem squareMap_map {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) :
    NativeTransportComposition.squareMap F hF q r ≫ rootBaseMap f =
      NativeTransportComposition.squareMap G hG (homogeneousPathMap f q) (homogeneousPathMap f r) :=
  (congrArg (pair (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (NativeConcat.square_map f F hF G hG hf q r)).symm

noncomputable def mapSquare {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) :
    NativeTransportComposition.squareFamily F hF (rooted a) q r ⟶
      NativeTransportComposition.squareFamily G hG (rooted (Term.map f a))
        (homogeneousPathMap f q) (homogeneousPathMap f r) :=
  Functor.whiskerLeft (NativeTransportComposition.squareMap F hF q r).mapElements (mapRooted f a) ≫
    eqToHom (congrArg (reindex (rooted (Term.map f a))) (squareMap_map f F hF G hG hf q r))

include hf in
theorem mapSquare_filling {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d))
    {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ total (interval (total (interval Γ))))
    (φ : Cofibration Ξ)
    (box : OpenBox (reindex (NativeTransportComposition.squareFamily F hF (rooted a) q r) s) φ) :
    ((filling G hG (Term.map f a)).reindex
      (NativeTransportComposition.squareMap G hG (homogeneousPathMap f q) (homogeneousPathMap f r))).fill s φ
        (box.map (Functor.whiskerLeft s.mapElements (mapSquare f F hF G hG hf a q r))) =
      Term.map (Functor.whiskerLeft s.mapElements (mapSquare f F hF G hG hf a q r))
        (((filling F hF a).reindex (NativeTransportComposition.squareMap F hF q r)).fill s φ box) :=
  filling_reindex_map (rootBaseMap f) (mapRooted f a) (filling F hF a)
    (filling G hG (Term.map f a)) (mapRooted_filling f F hF G hG hf a)
    (NativeTransportComposition.squareMap F hF q r)
    (NativeTransportComposition.squareMap G hG (homogeneousPathMap f q) (homogeneousPathMap f r))
    (squareMap_map f F hF G hG hf q r) s φ box

private theorem cast_val {Ξ : Context.{u}} {D E : Family Ξ}
    (h : D = E) (w : Ξ.Elements) (v : D.obj w) : HEq ((eqToHom h).app w v) v := by cases h; rfl

private theorem map_apply_heq {Ξ : Context.{u}} {D E : Family Ξ} (m : D ⟶ E)
    {x y : Ξ.Elements} (h : x = y) {v : D.obj x} {w : D.obj y} (hv : HEq v w) :
    HEq (m.app x v) (m.app y w) := by cases h; cases hv; rfl

include hf in
theorem concatLeft_map {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d))
    (v : Term (NativeTransportComposition.fiber (rooted a) b)) :
    Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements
      (mapSquare f F hF G hG hf a q r))
      (NativeTransportComposition.concatLeft F hF (rooted a) q r v) =
    NativeTransportComposition.concatLeft G hG (rooted (Term.map f a))
      (homogeneousPathMap f q) (homogeneousPathMap f r) (Term.map (mapFiber f a b) v) := by
  apply Term.ext
  intro w
  apply eq_of_heq
  have hx := congrArg (fun t => (pair (projection (interval Γ)) t).mapElements.obj w)
    (NativeConcat.square_left F hF q r)
  have hv := Term.convert_val_heq
    (NativeTransportComposition.squareFamily_left F hF (rooted a) q r).symm
    (v.reindex (projection (interval Γ))) w
  have hm := map_apply_heq (mapRooted f a) hx hv
  exact (cast_val (congrArg (reindex (rooted (Term.map f a)))
    (squareMap_map f F hF G hG hf q r))
    ((endpointSub (total (interval Γ)) false).mapElements.obj w)
    ((mapRooted f a).app ((NativeTransportComposition.squareMap F hF q r).mapElements.obj
      ((endpointSub (total (interval Γ)) false).mapElements.obj w))
      ((NativeTransportComposition.concatLeft F hF (rooted a) q r v).val w))).trans
    (hm.trans (Term.convert_val_heq
      (NativeTransportComposition.squareFamily_left G hG (rooted (Term.map f a))
        (homogeneousPathMap f q) (homogeneousPathMap f r)).symm
      ((Term.map (mapFiber f a b) v).reindex (projection (interval Γ))) w).symm)

include hf in
theorem concatBottomSection_map {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d))
    (v : Term (NativeTransportComposition.fiber (rooted a) b)) :
    Term.map (Functor.whiskerLeft
      (liftSub (interval (total (interval Γ))) (endpointSub Γ false)).mapElements
      (mapSquare f F hF G hG hf a q r))
      (NativeTransportComposition.concatBottomSection F hF (rooted a) (filling F hF a) q r v) =
    NativeTransportComposition.concatBottomSection G hG (rooted (Term.map f a))
      (filling G hG (Term.map f a))
      (homogeneousPathMap f q) (homogeneousPathMap f r) (Term.map (mapFiber f a b) v) := by
  apply Term.ext
  intro w
  apply eq_of_heq
  let S := NativeTransportComposition.alongSection (rooted a) q (filling F hF a) v
  have hx := congrArg (fun t => (pair (projection (interval Γ)) t).mapElements.obj w)
    (NativeConcat.square_zero F hF q r)
  have hv := Term.convert_val_heq
    (NativeTransportComposition.squareFamily_zero F hF (rooted a) q r).symm S w
  have hm := map_apply_heq (mapRooted f a) hx hv
  have hs := congrArg (fun t => t.val w) (alongSection_map f F hF G hG hf a q v).symm
  exact (cast_val (congrArg (reindex (rooted (Term.map f a)))
    (squareMap_map f F hF G hG hf q r))
    ((liftSub (interval (total (interval Γ))) (endpointSub Γ false)).mapElements.obj w)
    ((mapRooted f a).app ((NativeTransportComposition.squareMap F hF q r).mapElements.obj
      ((liftSub (interval (total (interval Γ))) (endpointSub Γ false)).mapElements.obj w))
      ((NativeTransportComposition.concatBottomSection F hF (rooted a) (filling F hF a) q r v).val w))).trans
    (hm.trans ((heq_of_eq hs).trans (Term.convert_val_heq
      (NativeTransportComposition.squareFamily_zero G hG (rooted (Term.map f a))
        (homogeneousPathMap f q) (homogeneousPathMap f r)).symm
      (NativeTransportComposition.alongSection (rooted (Term.map f a)) (homogeneousPathMap f q)
        (filling G hG (Term.map f a)) (Term.map (mapFiber f a b) v)) w).symm))

include hf in
theorem concatRight_map {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d))
    (v : Term (NativeTransportComposition.fiber (rooted a) b)) :
    Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements
      (mapSquare f F hF G hG hf a q r))
      (NativeTransportComposition.concatRight F hF (rooted a) (filling F hF a) q r v) =
    NativeTransportComposition.concatRight G hG (rooted (Term.map f a))
      (filling G hG (Term.map f a))
      (homogeneousPathMap f q) (homogeneousPathMap f r) (Term.map (mapFiber f a b) v) := by
  let V := Term.map (NativeTransportComposition.along (rooted a) q (filling F hF a)) v
  let V' := Term.map (NativeTransportComposition.along (rooted (Term.map f a)) (homogeneousPathMap f q)
    (filling G hG (Term.map f a))) (Term.map (mapFiber f a b) v)
  let S := NativeTransportComposition.alongSection (rooted a) r (filling F hF a) V
  let S' := NativeTransportComposition.alongSection (rooted (Term.map f a)) (homogeneousPathMap f r)
    (filling G hG (Term.map f a)) V'
  have ht : S' = Term.map (mapLine f a r) S :=
    (congrArg (NativeTransportComposition.alongSection (rooted (Term.map f a)) (homogeneousPathMap f r)
      (filling G hG (Term.map f a))) (along_map f F hF G hG hf a q v)).trans
      (alongSection_map f F hF G hG hf a r V)
  apply Term.ext
  intro w
  apply eq_of_heq
  have hx := congrArg (fun t => (pair (projection (interval Γ)) t).mapElements.obj w)
    (NativeConcat.square_right F hF q r)
  have hv := Term.convert_val_heq
    (NativeTransportComposition.squareFamily_right F hF (rooted a) q r).symm S w
  have hm := map_apply_heq (mapRooted f a) hx hv
  have hs := congrArg (fun t => t.val w) ht.symm
  exact (cast_val (congrArg (reindex (rooted (Term.map f a)))
    (squareMap_map f F hF G hG hf q r))
    ((endpointSub (total (interval Γ)) true).mapElements.obj w)
    ((mapRooted f a).app ((NativeTransportComposition.squareMap F hF q r).mapElements.obj
      ((endpointSub (total (interval Γ)) true).mapElements.obj w))
      ((NativeTransportComposition.concatRight F hF (rooted a) (filling F hF a) q r v).val w))).trans
    (hm.trans ((heq_of_eq hs).trans (Term.convert_val_heq
      (NativeTransportComposition.squareFamily_right G hG (rooted (Term.map f a))
        (homogeneousPathMap f q) (homogeneousPathMap f r)).symm S' w).symm))

end SquareKit.Cubical.Presheaf.NativeAssociativity

namespace SquareKit.Cubical.Presheaf.NativeAssociativity
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ)
      (c : OpenBox (reindex A s) φ),
      G.fill s φ (c.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ c))
    (a : Term A)

noncomputable def concatTopRaw {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d))
    (v : Term (NativeTransportComposition.fiber (rooted a) b)) :
    Term (reindex (NativeTransportComposition.squareFamily F hF (rooted a) q r)
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))) :=
  pathApp (NativeTransportComposition.squareTopOfSection
    ((filling F hF a).reindex (NativeTransportComposition.squareMap F hF q r))
    ((filling_lawful F hF a).reindex _)
    (NativeTransportComposition.concatLeft F hF (rooted a) q r v)
    (NativeTransportComposition.concatRight F hF (rooted a) (filling F hF a) q r v)
    (NativeTransportComposition.concatBottomSection F hF (rooted a) (filling F hF a) q r v)
    (NativeTransportComposition.concatBottom_zero F hF (rooted a) (filling F hF a) (filling_lawful F hF a) q r v)
    (NativeTransportComposition.concatBottom_one F hF (rooted a) (filling F hF a) (filling_lawful F hF a) q r v))

include hf in
theorem concatTopRaw_map {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d))
    (v : Term (NativeTransportComposition.fiber (rooted a) b)) :
    concatTopRaw G hG (Term.map f a) (homogeneousPathMap f q) (homogeneousPathMap f r)
      (Term.map (mapFiber f a b) v) =
    Term.map (Functor.whiskerLeft
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)).mapElements
      (mapSquare f F hF G hG hf a q r)) (concatTopRaw F hF a q r v) := by
  let E := mapSquare f F hF G hG hf a q r
  let K := (filling F hF a).reindex (NativeTransportComposition.squareMap F hF q r)
  let L := (filling G hG (Term.map f a)).reindex
    (NativeTransportComposition.squareMap G hG (homogeneousPathMap f q) (homogeneousPathMap f r))
  have hK := (filling_lawful F hF a).reindex (NativeTransportComposition.squareMap F hF q r)
  have hL := (filling_lawful G hG (Term.map f a)).reindex
    (NativeTransportComposition.squareMap G hG (homogeneousPathMap f q) (homogeneousPathMap f r))
  let l := NativeTransportComposition.concatLeft F hF (rooted a) q r v
  let r' := NativeTransportComposition.concatRight F hF (rooted a) (filling F hF a) q r v
  let z := NativeTransportComposition.concatBottomSection F hF (rooted a) (filling F hF a) q r v
  have h₀ := NativeTransportComposition.concatBottom_zero F hF (rooted a)
    (filling F hF a) (filling_lawful F hF a) q r v
  have h₁ := NativeTransportComposition.concatBottom_one F hF (rooted a)
    (filling F hF a) (filling_lawful F hF a) q r v
  let v' := Term.map (mapFiber f a b) v
  exact DependentPathMapping.squareTopOfSection_body_map_congr E K L hK hL
    (mapSquare_filling f F hF G hG hf a q r) l r' z h₀ h₁
    (NativeTransportComposition.concatLeft G hG (rooted (Term.map f a))
      (homogeneousPathMap f q) (homogeneousPathMap f r) v')
    (NativeTransportComposition.concatRight G hG (rooted (Term.map f a)) (filling G hG (Term.map f a))
      (homogeneousPathMap f q) (homogeneousPathMap f r) v')
    (NativeTransportComposition.concatBottomSection G hG (rooted (Term.map f a)) (filling G hG (Term.map f a))
      (homogeneousPathMap f q) (homogeneousPathMap f r) v')
    (NativeTransportComposition.concatBottom_zero G hG (rooted (Term.map f a)) (filling G hG (Term.map f a))
      (filling_lawful G hG (Term.map f a)) (homogeneousPathMap f q) (homogeneousPathMap f r) v')
    (NativeTransportComposition.concatBottom_one G hG (rooted (Term.map f a)) (filling G hG (Term.map f a))
      (filling_lawful G hG (Term.map f a)) (homogeneousPathMap f q) (homogeneousPathMap f r) v')
    (concatLeft_map f F hF G hG hf a q r v)
    (concatRight_map f F hF G hG hf a q r v)
    (concatBottomSection_map f F hF G hG hf a q r v)

end SquareKit.Cubical.Presheaf.NativeAssociativity

namespace SquareKit.Cubical.Presheaf.NativeAssociativity
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ)
      (c : OpenBox (reindex A s) φ),
      G.fill s φ (c.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ c))
    (a : Term A)

private theorem reindex_map_face {Ξ Ω Λ Δ : Context.{u}} {D : Family Ξ} {E : Family Ω}
    (τ : Ξ ⟶ Ω) (m : D ⟶ reindex E τ)
    (s : Λ ⟶ Ξ) (t : Λ ⟶ Ω) (hs : s ≫ τ = t)
    (ρ : Δ ⟶ Λ) (s₀ : Δ ⟶ Ξ) (t₀ : Δ ⟶ Ω)
    (h₀ : ρ ≫ s = s₀) (h₁ : ρ ≫ t = t₀) (ht : s₀ ≫ τ = t₀) :
    Functor.whiskerLeft ρ.mapElements
      (Functor.whiskerLeft s.mapElements m ≫ eqToHom (congrArg (reindex E) hs)) ≫
      eqToHom (congrArg (reindex E) h₁) =
    eqToHom (congrArg (reindex D) h₀) ≫
      (Functor.whiskerLeft s₀.mapElements m ≫ eqToHom (congrArg (reindex E) ht)) := by
  cases hs
  cases h₀
  cases h₁
  rfl

include hf in
theorem topLineMap_map {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) :
    NativeTransportComposition.lineMap (homogeneousConcat F hF q r) ≫ rootBaseMap f =
    NativeTransportComposition.lineMap (homogeneousConcat G hG (homogeneousPathMap f q) (homogeneousPathMap f r)) :=
  (congrArg NativeTransportComposition.lineMap (NativeConcat.concat_map f F hF G hG hf q r)).symm

noncomputable def mapTop {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) :
    NativeTransportComposition.line (rooted a) (homogeneousConcat F hF q r) ⟶
    NativeTransportComposition.line (rooted (Term.map f a))
      (homogeneousConcat G hG (homogeneousPathMap f q) (homogeneousPathMap f r)) :=
  Functor.whiskerLeft (NativeTransportComposition.lineMap (homogeneousConcat F hF q r)).mapElements (mapRooted f a) ≫
    eqToHom (congrArg (reindex (rooted (Term.map f a))) (topLineMap_map f F hF G hG hf q r))

include hf in
theorem mapTop_filling {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d))
    {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ total (interval Γ)) (φ : Cofibration Ξ)
    (box : OpenBox (reindex (NativeTransportComposition.line (rooted a) (homogeneousConcat F hF q r)) s) φ) :
    ((filling G hG (Term.map f a)).reindex
      (NativeTransportComposition.lineMap (homogeneousConcat G hG (homogeneousPathMap f q) (homogeneousPathMap f r)))).fill s φ
        (box.map (Functor.whiskerLeft s.mapElements (mapTop f F hF G hG hf a q r))) =
      Term.map (Functor.whiskerLeft s.mapElements (mapTop f F hF G hG hf a q r))
        (((filling F hF a).reindex (NativeTransportComposition.lineMap (homogeneousConcat F hF q r))).fill s φ box) :=
  filling_reindex_map (rootBaseMap f) (mapRooted f a) (filling F hF a)
    (filling G hG (Term.map f a)) (mapRooted_filling f F hF G hG hf a)
    (NativeTransportComposition.lineMap (homogeneousConcat F hF q r))
    (NativeTransportComposition.lineMap (homogeneousConcat G hG (homogeneousPathMap f q) (homogeneousPathMap f r)))
    (topLineMap_map f F hF G hG hf q r) s φ box

include hf in
theorem mapTop_square {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) :
    Functor.whiskerLeft (liftSub (interval (total (interval Γ))) (endpointSub Γ true)).mapElements
      (mapSquare f F hF G hG hf a q r) ≫
      eqToHom (NativeTransportComposition.squareFamily_one G hG (rooted (Term.map f a))
        (homogeneousPathMap f q) (homogeneousPathMap f r)) =
    eqToHom (NativeTransportComposition.squareFamily_one F hF (rooted a) q r) ≫ mapTop f F hF G hG hf a q r :=
  reindex_map_face (rootBaseMap f) (mapRooted f a)
    (NativeTransportComposition.squareMap F hF q r)
    (NativeTransportComposition.squareMap G hG (homogeneousPathMap f q) (homogeneousPathMap f r))
    (squareMap_map f F hF G hG hf q r)
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true))
    (NativeTransportComposition.lineMap (homogeneousConcat F hF q r))
    (NativeTransportComposition.lineMap (homogeneousConcat G hG (homogeneousPathMap f q) (homogeneousPathMap f r)))
    (congrArg (pair (projection (interval Γ))) (NativeConcat.square_one F hF q r))
    (congrArg (pair (projection (interval Γ)))
      (NativeConcat.square_one G hG (homogeneousPathMap f q) (homogeneousPathMap f r)))
    (topLineMap_map f F hF G hG hf q r)

private theorem convert_map_diagram {Ξ : Context.{u}} {D D' E E' : Family Ξ}
    (h : D = D') (k : E = E') (m : D ⟶ E) (n : D' ⟶ E')
    (hm : m ≫ eqToHom k = eqToHom h ≫ n)
    (z : Term D) (w : Term E) (hw : w = Term.map m z) :
    w.convert k = Term.map n (z.convert h) := by
  cases h
  cases k
  have hn : m = n := by simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using hm
  cases hn
  exact hw

include hf in
theorem concatTopSection_map {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d))
    (v : Term (NativeTransportComposition.fiber (rooted a) b)) :
    NativeTransportComposition.concatTopSection G hG (rooted (Term.map f a))
      (filling G hG (Term.map f a)) (filling_lawful G hG (Term.map f a))
      (homogeneousPathMap f q) (homogeneousPathMap f r) (Term.map (mapFiber f a b) v) =
    Term.map (mapTop f F hF G hG hf a q r)
      (NativeTransportComposition.concatTopSection F hF (rooted a) (filling F hF a) (filling_lawful F hF a) q r v) := by
  exact convert_map_diagram
    (NativeTransportComposition.squareFamily_one F hF (rooted a) q r)
    (NativeTransportComposition.squareFamily_one G hG (rooted (Term.map f a))
      (homogeneousPathMap f q) (homogeneousPathMap f r))
    (Functor.whiskerLeft (liftSub (interval (total (interval Γ))) (endpointSub Γ true)).mapElements
      (mapSquare f F hF G hG hf a q r)) (mapTop f F hF G hG hf a q r)
    (mapTop_square f F hF G hG hf a q r) (concatTopRaw F hF a q r v)
    (concatTopRaw G hG (Term.map f a) (homogeneousPathMap f q) (homogeneousPathMap f r) (Term.map (mapFiber f a b) v))
    (concatTopRaw_map f F hF G hG hf a q r v)

include hf in
theorem mapTop_finish {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) :
    Functor.whiskerLeft (endpointSub Γ true).mapElements (mapTop f F hF G hG hf a q r) ≫
      eqToHom (NativeTransportComposition.line_one (rooted (Term.map f a))
        (homogeneousConcat G hG (homogeneousPathMap f q) (homogeneousPathMap f r))) =
    eqToHom (NativeTransportComposition.line_one (rooted a) (homogeneousConcat F hF q r)) ≫ mapFiber f a d :=
  reindex_map_face (rootBaseMap f) (mapRooted f a)
    (NativeTransportComposition.lineMap (homogeneousConcat F hF q r))
    (NativeTransportComposition.lineMap (homogeneousConcat G hG (homogeneousPathMap f q) (homogeneousPathMap f r)))
    (topLineMap_map f F hF G hG hf q r) (endpointSub Γ true) (pair (𝟙 Γ) d) (pair (𝟙 Γ) (Term.map f d))
    (congrArg (pair (𝟙 Γ)) (pathApp_one (homogeneousConcat F hF q r)))
    (congrArg (pair (𝟙 Γ)) (pathApp_one
      (homogeneousConcat G hG (homogeneousPathMap f q) (homogeneousPathMap f r)))) rfl

private theorem section_comparison_map_endpoints {Ξ : Context.{u}}
    {C D : Family (total (interval Ξ))} {X Y : Family Ξ}
    (K : Filling C) (hK : K.Lawful) (L : Filling D) (hL : L.Lawful)
    (m : C ⟶ D)
    (hm : ∀ {Ω : Context.{u}} (s : total (interval Ω) ⟶ total (interval Ξ)) (φ : Cofibration Ω)
      (b : OpenBox (reindex C s) φ),
      L.fill s φ (b.map (Functor.whiskerLeft s.mapElements m)) =
        Term.map (Functor.whiskerLeft s.mapElements m) (K.fill s φ b))
    (z : Term C) (w : Term D) (hw : w = Term.map m z)
    (c : reindex C (endpointSub Ξ true) ⟶ X) (d : reindex D (endpointSub Ξ true) ⟶ Y)
    (e : X ⟶ Y) (he : Functor.whiskerLeft (endpointSub Ξ true).mapElements m ≫ d = c ≫ e) :
    Term.map (Functor.whiskerLeft (projection (interval Ξ)).mapElements d)
      (pathApp (NativeTransportComposition.sectionComparison L hL w)) =
    Term.map (Functor.whiskerLeft (projection (interval Ξ)).mapElements e)
      (Term.map (Functor.whiskerLeft (projection (interval Ξ)).mapElements c)
        (pathApp (NativeTransportComposition.sectionComparison K hK z))) := by
  have hs := congrArg (fun t => pathApp (NativeTransportComposition.sectionComparison L hL t)) hw
  have hf := NativeTransportComposition.sectionComparison_body_map K hK z m L hL hm
  have h := congrArg (Term.map (Functor.whiskerLeft (projection (interval Ξ)).mapElements d)) (hs.trans hf)
  have hc := congrArg (fun n => Term.map (Functor.whiskerLeft (projection (interval Ξ)).mapElements n)
    (pathApp (NativeTransportComposition.sectionComparison K hK z))) he
  exact h.trans hc

include hf in
theorem concatComparison_body_map {b c d : Term A}
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d))
    (v : Term (NativeTransportComposition.fiber (rooted a) b)) :
    pathApp (NativeTransportComposition.concatComparison G hG (rooted (Term.map f a))
      (filling G hG (Term.map f a)) (filling_lawful G hG (Term.map f a))
      (homogeneousPathMap f q) (homogeneousPathMap f r) (Term.map (mapFiber f a b) v)) =
    Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements (mapFiber f a d))
      (pathApp (NativeTransportComposition.concatComparison F hF (rooted a)
        (filling F hF a) (filling_lawful F hF a) q r v)) := by
  let K := (filling F hF a).reindex (NativeTransportComposition.lineMap (homogeneousConcat F hF q r))
  let L := (filling G hG (Term.map f a)).reindex
    (NativeTransportComposition.lineMap (homogeneousConcat G hG (homogeneousPathMap f q) (homogeneousPathMap f r)))
  have hK := (filling_lawful F hF a).reindex (NativeTransportComposition.lineMap (homogeneousConcat F hF q r))
  have hL := (filling_lawful G hG (Term.map f a)).reindex
    (NativeTransportComposition.lineMap (homogeneousConcat G hG (homogeneousPathMap f q) (homogeneousPathMap f r)))
  let z := NativeTransportComposition.concatTopSection F hF (rooted a) (filling F hF a) (filling_lawful F hF a) q r v
  exact section_comparison_map_endpoints K hK L hL (mapTop f F hF G hG hf a q r)
    (mapTop_filling f F hF G hG hf a q r) z
    (NativeTransportComposition.concatTopSection G hG (rooted (Term.map f a))
      (filling G hG (Term.map f a)) (filling_lawful G hG (Term.map f a))
      (homogeneousPathMap f q) (homogeneousPathMap f r) (Term.map (mapFiber f a b) v))
    (concatTopSection_map f F hF G hG hf a q r v)
    (eqToHom (NativeTransportComposition.line_one (rooted a) (homogeneousConcat F hF q r)))
    (eqToHom (NativeTransportComposition.line_one (rooted (Term.map f a))
      (homogeneousConcat G hG (homogeneousPathMap f q) (homogeneousPathMap f r))))
    (mapFiber f a d) (mapTop_finish f F hF G hG hf a q r)

def fiberSquare (d : Term A)
    (t : Term (reindex (NativeTransportComposition.fiber (rooted a) d) (projection (interval Γ)))) :
    Term (reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) :=
  pathApp (Term.map (EquivalenceFamilies.homogeneousReindexIso A a d (projection (interval Γ))).hom
    (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements (fiberIso a d).hom) t))

theorem fiberSquare_map (d : Term A)
    (t : Term (reindex (NativeTransportComposition.fiber (rooted a) d) (projection (interval Γ)))) :
    fiberSquare (Term.map f a) (Term.map f d)
      (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements (mapFiber f a d)) t) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f) (fiberSquare a d t) := by
  apply Term.ext
  intro x
  exact piInverseValue_map (A := interval (total B))
    (B := reindex B (projection (interval (total B)) ≫ projection B))
    (rootBaseMap f) _ (𝟙 ((pair (𝟙 Γ) d).mapElements.obj
      ((projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements.obj x))) x.val.2

theorem square_body {b c d : Term A} (p : Term (homogeneousPath A a b))
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) :
    square F hF a p q r = fiberSquare a d
      (pathApp (NativeTransportComposition.concatComparison F hF (rooted a)
        (filling F hF a) (filling_lawful F hF a) q r (Term.map (fiberIso a b).inv p))) := rfl

include hf in
theorem square_map {b c d : Term A} (p : Term (homogeneousPath A a b))
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d)) :
    square G hG (Term.map f a) (homogeneousPathMap f p) (homogeneousPathMap f q) (homogeneousPathMap f r) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f)
      (square F hF a p q r) := by
  have hi := congrArg (fun v => pathApp (NativeTransportComposition.concatComparison G hG (rooted (Term.map f a))
    (filling G hG (Term.map f a)) (filling_lawful G hG (Term.map f a))
    (homogeneousPathMap f q) (homogeneousPathMap f r) v)) (mapFiber_initial f a b p).symm
  have hc := concatComparison_body_map f F hF G hG hf a q r (Term.map (fiberIso a b).inv p)
  exact (congrArg (fiberSquare (Term.map f a) (Term.map f d)) (hi.trans hc)).trans
    (fiberSquare_map f a d _)

end SquareKit.Cubical.Presheaf.NativeAssociativity
