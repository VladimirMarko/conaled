import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution

/- RecoverySubstitution -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoverySubstitution
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Ξ : Context.{u}} {A : Family Γ}
theorem contractAt_reindex (a : Term A)
    (extend : ∀ {Δ : Context.{u}} (ρ : Δ ⟶ Γ) (φ : Subcontext Δ),
      PartialSection (reindex A ρ) φ → Term (reindex A ρ))
    (boundary : ∀ {Δ : Context.{u}} (ρ : Δ ⟶ Γ) (φ : Subcontext Δ)
      (z : PartialSection (reindex A ρ) φ) (x : Δ.Elements) (hx : φ.Holds x),
      (extend ρ φ z).val x = z.val x hx)
    (uniform : ∀ {Δ Θ : Context.{u}} (ρ : Δ ⟶ Γ) (φ : Subcontext Δ)
      (z : PartialSection (reindex A ρ) φ) (τ : Θ ⟶ Δ),
      extend (τ ≫ ρ) (φ.reindex τ) (z.reindex τ) = Term.reindex (extend ρ φ z) τ)
    (σ : Ξ ⟶ Γ) :
    (contractAt a extend boundary).reindex σ =
      contractAt (Term.reindex a σ) (fun ρ φ z => extend (ρ ≫ σ) φ z)
        (fun ρ φ z x hx => boundary (ρ ≫ σ) φ z x hx) := by
  apply Contractible.ext
  · rfl
  intro x av y f r
  let τ := liftSub A σ
  let p := projection (interval (total A)) ≫ projection A
  let φ := (intervalFace (total A) false).join (intervalFace (total A) true)
  let b := endpointBoundary (reindex A p) (Term.reindex a (projection A)) (generic A)
  have hb := endpointBoundary_reindex (reindex A p) (Term.reindex a (projection A)) (generic A) τ
  have he := (uniform p φ b (liftSub (interval (total A)) τ)).symm.trans
    (congrArg (extend (projection (interval (total (reindex A σ))) ≫ projection (reindex A σ) ≫ σ)
      ((intervalFace (total (reindex A σ)) false).join (intervalFace (total (reindex A σ)) true))) hb)
  exact congrArg (fun t => t.val (extendObj (interval (total (reindex A σ)))
    (extendObj (reindex A σ) y ((reindex A σ).map f av)) r)) he
theorem pathTo_reindex (c : Contractible A) (b : Term A) (σ : Ξ ⟶ Γ) :
    homogeneousReindex (c.pathTo b) σ = (c.reindex σ).pathTo (Term.reindex b σ) := by
  apply pathApp_injective
  apply Term.ext
  intro x
  rfl
theorem filling_reindex_comp {Δ Θ : Context.{u}} (F : Filling A) (ρ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    (F.reindex ρ).reindex τ = F.reindex (τ ≫ ρ) := by
  apply Filling.ext
  intros
  rfl
theorem pathOfContractible_reindex (c : Contractible A) (F : Filling A)
    (hF : F.Lawful) (a b : Term A) (σ : Ξ ⟶ Γ) :
    homogeneousReindex (HomotopyLevels.pathOfContractible c F hF a b) σ =
      HomotopyLevels.pathOfContractible (c.reindex σ) (F.reindex σ) (hF.reindex σ)
        (Term.reindex a σ) (Term.reindex b σ) := by
  have hu : ∀ {Δ Θ : Context.{u}} (ρ : Δ ⟶ Γ) (φ : Subcontext Δ)
      (z : PartialSection (reindex A ρ) φ) (τ : Θ ⟶ Δ),
      (c.reindex (τ ≫ ρ)).extend (F.reindex (τ ≫ ρ)) (z.reindex τ) =
        Term.reindex ((c.reindex ρ).extend (F.reindex ρ) z) τ := by
    intro Δ Θ ρ φ z τ
    simpa only [Contractible.reindex_comp, filling_reindex_comp] using
      (c.reindex ρ).extend_reindex (F.reindex ρ) (hF.reindex ρ) z τ
  have hc := contractAt_reindex a
    (fun ρ _ z => (c.reindex ρ).extend (F.reindex ρ) z)
    (fun ρ _ z => (c.reindex ρ).extend_boundary (F.reindex ρ) (hF.reindex ρ) z) hu σ
  unfold HomotopyLevels.pathOfContractible
  rw [pathTo_reindex]
  apply pathApp_injective
  have h := congrArg (fun d : Contractible (reindex A σ) =>
    pathApp (d.pathTo (Term.reindex b σ))) hc
  have hd :
      contractAt (Term.reindex a σ)
        (fun ρ _ z => (c.reindex (ρ ≫ σ)).extend (F.reindex (ρ ≫ σ)) z)
        (fun ρ _ z => (c.reindex (ρ ≫ σ)).extend_boundary (F.reindex (ρ ≫ σ)) (hF.reindex (ρ ≫ σ)) z) =
      contractAt (Term.reindex a σ)
        (fun ρ _ z => ((c.reindex σ).reindex ρ).extend ((F.reindex σ).reindex ρ) z)
        (fun ρ _ z => ((c.reindex σ).reindex ρ).extend_boundary ((F.reindex σ).reindex ρ) ((hF.reindex σ).reindex ρ) z) := by
    congr 1
  exact h.trans (congrArg (fun d : Contractible (reindex A σ) =>
    pathApp (d.pathTo (Term.reindex b σ))) hd)
end SquareKit.Cubical.Cartesian.RecoverySubstitution
end

/- IdentitySubstitution -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryIdentitySubstitution
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies StructuredIdentity
universe u
variable {Γ Δ : Context.{u}} (A : Family Γ) (a : Term A)
    (R : Family (total A)) (r : Term (reindex R (pair (𝟙 Γ) a)))
    (FR : Filling R) (hFR : FR.Lawful) (σ : Δ ⟶ Γ)
def pathsIso : reindex (IdentitySystem.paths A a) (liftSub A σ) ≅
    IdentitySystem.paths (reindex A σ) (Term.reindex a σ) :=
  homogeneousReindexIso (reindex A (projection A)) (Term.reindex a (projection A)) (generic A) (liftSub A σ)
def point : Term (reindex (reindex R (liftSub A σ)) (pair (𝟙 Δ) (Term.reindex a σ))) := Term.reindex r σ
def oldSub := liftSub (IdentitySystem.paths A a) (liftSub A σ)
def newSub : total (reindex (IdentitySystem.paths A a) (liftSub A σ)) ⟶
    total (IdentitySystem.paths (reindex A σ) (Term.reindex a σ)) :=
  pair (projection (reindex (IdentitySystem.paths A a) (liftSub A σ)))
    (Term.map (Functor.whiskerLeft (projection (reindex (IdentitySystem.paths A a) (liftSub A σ))).mapElements
      (pathsIso A a σ).hom) (generic (reindex (IdentitySystem.paths A a) (liftSub A σ))))
theorem evaluation_reindex :
    liftSub (interval (total (IdentitySystem.paths A a))) (oldSub A a σ) ≫ IdentitySystem.evaluation A a =
      liftSub (interval (total (IdentitySystem.paths (reindex A σ) (Term.reindex a σ)))) (newSub A a σ) ≫
        IdentitySystem.evaluation (reindex A σ) (Term.reindex a σ) ≫ liftSub A σ := by
  rfl
theorem cap_val_heq (x : (total (IdentitySystem.paths A a)).Elements) :
    HEq ((IdentitySystem.cap A a R r).val x)
      (r.val ((IdentitySystem.base A a).mapElements.obj x)) :=
  Term.convert_val_heq _ _ _
theorem map_val_heq (x : (total A).Elements) (p : (IdentitySystem.paths A a).obj x) :
    HEq ((IdentitySystem.map A a R r FR).app x p)
      ((IdentitySystem.line A a R r FR).val
        ((endpointSub _ true).mapElements.obj (extendObj (IdentitySystem.paths A a) x p))) :=
  Term.convert_val_heq _ _ _
include hFR in
theorem map_reindex :
    Functor.whiskerLeft (liftSub A σ).mapElements (IdentitySystem.map A a R r FR) =
      (pathsIso A a σ).hom ≫ IdentitySystem.map (reindex A σ) (Term.reindex a σ)
        (reindex R (liftSub A σ)) (point A a R r σ) (FR.reindex (liftSub A σ)) := by
  have ho := hFR.uniform (IdentitySystem.evaluation A a) Subcontext.bot (endpoint _ false)
    (IntervalTransport.emptyBox (A := reindex R (IdentitySystem.evaluation A a)) (endpoint _ false) (IdentitySystem.cap A a R r)) (oldSub A a σ)
  have hn := (hFR.reindex (liftSub A σ)).uniform
    (IdentitySystem.evaluation (reindex A σ) (Term.reindex a σ)) Subcontext.bot (endpoint _ false)
    (IntervalTransport.emptyBox (A := reindex (reindex R (liftSub A σ)) (IdentitySystem.evaluation (reindex A σ) (Term.reindex a σ))) (endpoint _ false) (IdentitySystem.cap (reindex A σ) (Term.reindex a σ)
      (reindex R (liftSub A σ)) (point A a R r σ))) (newSub A a σ)
  have hb :
      (IntervalTransport.emptyBox (A := reindex R (IdentitySystem.evaluation A a)) (endpoint _ false) (IdentitySystem.cap A a R r)).reindex (oldSub A a σ) =
      (IntervalTransport.emptyBox (A := reindex (reindex R (liftSub A σ)) (IdentitySystem.evaluation (reindex A σ) (Term.reindex a σ))) (endpoint _ false) (IdentitySystem.cap (reindex A σ) (Term.reindex a σ)
        (reindex R (liftSub A σ)) (point A a R r σ))).reindex (newSub A a σ) := by
    apply OpenBox.ext
    · apply PartialSection.ext
      intro x hx
      exact False.elim hx
    · apply Term.ext
      intro x
      apply eq_of_heq
      exact (cap_val_heq A a R r ((oldSub A a σ).mapElements.obj x)).trans
        (cap_val_heq (reindex A σ) (Term.reindex a σ) (reindex R (liftSub A σ))
          (point A a R r σ) ((newSub A a σ).mapElements.obj x)).symm
  have hf := congrArg (FR.fill
    (liftSub (interval (total (IdentitySystem.paths A a))) (oldSub A a σ) ≫ IdentitySystem.evaluation A a)
    Subcontext.bot (endpoint _ false)) hb
  have h := ho.symm.trans (hf.trans hn)
  ext x p
  have hv := congrArg (fun t => t.val ((endpointSub _ true).mapElements.obj
    (extendObj (reindex (IdentitySystem.paths A a) (liftSub A σ)) x p))) h
  apply eq_of_heq
  apply (map_val_heq A a R r FR ((liftSub A σ).mapElements.obj x) p).trans
  exact (heq_of_eq hv).trans
    (map_val_heq (reindex A σ) (Term.reindex a σ) (reindex R (liftSub A σ))
      (point A a R r σ) (FR.reindex (liftSub A σ)) x ((pathsIso A a σ).hom.app x p)).symm
end SquareKit.Cubical.Cartesian.RecoveryIdentitySubstitution

namespace SquareKit.Cubical.Cartesian.RecoverySectionSubstitution
set_option backward.isDefEq.respectTransparency false
open CategoryTheory StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ}
theorem map_reindex {B : Family Γ} (f : A ⟶ B) (a : Term A) (σ : Δ ⟶ Γ) :
    Term.reindex (Term.map f a) σ = Term.map (Functor.whiskerLeft σ.mapElements f) (Term.reindex a σ) := rfl
theorem map_comp {B C : Family Γ} (f : A ⟶ B) (g : B ⟶ C) (a : Term A) :
    Term.map (f ≫ g) a = Term.map g (Term.map f a) := rfl
theorem extendSection_reindex (c : Contractible A) (a : Term A)
    (Q : Family (total A)) (q : Term (reindex Q (pair (𝟙 Γ) a)))
    (FA : Filling A) (hFA : FA.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) (σ : Δ ⟶ Γ) :
    Term.reindex (extendSection c a Q q FA hFA FQ) (liftSub A σ) =
      extendSection (c.reindex σ) (Term.reindex a σ) (reindex Q (liftSub A σ))
        (RecoveryIdentitySubstitution.point A a Q q σ)
        (FA.reindex σ) (hFA.reindex σ) (FQ.reindex (liftSub A σ)) := by
  unfold extendSection
  dsimp only
  rw [map_reindex, RecoveryIdentitySubstitution.map_reindex A a Q q FQ hFQ σ]
  rw [map_comp]
  have hp := RecoverySubstitution.pathOfContractible_reindex
    (c.reindex (projection A)) (FA.reindex (projection A)) (hFA.reindex (projection A))
    (Term.reindex a (projection A)) (generic A) (liftSub A σ)
  exact congrArg (Term.map _) hp
end SquareKit.Cubical.Cartesian.RecoverySectionSubstitution
end

/- MotiveNaturality -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryMotiveTransport
set_option backward.isDefEq.respectTransparency false
open CategoryTheory StructuredIdentity
universe u
variable {Γ : Context.{u}} (A : Family Γ) (a : Term A)
    {R Q : Family (total A)} (e : R ≅ Q) (r : Term (reindex R (pair (𝟙 Γ) a))) (FR : Filling R)
def point := Term.map (Functor.whiskerLeft (pair (𝟙 Γ) a).mapElements e.hom) r
theorem app_heq {C D : Family Γ} (f : C ⟶ D) {x y : Γ.Elements}
    (h : x = y) {c : C.obj x} {d : C.obj y} (hc : HEq c d) :
    HEq (f.app x c) (f.app y d) := by
  cases h
  cases hc
  rfl
theorem map_transport :
    IdentitySystem.map A a R r FR ≫ e.hom =
      IdentitySystem.map A a Q (point A a e r) (FR.transport e) := by
  have hb :
      (IntervalTransport.emptyBox (A := (reindex Q (IdentitySystem.evaluation A a))) (endpoint _ false)
        (IdentitySystem.cap A a Q (point A a e r))).map
        (Functor.whiskerLeft (IdentitySystem.evaluation A a).mapElements e.inv) =
      IntervalTransport.emptyBox (A := (reindex R (IdentitySystem.evaluation A a))) (endpoint _ false) (IdentitySystem.cap A a R r) := by
    apply OpenBox.ext
    · apply PartialSection.ext
      intro x hx
      exact False.elim hx
    · apply Term.ext
      intro x
      have hn := RecoveryIdentitySubstitution.cap_val_heq A a Q (point A a e r) x
      have ho := RecoveryIdentitySubstitution.cap_val_heq A a R r x
      have hx := congrArg (fun k : total (IdentitySystem.paths A a) ⟶ total A =>
        k.mapElements.obj x) (IdentitySystem.evaluation_zero A a)
      apply eq_of_heq
      exact (app_heq e.inv hx hn).trans ((heq_of_eq (e.hom_inv_id_app_apply _ _)).trans ho.symm)
  have hl : IdentitySystem.line A a Q (point A a e r) (FR.transport e) =
      Term.map (Functor.whiskerLeft (IdentitySystem.evaluation A a).mapElements e.hom)
        (IdentitySystem.line A a R r FR) := by
    dsimp only [IdentitySystem.line, Filling.transport]
    rw [hb]
  ext x p
  let z := extendObj (IdentitySystem.paths A a) x p
  have hy := congrArg (fun k : total (IdentitySystem.paths A a) ⟶ total A =>
    k.mapElements.obj z) (IdentitySystem.evaluation_one A a)
  have hm := RecoveryIdentitySubstitution.map_val_heq A a R r FR x p
  have hn := RecoveryIdentitySubstitution.map_val_heq A a Q (point A a e r) (FR.transport e) x p
  have hv := congrArg (fun t => t.val ((endpointSub _ true).mapElements.obj z)) hl
  apply eq_of_heq
  exact (app_heq e.hom hy.symm hm).trans ((heq_of_eq hv.symm).trans hn.symm)
theorem extendSection_transport (c : Contractible A) (FA : Filling A) (hFA : FA.Lawful) :
    Term.map e.hom (UaComparison.extendSection c a R r FA hFA FR) =
      UaComparison.extendSection c a Q (point A a e r) FA hFA (FR.transport e) := by
  unfold UaComparison.extendSection
  change Term.map (IdentitySystem.map A a R r FR ≫ e.hom) _ = _
  rw [map_transport]
end SquareKit.Cubical.Cartesian.RecoveryMotiveTransport

namespace SquareKit.Cubical.Cartesian.RecoveryMotiveNaturality
set_option backward.isDefEq.respectTransparency false
open CategoryTheory StructuredIdentity
universe u
variable {Γ : Context.{u}} (A : Family Γ) (a : Term A)
    {R Q : Family (total A)} (f : R ⟶ Q) (r : Term (reindex R (pair (𝟙 Γ) a)))
    (FR : Filling R) (FQ : Filling Q)
def point := Term.map (Functor.whiskerLeft (pair (𝟙 Γ) a).mapElements f) r
theorem app_heq {C D : Family Γ} (f : C ⟶ D) {x y : Γ.Elements}
    (h : x = y) {c : C.obj x} {d : C.obj y} (hc : HEq c d) :
    HEq (f.app x c) (f.app y d) := by
  cases h
  cases hc
  rfl

theorem map_naturality
    (hf : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total A) (φ : Subcontext Δ) (v : Term (interval Δ))
      (b : OpenBox (reindex R p) φ v),
      Term.map (Functor.whiskerLeft p.mapElements f) (FR.fill p φ v b) =
        FQ.fill p φ v (b.map (Functor.whiskerLeft p.mapElements f))) :
    IdentitySystem.map A a R r FR ≫ f = IdentitySystem.map A a Q (point A a f r) FQ := by
  have hb :
      (IntervalTransport.emptyBox (A := (reindex R (IdentitySystem.evaluation A a))) (endpoint _ false) (IdentitySystem.cap A a R r)).map
        (Functor.whiskerLeft (IdentitySystem.evaluation A a).mapElements f) =
      IntervalTransport.emptyBox (A := (reindex Q (IdentitySystem.evaluation A a))) (endpoint _ false) (IdentitySystem.cap A a Q (point A a f r)) := by
    apply OpenBox.ext
    · apply PartialSection.ext
      intro x hx
      exact False.elim hx
    · apply Term.ext
      intro x
      have hs := RecoveryIdentitySubstitution.cap_val_heq A a R r x
      have ht := RecoveryIdentitySubstitution.cap_val_heq A a Q (point A a f r) x
      have hx := congrArg (fun k : total (IdentitySystem.paths A a) ⟶ total A =>
        k.mapElements.obj x) (IdentitySystem.evaluation_zero A a)
      apply eq_of_heq
      exact (app_heq f hx hs).trans ht.symm
  have hl := hf (IdentitySystem.evaluation A a) Subcontext.bot (endpoint _ false)
    (IntervalTransport.emptyBox (A := _) (endpoint _ false) (IdentitySystem.cap A a R r))
  rw [hb] at hl
  ext x p
  let z := extendObj (IdentitySystem.paths A a) x p
  have hy := congrArg (fun k : total (IdentitySystem.paths A a) ⟶ total A =>
    k.mapElements.obj z) (IdentitySystem.evaluation_one A a)
  have hs := RecoveryIdentitySubstitution.map_val_heq A a R r FR x p
  have ht := RecoveryIdentitySubstitution.map_val_heq A a Q (point A a f r) FQ x p
  have hv := congrArg (fun t => t.val ((endpointSub _ true).mapElements.obj z)) hl
  apply eq_of_heq
  exact (app_heq f hy.symm hs).trans ((heq_of_eq hv).trans ht.symm)
theorem extendSection_naturality
    (hf : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total A) (φ : Subcontext Δ) (v : Term (interval Δ))
      (b : OpenBox (reindex R p) φ v),
      Term.map (Functor.whiskerLeft p.mapElements f) (FR.fill p φ v b) =
        FQ.fill p φ v (b.map (Functor.whiskerLeft p.mapElements f)))
    (c : Contractible A) (FA : Filling A) (hFA : FA.Lawful) :
    Term.map f (UaComparison.extendSection c a R r FA hFA FR) =
      UaComparison.extendSection c a Q (point A a f r) FA hFA FQ := by
  unfold UaComparison.extendSection
  change Term.map (IdentitySystem.map A a R r FR ≫ f) _ = _
  rw [map_naturality A a f r FR FQ hf]
end SquareKit.Cubical.Cartesian.RecoveryMotiveNaturality

namespace SquareKit.Cubical.Cartesian.RecoverySigmaProjection
set_option backward.isDefEq.respectTransparency false
open CategoryTheory StructuredIdentity
universe u
variable {Γ : Context.{u}}
def first (X : Family Γ) (Y : Family (total X)) : sigma X Y ⟶ X where
  app _ := TypeCat.ofHom Sigma.fst
  naturality _ _ _ := rfl
theorem fill_first {X : Family Γ} {Y : Family (total X)}
    (FX : Filling X) (hFX : FX.Lawful) (FY : Filling Y)
    {Δ : Context.{u}} (p : total (interval Δ) ⟶ Γ) (φ : Subcontext Δ) (v : Term (interval Δ))
    (b : OpenBox (reindex (sigma X Y) p) φ v) :
    Term.map (Functor.whiskerLeft p.mapElements (first X Y)) ((sigmaFilling FX hFX FY).fill p φ v b) =
      FX.fill p φ v (b.map (Functor.whiskerLeft p.mapElements (first X Y))) := rfl
theorem extendSection_first {A : Family Γ} (c : Contractible A) (a : Term A)
    (X : Family (total A)) (Y : Family (total X))
    (r : Term (reindex (sigma X Y) (pair (𝟙 Γ) a)))
    (FA : Filling A) (hFA : FA.Lawful) (FX : Filling X) (hFX : FX.Lawful) (FY : Filling Y) :
    Term.map (first X Y) (UaComparison.extendSection c a (sigma X Y) r FA hFA (sigmaFilling FX hFX FY)) =
      UaComparison.extendSection c a X (RecoveryMotiveNaturality.point A a (first X Y) r) FA hFA FX :=
  RecoveryMotiveNaturality.extendSection_naturality A a (first X Y) r (sigmaFilling FX hFX FY) FX
    (fill_first FX hFX FY) c FA hFA
end SquareKit.Cubical.Cartesian.RecoverySigmaProjection
end

/- PiSubstitution -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian
open CategoryTheory
universe u
namespace FunctionFilling
variable {Γ Δ E : Context.{u}} {A : Family Γ} {B : Family (total A)}
    (F : Filling A) (hF : F.Lawful) (G : Filling B)
    (σ : E ⟶ Γ) (p : total (interval Δ) ⟶ E) (φ : Subcontext Δ) (r : Term (interval Δ))
    (b : OpenBox (reindex (pi A B) (p ≫ σ)) φ r)
theorem argument_reindex : argument (F.reindex σ) p = argument F (p ≫ σ) := rfl
theorem body_reindex :
    body (F.reindex σ) (hF.reindex σ) (G.reindex (liftSub A σ)) p φ r
      (b.map (Functor.whiskerLeft p.mapElements (piReindex A B σ))) =
    body F hF G (p ≫ σ) φ r b := rfl
theorem fill_reindex :
    fill (F.reindex σ) (hF.reindex σ) (G.reindex (liftSub A σ)) p φ r
      (b.map (Functor.whiskerLeft p.mapElements (piReindex A B σ))) =
    Term.map (Functor.whiskerLeft p.mapElements (piReindex A B σ)) (fill F hF G (p ≫ σ) φ r b) := by
  apply Term.map_injective_of_iso (piReindexIso (reindex A σ) (reindex B (liftSub A σ)) p)
  exact (fill_normalize (F.reindex σ) (hF.reindex σ) (G.reindex (liftSub A σ)) p φ r _).trans
    ((congrArg lam (body_reindex F hF G σ p φ r b)).trans (fill_normalize F hF G (p ≫ σ) φ r b).symm)
end FunctionFilling
end SquareKit.Cubical.Cartesian
end

/- PiNaturality -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian
open CategoryTheory
universe u
theorem Term.map_convert_sub {Γ Δ : Context.{u}} {A B : Family Γ} (η : A ⟶ B)
    {p q : Δ ⟶ Γ} (e : p = q) (t : Term (Cartesian.reindex A p)) :
    Term.map (Functor.whiskerLeft q.mapElements η) (Term.convert (congrArg (Cartesian.reindex A) e) t) =
      Term.convert (congrArg (Cartesian.reindex B) e) (Term.map (Functor.whiskerLeft p.mapElements η) t) := by
  cases e
  rfl
theorem Filling.transport_eq {Γ : Context.{u}} {A B : Family Γ}
    (F : Filling A) (G : Filling B) (e : A ≅ B)
    (h : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ Γ) (φ : Subcontext Δ) (r : Term (interval Δ))
      (b : OpenBox (Cartesian.reindex A p) φ r),
      G.fill p φ r (b.map (Functor.whiskerLeft p.mapElements e.hom)) =
        Term.map (Functor.whiskerLeft p.mapElements e.hom) (F.fill p φ r b)) :
    F.transport e = G := by
  apply Filling.ext
  intro Δ p φ r b
  exact (h p φ r (b.map (Functor.whiskerLeft p.mapElements e.inv))).symm.trans
    (congrArg (G.fill p φ r) (OpenBox.map_iso_roundtrip (Functor.isoWhiskerLeft p.mapElements e) b))
theorem Filling.transport_trans {Γ : Context.{u}} {A B C : Family Γ}
    (F : Filling A) (e : A ≅ B) (d : B ≅ C) :
    (F.transport e).transport d = F.transport (e.trans d) := rfl
theorem piFilling_reindex_iso {Γ Δ : Context.{u}} {A : Family Γ} {B : Family (total A)}
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (σ : Δ ⟶ Γ) :
    ((piFilling F hF G).reindex σ).transport (piReindexIso A B σ) =
      piFilling (F.reindex σ) (hF.reindex σ) (G.reindex (liftSub A σ)) :=
  Filling.transport_eq _ _ _ (FunctionFilling.fill_reindex F hF G σ)
namespace RecoveryPiNaturality
open FunctionFilling EquivalenceFamilies
variable {Γ Δ : Context.{u}} {A : Family Γ} {B C : Family (total A)}
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (H : Filling C) (η : B ⟶ C)
    (hf : ∀ {Θ : Context.{u}} (p : total (interval Θ) ⟶ total A) (φ : Subcontext Θ) (r : Term (interval Θ))
      (b : OpenBox (Cartesian.reindex B p) φ r),
      H.fill p φ r (b.map (Functor.whiskerLeft p.mapElements η)) =
        Term.map (Functor.whiskerLeft p.mapElements η) (G.fill p φ r b))
include hf in
theorem body_map (p : total (interval Δ) ⟶ Γ) (φ : Subcontext Δ) (r : Term (interval Δ))
    (b : OpenBox (Cartesian.reindex (pi A B) p) φ r) :
    body F hF H p φ r (b.map (Functor.whiskerLeft p.mapElements (piSecondMap A η))) =
      Term.map (Functor.whiskerLeft (liftSub A p).mapElements η) (body F hF G p φ r b) := by
  have hb :
      OpenBox.applyAlong p φ r (b.map (Functor.whiskerLeft p.mapElements (piSecondMap A η)))
        (argumentProjection p) (argument F p) =
      (OpenBox.applyAlong p φ r b (argumentProjection p) (argument F p)).map
        (Functor.whiskerLeft (pair (argumentPath p) (argument F p)).mapElements η) := by
    apply OpenBox.ext
    · apply PartialSection.ext
      intro x hx
      rfl
    · apply Term.ext
      intro x
      rfl
  have ep : graph (target (A := A) p) ≫ pair (argumentPath p) (argument F p) = liftSub A p := by
    ext I z
    exact congrArg (Sigma.mk _) (congrArg (fun t => t.val ((total (Cartesian.reindex A p)).elementsMk I z))
      (argument_target F hF p))
  unfold body bodyAlong
  rw [Term.map_convert_sub η ep]
  congr 1
  unfold Filling.comp
  rw [hb, hf]
  rfl
include hf in
theorem fill_map (p : total (interval Δ) ⟶ Γ) (φ : Subcontext Δ) (r : Term (interval Δ))
    (b : OpenBox (Cartesian.reindex (pi A B) p) φ r) :
    (piFilling F hF H).fill p φ r (b.map (Functor.whiskerLeft p.mapElements (piSecondMap A η))) =
      Term.map (Functor.whiskerLeft p.mapElements (piSecondMap A η)) ((piFilling F hF G).fill p φ r b) := by
  apply Term.map_injective_of_iso (piReindexIso A C p)
  change Term.map (piReindex A C p) _ = _
  dsimp only [piFilling]
  rw [fill_normalize, body_map F hF G H η hf]
  exact (congrArg (Term.map (piSecondMap (Cartesian.reindex A p)
    (Functor.whiskerLeft (liftSub A p).mapElements η))) (fill_normalize F hF G p φ r b)).symm
theorem piFilling_transportSecond (i : B ≅ C) :
    (piFilling F hF G).transport (piSecondIso A i) = piFilling F hF (G.transport i) := by
  apply Filling.transport_eq
  intro Θ p φ r b
  apply fill_map F hF G (G.transport i) i.hom _ p φ r b
  intro Ω q ψ v z
  change Term.map (Functor.whiskerLeft q.mapElements i.hom)
    (G.fill q ψ v ((z.map (Functor.whiskerLeft q.mapElements i.hom)).map
      (Functor.whiskerLeft q.mapElements i.inv))) = _
  exact congrArg (fun box => Term.map (Functor.whiskerLeft q.mapElements i.hom) (G.fill q ψ v box))
    (OpenBox.map_iso_roundtrip (Functor.isoWhiskerLeft q.mapElements i).symm z)
end RecoveryPiNaturality
end SquareKit.Cubical.Cartesian
end

/- MapsFilling -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
abbrev mapsFilling (F : Filling A) (hF : F.Lawful) (G : Filling B) : Filling (maps A B) :=
  piFilling F hF (G.reindex (projection A))
theorem mapsFilling_lawful (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful) :
    (mapsFilling F hF G).Lawful := piFilling_lawful F hF _ (hG.reindex _)
end SquareKit.Cubical.Cartesian.EquivalenceFamilies
end

/- EquivalenceMapPart -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryEquivalenceMapPart
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
theorem decoded_map (s : Term (equiv A B)) :
    ((equivSections A B).symm s).1 = (mapSections A B).symm (sigmaFst s) := rfl
theorem pi_projection_app (T : Family Γ) (X : Family (total T)) (Y : Family (total X))
    (s : Term (pi T (sigma X Y))) :
    app (Term.map (piSecondMap T (RecoverySigmaProjection.first X Y)) s) = sigmaFst (app s) := rfl
theorem extendPiSigma_first {D : Family Γ} (c : Contractible D) (a : Term D)
    (T : Family (total D)) (X : Family (total T)) (Y : Family (total X))
    (r : Term (reindex (pi T (sigma X Y)) (pair (𝟙 Γ) a)))
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FX : Filling X) (hFX : FX.Lawful) (FY : Filling Y) :
    Term.map (piSecondMap T (RecoverySigmaProjection.first X Y))
      (extendSection c a (pi T (sigma X Y)) r FD hFD (piFilling FT hFT (sigmaFilling FX hFX FY))) =
    extendSection c a (pi T X)
      (RecoveryMotiveNaturality.point D a (piSecondMap T (RecoverySigmaProjection.first X Y)) r)
      FD hFD (piFilling FT hFT FX) := by
  apply RecoveryMotiveNaturality.extendSection_naturality
  intro Δ p φ v b
  exact (RecoveryPiNaturality.fill_map FT hFT (sigmaFilling FX hFX FY) FX (RecoverySigmaProjection.first X Y)
    (fun p φ v b => (RecoverySigmaProjection.fill_first FX hFX FY p φ v b).symm) p φ v b).symm
noncomputable def seed {D : Family Γ} (a : Term D) (T : Family (total D))
    (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (E : HomotopyEquivalence f) : Term (reindex (pi T (equiv R Q)) (pair (𝟙 Γ) a)) :=
  Term.map (piReindexIso T (equiv R Q) (pair (𝟙 Γ) a)).inv
    (lam (equivReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) ⟨f,E⟩))
noncomputable def mapSeed {D : Family Γ} (a : Term D) (T : Family (total D))
    (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a))) :
    Term (reindex (pi T (maps R Q)) (pair (𝟙 Γ) a)) :=
  Term.map (piReindexIso T (maps R Q) (pair (𝟙 Γ) a)).inv
    (lam (mapReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) f))
theorem seed_first {D : Family Γ} (a : Term D) (T : Family (total D))
    (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (E : HomotopyEquivalence f) :
    RecoveryMotiveNaturality.point D a
      (piSecondMap T (RecoverySigmaProjection.first (maps R Q) (isEquiv (universalMap R Q))))
      (seed a T R Q f E) = mapSeed a T R Q f := by
  apply Term.map_injective_of_iso (piReindexIso T (maps R Q) (pair (𝟙 Γ) a))
  change Term.map (piSecondMap (reindex T (pair (𝟙 Γ) a))
    (Functor.whiskerLeft (liftSub T (pair (𝟙 Γ) a)).mapElements
      (RecoverySigmaProjection.first (maps R Q) (isEquiv (universalMap R Q)))))
    (Term.map (piReindexIso T (equiv R Q) (pair (𝟙 Γ) a)).hom (seed a T R Q f E)) = _
  have h1 := Term.map_iso_roundtrip (piReindexIso T (equiv R Q) (pair (𝟙 Γ) a)).symm
    (lam (equivReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) ⟨f,E⟩))
  have h2 := Term.map_iso_roundtrip (piReindexIso T (maps R Q) (pair (𝟙 Γ) a)).symm
    (lam (mapReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) f))
  exact (congrArg (Term.map (piSecondMap (reindex T (pair (𝟙 Γ) a))
    (Functor.whiskerLeft (liftSub T (pair (𝟙 Γ) a)).mapElements
      (RecoverySigmaProjection.first (maps R Q) (isEquiv (universalMap R Q)))))) h1).trans h2.symm
theorem equivalenceFromPoint_map {D : Family Γ} (c : Contractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (E : HomotopyEquivalence f)
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) :
    (equivalenceFromPoint c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ).1 =
      (mapSections R Q).symm (app (extendSection c a (pi T (maps R Q))
        (RecoveryMotiveNaturality.point D a
          (piSecondMap T (RecoverySigmaProjection.first (maps R Q) (isEquiv (universalMap R Q))))
          (seed a T R Q f E)) FD hFD (piFilling FT hFT (mapsFilling FR hFR FQ)))) := by
  change ((equivSections R Q).symm (app (extendSection c a (pi T (equiv R Q))
    (seed a T R Q f E) FD hFD (piFilling FT hFT (equivFilling FR hFR FQ hFQ))))).1 = _
  rw [decoded_map]
  apply congrArg (mapSections R Q).symm
  have h := congrArg app (extendPiSigma_first c a T (maps R Q) (isEquiv (universalMap R Q))
    (seed a T R Q f E) FD hFD FT hFT (mapsFilling FR hFR FQ) (mapsFilling_lawful FR hFR FQ hFQ)
    (isEquivFilling (universalMap R Q) (FR.reindex (projection (maps R Q))) (hFR.reindex _)
      (FQ.reindex (projection (maps R Q))) (hFQ.reindex _)))
  exact (pi_projection_app T (maps R Q) (isEquiv (universalMap R Q)) _).symm.trans h
end SquareKit.Cubical.Cartesian.RecoveryEquivalenceMapPart
end

/- PiMapsSubstitution -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryMapFamilySubstitution
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ}
def mapsIso (σ : Δ ⟶ Γ) : reindex (maps A B) σ ≅ maps (reindex A σ) (reindex B σ) :=
  piReindexIso A (reindex B (projection A)) σ
theorem mapsFilling_reindex (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (σ : Δ ⟶ Γ) :
    ((mapsFilling FA hFA FB).reindex σ).transport (mapsIso σ) =
      mapsFilling (FA.reindex σ) (hFA.reindex σ) (FB.reindex σ) := by
  exact piFilling_reindex_iso FA hFA (FB.reindex (projection A)) σ
theorem mapSections_baseChange {Θ : Context.{u}} (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)
    (f : reindex A (τ ≫ σ) ⟶ reindex B (τ ≫ σ)) :
    Term.map (Functor.whiskerLeft τ.mapElements (mapsIso (A := A) (B := B) σ).hom)
      (mapReindexSections A B (τ ≫ σ) f) =
      mapReindexSections (reindex A σ) (reindex B σ) τ f := by
  apply Term.map_injective_of_iso (piReindexIso (reindex A σ)
    (reindex (reindex B σ) (projection (reindex A σ))) τ)
  have h1 := Term.map_iso_roundtrip (piReindexIso A (reindex B (projection A)) (τ ≫ σ)).symm (encodeMap f)
  have h2 := Term.map_iso_roundtrip (piReindexIso (reindex A σ)
    (reindex (reindex B σ) (projection (reindex A σ))) τ).symm (encodeMap f)
  exact h1.trans h2.symm
end SquareKit.Cubical.Cartesian.RecoveryMapFamilySubstitution

namespace SquareKit.Cubical.Cartesian.RecoveryPiMapsSubstitution
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} (T : Family Γ) (R Q : Family (total T)) (σ : Δ ⟶ Γ)
def comparison : reindex (pi T (maps R Q)) σ ≅
    pi (reindex T σ) (maps (reindex R (liftSub T σ)) (reindex Q (liftSub T σ))) :=
  piReindexIso T (maps R Q) σ ≪≫
    piSecondIso (reindex T σ) (RecoveryMapFamilySubstitution.mapsIso (liftSub T σ))
theorem filling (FT : Filling T) (hFT : FT.Lawful) (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) :
    ((piFilling FT hFT (mapsFilling FR hFR FQ)).reindex σ).transport (comparison T R Q σ) =
      piFilling (FT.reindex σ) (hFT.reindex σ)
        (mapsFilling (FR.reindex (liftSub T σ)) (hFR.reindex _) (FQ.reindex (liftSub T σ))) := by
  unfold comparison
  rw [← Filling.transport_trans, piFilling_reindex_iso, RecoveryPiNaturality.piFilling_transportSecond,
    RecoveryMapFamilySubstitution.mapsFilling_reindex]
end SquareKit.Cubical.Cartesian.RecoveryPiMapsSubstitution
end

/- MapExtension -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryMapSeedSubstitution
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies RecoveryEquivalenceMapPart
universe u
variable {Γ Δ : Context.{u}} {D : Family Γ} (a : Term D) (T : Family (total D))
    (R Q : Family (total T)) (σ : Δ ⟶ Γ)
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
theorem seed_normalize :
    Term.map (piReindex T (maps R Q) (σ ≫ pair (𝟙 Γ) a)) (Term.reindex (mapSeed a T R Q f) σ) =
      lam (Term.reindex (mapReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) f)
        (liftSub (reindex T (pair (𝟙 Γ) a)) σ)) := by
  have h := congrArg (fun t => Term.map
    (piReindex (reindex T (pair (𝟙 Γ) a)) (reindex (maps R Q) (liftSub T (pair (𝟙 Γ) a))) σ)
    (Term.reindex t σ))
    (Term.map_iso_roundtrip (piReindexIso T (maps R Q) (pair (𝟙 Γ) a)).symm
      (lam (mapReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) f)))
  exact h
theorem seed_reindex :
    Term.map (Functor.whiskerLeft (pair (A := reindex D σ) (𝟙 Δ) (Term.reindex a σ)).mapElements
      (RecoveryPiMapsSubstitution.comparison T R Q (liftSub D σ)).hom)
      (Term.reindex (mapSeed a T R Q f) σ) =
    mapSeed (Term.reindex a σ) (reindex T (liftSub D σ))
      (reindex R (liftSub T (liftSub D σ))) (reindex Q (liftSub T (liftSub D σ)))
      (Functor.whiskerLeft (liftSub (reindex T (pair (𝟙 Γ) a)) σ).mapElements f) := by
  let δ := liftSub D σ
  let τ := liftSub T δ
  let ρ := pair (A := reindex D σ) (𝟙 Δ) (Term.reindex a σ)
  let ν := liftSub (reindex T δ) ρ
  let χ := liftSub (reindex T (pair (𝟙 Γ) a)) σ
  let f' := Functor.whiskerLeft χ.mapElements f
  let j := Functor.whiskerLeft ν.mapElements
    (RecoveryMapFamilySubstitution.mapsIso (A := R) (B := Q) τ).hom
  have hs : Term.map j (Term.reindex (mapReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) f) χ) =
      mapReindexSections (reindex R τ) (reindex Q τ) ν f' :=
    (congrArg (Term.map j) (mapReindexSections_comp R Q (liftSub T (pair (𝟙 Γ) a)) χ f)).trans
      (RecoveryMapFamilySubstitution.mapSections_baseChange τ ν f')
  apply Term.map_injective_of_iso (piReindexIso (reindex T δ) (maps (reindex R τ) (reindex Q τ)) ρ)
  have hn := congrArg (Term.map (piSecondMap (reindex (reindex T δ) ρ) j)) (seed_normalize a T R Q σ f)
  have ht := Term.map_iso_roundtrip
    (piReindexIso (reindex T δ) (maps (reindex R τ) (reindex Q τ)) ρ).symm
    (lam (mapReindexSections (reindex R τ) (reindex Q τ) ν f'))
  exact hn.trans ((congrArg lam hs).trans ht.symm)
end SquareKit.Cubical.Cartesian.RecoveryMapSeedSubstitution

namespace SquareKit.Cubical.Cartesian.RecoveryMapExtensionSubstitution
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies StructuredIdentity.UaComparison RecoveryEquivalenceMapPart
universe u
variable {Γ Δ : Context.{u}} {D : Family Γ}
noncomputable def sectionOf (c : Contractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) : Term (pi T (maps R Q)) :=
  extendSection c a (pi T (maps R Q)) (mapSeed a T R Q f) FD hFD (piFilling FT hFT (mapsFilling FR hFR FQ))
theorem section_reindex (c : Contractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) (σ : Δ ⟶ Γ) :
    Term.map (RecoveryPiMapsSubstitution.comparison T R Q (liftSub D σ)).hom
      (Term.reindex (sectionOf c a T R Q f FD hFD FT hFT FR hFR FQ) (liftSub D σ)) =
    sectionOf (c.reindex σ) (Term.reindex a σ) (reindex T (liftSub D σ))
      (reindex R (liftSub T (liftSub D σ))) (reindex Q (liftSub T (liftSub D σ)))
      (Functor.whiskerLeft (liftSub (reindex T (pair (𝟙 Γ) a)) σ).mapElements f)
      (FD.reindex σ) (hFD.reindex σ) (FT.reindex (liftSub D σ)) (hFT.reindex _)
      (FR.reindex (liftSub T (liftSub D σ))) (hFR.reindex _) (FQ.reindex (liftSub T (liftSub D σ))) := by
  let J := RecoveryPiMapsSubstitution.comparison T R Q (liftSub D σ)
  let F := piFilling FT hFT (mapsFilling FR hFR FQ)
  have hs := RecoverySectionSubstitution.extendSection_reindex c a (pi T (maps R Q))
    (mapSeed a T R Q f) FD hFD F (piFilling_lawful FT hFT _ (mapsFilling_lawful FR hFR FQ hFQ)) σ
  have ht := RecoveryMotiveTransport.extendSection_transport (reindex D σ) (Term.reindex a σ) J
    (RecoveryIdentitySubstitution.point D a (pi T (maps R Q)) (mapSeed a T R Q f) σ)
    (F.reindex (liftSub D σ)) (c.reindex σ) (FD.reindex σ) (hFD.reindex σ)
  have hf := RecoveryPiMapsSubstitution.filling T R Q (liftSub D σ) FT hFT FR hFR FQ
  have hp := RecoveryMapSeedSubstitution.seed_reindex a T R Q σ f
  unfold sectionOf
  exact (congrArg (Term.map J.hom) hs).trans (ht.trans (by
    rw [hf]
    exact congrArg (fun z => extendSection (c.reindex σ) (Term.reindex a σ) _ z
      (FD.reindex σ) (hFD.reindex σ) _) hp))
theorem decodeMap_reindex {X Y : Family Γ} (s : Term (maps X Y)) (σ : Δ ⟶ Γ) :
    EquivalenceFamilies.decodeMap (Term.map (RecoveryMapFamilySubstitution.mapsIso (A := X) (B := Y) σ).hom (Term.reindex s σ)) =
      Functor.whiskerLeft σ.mapElements (EquivalenceFamilies.decodeMap s) := rfl
noncomputable def mapOf (c : Contractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) : R ⟶ Q :=
  EquivalenceFamilies.decodeMap (app (sectionOf c a T R Q f FD hFD FT hFT FR hFR FQ))
theorem map_reindex (c : Contractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft (liftSub T (liftSub D σ)).mapElements
      (mapOf c a T R Q f FD hFD FT hFT FR hFR FQ) =
    mapOf (c.reindex σ) (Term.reindex a σ) (reindex T (liftSub D σ))
      (reindex R (liftSub T (liftSub D σ))) (reindex Q (liftSub T (liftSub D σ)))
      (Functor.whiskerLeft (liftSub (reindex T (pair (𝟙 Γ) a)) σ).mapElements f)
      (FD.reindex σ) (hFD.reindex σ) (FT.reindex (liftSub D σ)) (hFT.reindex _)
      (FR.reindex (liftSub T (liftSub D σ))) (hFR.reindex _) (FQ.reindex (liftSub T (liftSub D σ))) := by
  have hs := section_reindex c a T R Q f FD hFD FT hFT FR hFR FQ hFQ σ
  exact (decodeMap_reindex (app (sectionOf c a T R Q f FD hFD FT hFT FR hFR FQ))
    (liftSub T (liftSub D σ))).symm.trans (congrArg (fun s => EquivalenceFamilies.decodeMap (app s)) hs)
theorem actual_map (c : Contractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (E : HomotopyEquivalence f)
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) :
    (equivalenceFromPoint c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ).1 =
      mapOf c a T R Q f FD hFD FT hFT FR hFR FQ := by
  rw [equivalenceFromPoint_map, seed_first]
  rfl
theorem actual_map_reindex (c : Contractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (E : HomotopyEquivalence f)
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft (liftSub T (liftSub D σ)).mapElements
      (equivalenceFromPoint c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ).1 =
    (equivalenceFromPoint (c.reindex σ) (Term.reindex a σ) (reindex T (liftSub D σ))
      (reindex R (liftSub T (liftSub D σ))) (reindex Q (liftSub T (liftSub D σ)))
      (Functor.whiskerLeft (liftSub (reindex T (pair (𝟙 Γ) a)) σ).mapElements f)
      (E.reindex (liftSub (reindex T (pair (𝟙 Γ) a)) σ))
      (FD.reindex σ) (hFD.reindex σ) (FT.reindex (liftSub D σ)) (hFT.reindex _)
      (FR.reindex (liftSub T (liftSub D σ))) (hFR.reindex _)
      (FQ.reindex (liftSub T (liftSub D σ))) (hFQ.reindex _)).1 := by
  rw [actual_map, actual_map]
  exact map_reindex c a T R Q f FD hFD FT hFT FR hFR FQ hFQ σ
end SquareKit.Cubical.Cartesian.RecoveryMapExtensionSubstitution
end
