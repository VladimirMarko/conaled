import SquareKit.SmoothEtalePullbackSymmetry
import SquareKit.SmoothNativeGroupoid

/-! Smooth action pairing derived from pointwise unique arrows and étale projections. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.SmoothNativePrincipalBundle.Pairing
open ManifoldRealization SmoothEtalePullback
open scoped Manifold ContDiff
variable {m n k l : ℕ} {E A B O : Type}
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace B] [ChartedSpace (Space k) B] [IsManifold (modelWithCorners k) ∞ B]
  [TopologicalSpace O] [ChartedSpace (Space l) O] [IsManifold (modelWithCorners l) ∞ O]
  {p : E → B} {a : E → O} {t : A → O}
  (hp : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners k) ∞ p)
  (ha : ContMDiff (modelWithCorners m) (modelWithCorners l) ∞ a)
  (ht : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners l) ∞ t)
  (act : Model ha ht → E) (hc : Continuous act)
  (hinv : ∀ q, p (act q) = p q.val.1)

abbrev EqualBase := Model hp.contMDiff hp

def pairing : Model ha ht → EqualBase hp := fun q => ⟨(act q,q.val.1),hinv q⟩

include hc in
omit [IsManifold (modelWithCorners m) ∞ E] [IsManifold (modelWithCorners n) ∞ A]
  [IsManifold (modelWithCorners k) ∞ B] [IsManifold (modelWithCorners l) ∞ O] in
theorem pairing_continuous : Continuous (pairing hp ha ht act hinv) := by
  unfold pairing
  fun_prop

/-- Pointwise principality chooses an actual anchored arrow, not a smooth inverse. -/
def UniqueArrows : Prop := ∀ (x y : E), p x = p y →
  ∃! g : {g : A // a y = t g}, act ⟨(y,g.val),g.property⟩ = x

variable (hu : UniqueArrows (p := p) ha ht act)

include hu in
omit [IsManifold (modelWithCorners m) ∞ E] [IsManifold (modelWithCorners n) ∞ A]
  [IsManifold (modelWithCorners k) ∞ B] [IsManifold (modelWithCorners l) ∞ O] in
theorem pairing_bijective : Function.Bijective (pairing hp ha ht act hinv) := by
  constructor
  · intro q r he
    rcases q with ⟨⟨y,g⟩,hg⟩
    rcases r with ⟨⟨z,h⟩,hh⟩
    have hyz : y = z := congrArg (fun w : EqualBase hp => w.val.2) he
    subst z
    have hac : act ⟨(y,g),hg⟩ = act ⟨(y,h),hh⟩ :=
      congrArg (fun w : EqualBase hp => w.val.1) he
    obtain ⟨j,hj,hunique⟩ := hu (act ⟨(y,g),hg⟩) y (hinv ⟨(y,g),hg⟩)
    have hgh : (⟨g,hg⟩ : {g : A // a y = t g}) = ⟨h,hh⟩ :=
      (hunique ⟨g,hg⟩ rfl).trans (hunique ⟨h,hh⟩ hac.symm).symm
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val hgh))
  · intro z
    obtain ⟨g,hg,_⟩ := hu z.val.1 z.val.2 z.property
    exact ⟨⟨(z.val.2,g.val),g.property⟩, Subtype.ext (Prod.ext hg rfl)⟩

omit [IsManifold (modelWithCorners m) ∞ E] [IsManifold (modelWithCorners n) ∞ A]
  [IsManifold (modelWithCorners k) ∞ B] [IsManifold (modelWithCorners l) ∞ O] in
/-- The actual pairing's bijectivity recovers the pointwise unique-arrow contract. -/
theorem uniqueArrows_of_pairing_bijective
    (hb : Function.Bijective (pairing hp ha ht act hinv)) : UniqueArrows (p := p) ha ht act := by
  intro x y hxy
  obtain ⟨⟨⟨z,g⟩,hg⟩,he⟩ := hb.2 ⟨(x,y),hxy⟩
  have hz : z = y := congrArg (fun q : EqualBase hp => q.val.2) he
  subst z
  have hx : act ⟨(y,g),hg⟩ = x := congrArg (fun q : EqualBase hp => q.val.1) he
  refine ⟨⟨g,hg⟩,hx,?_⟩
  intro j hj
  apply Subtype.ext
  have hq : (⟨(y,j.val),j.property⟩ : Model ha ht) = ⟨(y,g),hg⟩ :=
    hb.1 (Subtype.ext (Prod.ext (hj.trans hx.symm) rfl))
  exact congrArg (fun q : Model ha ht => q.val.2) hq

/-- Étaleness and continuity upgrade unique pointwise transport to smooth division. -/
def diffeomorph : Diffeomorph (modelWithCorners m) (modelWithCorners m)
    (Model ha ht) (EqualBase hp) ∞ :=
  SmoothEtaleMaps.diffeomorphOver (model_first_localDiffeomorph ha ht)
    (model_second_localDiffeomorph hp hp) (pairing hp ha ht act hinv)
    (pairing_continuous hp ha ht act hc hinv) (pairing_bijective hp ha ht act hinv hu) rfl

def division : EqualBase hp → A := fun z => (diffeomorph hp ha ht act hc hinv hu).symm z |>.val.2

theorem division_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞
    (division hp ha ht act hc hinv hu) :=
  (model_second_smooth ha ht).comp (diffeomorph hp ha ht act hc hinv hu).contMDiff_invFun

omit [IsManifold (modelWithCorners n) ∞ A] [IsManifold (modelWithCorners l) ∞ O] in
theorem division_pairing (q : Model ha ht) :
    division hp ha ht act hc hinv hu (pairing hp ha ht act hinv q) = q.val.2 :=
  congrArg (fun w : Model ha ht => w.val.2) ((diffeomorph hp ha ht act hc hinv hu).toEquiv.symm_apply_apply q)

omit [IsManifold (modelWithCorners n) ∞ A] [IsManifold (modelWithCorners l) ∞ O] in
theorem inverse_first (z : EqualBase hp) :
    ((diffeomorph hp ha ht act hc hinv hu).symm z).val.1 = z.val.2 :=
  congrArg (fun w : EqualBase hp => w.val.2)
    ((diffeomorph hp ha ht act hc hinv hu).toEquiv.apply_symm_apply z)

omit [IsManifold (modelWithCorners n) ∞ A] [IsManifold (modelWithCorners l) ∞ O] in
theorem division_target (z : EqualBase hp) :
    t (division hp ha ht act hc hinv hu z) = a z.val.2 :=
  ((diffeomorph hp ha ht act hc hinv hu).symm z).property.symm.trans
    (congrArg a (inverse_first hp ha ht act hc hinv hu z))

omit [IsManifold (modelWithCorners n) ∞ A] [IsManifold (modelWithCorners l) ∞ O] in
theorem division_spec (z : EqualBase hp) :
    act ((diffeomorph hp ha ht act hc hinv hu).symm z) = z.val.1 :=
  congrArg (fun w : EqualBase hp => w.val.1)
    ((diffeomorph hp ha ht act hc hinv hu).toEquiv.apply_symm_apply z)

end SquareKit.SmoothNativePrincipalBundle.Pairing

namespace SquareKit.SmoothNativePrincipalBundle
open ManifoldRealization SmoothEtalePullback SmoothNativeGroupoid
open scoped Manifold ContDiff
variable {m n : ℕ} {O A B E : Type}
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  (G : Operations O A) [G.Laws] (S : G.Geometry (n := n))

/-- Primitive smooth anchored right action, before imposing coverage or principality. -/
structure RightAction where
  projection : E → B
  projection_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ projection
  anchor : E → O
  anchor_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ anchor
  act : Model anchor_smooth S.target_etale → E
  act_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ act
  invariant : ∀ q, projection (act q) = projection q.val.1
  act_anchor : ∀ q, anchor (act q) = G.source q.val.2
  act_unit : ∀ e, act ⟨(e,G.unit (anchor e)), (Operations.Laws.unit_target (G := G) _).symm⟩ = e
  act_comp : ∀ e g h (hgh : G.target g = G.source h) (hh : anchor e = G.target h),
    act ⟨(e,G.comp g h hgh), hh.trans (Operations.Laws.comp_target (G := G) _ _ _).symm⟩ =
      act ⟨(act ⟨(e,h),hh⟩,g), (act_anchor ⟨(e,h),hh⟩).trans hgh.symm⟩

/-- Independent native input: no sheaf bundle or smooth inverse is supplied. -/
structure Principal extends RightAction (m := m) (B := B) (E := E) G S where
  projection_etale : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners m) ∞ projection
  projection_surjective : Function.Surjective projection
  unique_arrows : Pairing.UniqueArrows (p := projection) anchor_smooth S.target_etale act

namespace Principal
variable {G S} (P : Principal (m := m) (B := B) (E := E) G S)

abbrev ActionDomain := Model P.anchor_smooth S.target_etale
abbrev EqualBase := Model P.projection_etale.contMDiff P.projection_etale

/-- Smooth principality is derived from the primitive cover and unique-arrow laws. -/
def actionPairing : Diffeomorph (modelWithCorners m) (modelWithCorners m)
    P.ActionDomain P.EqualBase ∞ :=
  Pairing.diffeomorph P.projection_etale P.anchor_smooth S.target_etale P.act
    P.act_smooth.continuous P.invariant P.unique_arrows

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem actionPairing_apply (q : P.ActionDomain) : (P.actionPairing q).val = (P.act q,q.val.1) := rfl

def division : P.EqualBase → A :=
  Pairing.division P.projection_etale P.anchor_smooth S.target_etale P.act
    P.act_smooth.continuous P.invariant P.unique_arrows

theorem division_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ P.division :=
  Pairing.division_smooth _ _ _ _ _ _ _

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem division_action (q : P.ActionDomain) : P.division (P.actionPairing q) = q.val.2 :=
  Pairing.division_pairing _ _ _ _ _ _ _ q

/-- Interoperate with a supplied geometric proof of the actual action pairing. -/
def ofPairing (R : RightAction (m := m) (B := B) (E := E) G S)
    (hp : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners m) ∞ R.projection)
    (hs : Function.Surjective R.projection)
    (d : Diffeomorph (modelWithCorners m) (modelWithCorners m)
      (Model R.anchor_smooth S.target_etale) (Model hp.contMDiff hp) ∞)
    (hd : ∀ q, (d q).val = (R.act q,q.val.1)) : Principal (m := m) (B := B) (E := E) G S where
  toRightAction := R
  projection_etale := hp
  projection_surjective := hs
  unique_arrows := by
    apply Pairing.uniqueArrows_of_pairing_bijective hp R.anchor_smooth S.target_etale R.act R.invariant
    have he : Pairing.pairing hp R.anchor_smooth S.target_etale R.act R.invariant = d :=
      funext (fun q => Subtype.ext (hd q).symm)
    rw [he]
    exact d.toEquiv.bijective

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
/-- Reconstructing smooth division preserves the supplied actual pairing diffeomorphism. -/
theorem ofPairing_actionPairing (R : RightAction (m := m) (B := B) (E := E) G S)
    (hp : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners m) ∞ R.projection)
    (hs : Function.Surjective R.projection)
    (d : Diffeomorph (modelWithCorners m) (modelWithCorners m)
      (Model R.anchor_smooth S.target_etale) (Model hp.contMDiff hp) ∞)
    (hd : ∀ q, (d q).val = (R.act q,q.val.1)) :
    (ofPairing R hp hs d hd).actionPairing = d :=
  Diffeomorph.ext (fun q => Subtype.ext (hd q).symm)

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
@[simp] theorem ofPairing_recover :
    ofPairing P.toRightAction P.projection_etale P.projection_surjective P.actionPairing P.actionPairing_apply = P := rfl

end Principal

section Maps
variable {G S} {F : Type}
  [TopologicalSpace F] [ChartedSpace (Space m) F] [IsManifold (modelWithCorners m) ∞ F]
  (P : Principal (m := m) (B := B) (E := E) G S)
  (Q : Principal (m := m) (B := B) (E := F) G S)

/-- All smooth equivariant maps over the base, preserving the actual anchor. -/
structure Map where
  toFun : E → F
  smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ toFun
  projection : ∀ x, Q.projection (toFun x) = P.projection x
  anchor : ∀ x, Q.anchor (toFun x) = P.anchor x
  equivariant : ∀ q : P.ActionDomain, toFun (P.act q) =
    Q.act ⟨(toFun q.val.1,q.val.2),(anchor q.val.1).trans q.property⟩

namespace Map
variable {P Q} (f : Map P Q)

def ident (P : Principal (m := m) (B := B) (E := E) G S) : Map P P where
  toFun := id
  smooth := contMDiff_id
  projection _ := rfl
  anchor _ := rfl
  equivariant _ := rfl

def comp {H : Type} [TopologicalSpace H] [ChartedSpace (Space m) H]
    [IsManifold (modelWithCorners m) ∞ H]
    {R : Principal (m := m) (B := B) (E := H) G S} (g : Map Q R) : Map P R where
  toFun := g.toFun ∘ f.toFun
  smooth := g.smooth.comp f.smooth
  projection x := (g.projection (f.toFun x)).trans (f.projection x)
  anchor x := (g.anchor (f.toFun x)).trans (f.anchor x)
  equivariant q := by
    change g.toFun (f.toFun (P.act q)) = _
    rw [f.equivariant]
    exact g.equivariant _

omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ E] [IsManifold (modelWithCorners m) ∞ F] in
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
@[ext] theorem ext (g : Map P Q) (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ E] [IsManifold (modelWithCorners m) ∞ F] in
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem surjective : Function.Surjective f.toFun := by
  intro z
  obtain ⟨y,hy⟩ := P.projection_surjective (Q.projection z)
  obtain ⟨g,hg,_⟩ := Q.unique_arrows z (f.toFun y) ((f.projection y).trans hy).symm
  let q : P.ActionDomain := ⟨(y,g.val),(f.anchor y).symm.trans g.property⟩
  exact ⟨P.act q, (f.equivariant q).trans hg⟩

omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ E] [IsManifold (modelWithCorners m) ∞ F] in
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem injective : Function.Injective f.toFun := by
  intro x y hxy
  have hp : P.projection x = P.projection y :=
    (f.projection x).symm.trans ((congrArg Q.projection hxy).trans (f.projection y))
  obtain ⟨g,hg,_⟩ := P.unique_arrows x y hp
  have hq : Q.anchor (f.toFun y) = G.target g.val := (f.anchor y).trans g.property
  have ha : Q.act ⟨(f.toFun y,g.val),hq⟩ = f.toFun y :=
    (f.equivariant ⟨(y,g.val),g.property⟩).symm.trans ((congrArg f.toFun hg).trans hxy)
  obtain ⟨j,hj,hu⟩ := Q.unique_arrows (f.toFun y) (f.toFun y) rfl
  have he : (⟨g.val,hq⟩ : {a : A // Q.anchor (f.toFun y) = G.target a}) =
      ⟨G.unit (Q.anchor (f.toFun y)), (Operations.Laws.unit_target (G := G) _).symm⟩ :=
    (hu _ ha).trans (hu _ (Q.act_unit (f.toFun y))).symm
  have hgunit : g.val = G.unit (P.anchor y) := by
    simpa only [f.anchor] using congrArg Subtype.val he
  have hact : P.act ⟨(y,g.val),g.property⟩ = y := by
    simpa only [hgunit] using P.act_unit y
  exact hg.symm.trans hact

/-- Invertibility and smoothness of the inverse follow from principality and
the two étale projections; they are not fields of a bundle map. -/
def diffeomorph : Diffeomorph (modelWithCorners m) (modelWithCorners m) E F ∞ :=
  SmoothEtaleMaps.diffeomorphOver P.projection_etale Q.projection_etale f.toFun
    f.smooth.continuous ⟨f.injective,f.surjective⟩ (funext f.projection)

omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ E] [IsManifold (modelWithCorners m) ∞ F] in
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem apply_inverse (y : F) : f.toFun (f.diffeomorph.symm y) = y :=
  f.diffeomorph.toEquiv.apply_symm_apply y
omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ E] [IsManifold (modelWithCorners m) ∞ F] in
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem inverse_apply (x : E) : f.diffeomorph.symm (f.toFun x) = x :=
  f.diffeomorph.toEquiv.symm_apply_apply x

/-- The derived inverse remains anchored, over the base, and equivariant. -/
def inverse : Map Q P where
  toFun := f.diffeomorph.symm
  smooth := f.diffeomorph.contMDiff_invFun
  projection y := by
    have h := f.projection (f.diffeomorph.symm y)
    rw [f.apply_inverse] at h
    exact h.symm
  anchor y := by
    have h := f.anchor (f.diffeomorph.symm y)
    rw [f.apply_inverse] at h
    exact h.symm
  equivariant q := by
    apply f.injective
    rw [f.apply_inverse]
    refine Eq.trans ?_ (f.equivariant _).symm
    congr 1
    apply Subtype.ext
    exact Prod.ext (f.apply_inverse q.val.1).symm rfl

omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ F] in
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
@[simp] theorem comp_inverse : f.comp f.inverse = ident P := by
  apply Map.ext
  exact funext f.inverse_apply

omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ E] in
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
@[simp] theorem inverse_comp : f.inverse.comp f = ident Q := by
  apply Map.ext
  exact funext f.apply_inverse
end Map
end Maps

namespace Unit
variable {m n : ℕ} {B O : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  (f : B → O) (hf : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ f)

/-- Every smooth map gives a right-principal unit-groupoid bundle, with arbitrary anchor. -/
def bundle : Principal (m := m) (B := B) (E := B)
    (SmoothNativeGroupoid.Unit.operations O) (SmoothNativeGroupoid.Unit.geometry (n := n) O) where
  projection := id
  projection_smooth := contMDiff_id
  anchor := f
  anchor_smooth := hf
  act q := q.val.1
  act_smooth := (sheets _ _).smooth_proj
  invariant _ := rfl
  act_anchor q := q.property
  act_unit _ := rfl
  act_comp _ _ _ _ _ := rfl
  projection_etale := (Diffeomorph.refl (modelWithCorners m) B ∞).isLocalDiffeomorph
  projection_surjective := Function.surjective_id
  unique_arrows := by
    intro x y hxy
    refine ⟨⟨f y,rfl⟩,hxy.symm,?_⟩
    intro g _
    exact Subtype.ext g.property.symm
end Unit
end SquareKit.SmoothNativePrincipalBundle

namespace SquareKit.SmoothNativePrincipalBundle.Unit
open ManifoldRealization SmoothEtalePullback
open scoped Manifold ContDiff
variable {m n : ℕ} {E B O : Type}
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]

/-- A change of total-space coordinates gives a unit-groupoid bundle with the
chosen diffeomorphism as its actual projection. -/
def bundleOfDiffeomorph (e : Diffeomorph (modelWithCorners m) (modelWithCorners m) E B ∞)
    (a : E → O) (ha : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ a) :
    Principal (m := m) (B := B) (E := E) (SmoothNativeGroupoid.Unit.operations O)
      (SmoothNativeGroupoid.Unit.geometry (n := n) O) where
  projection := e
  projection_smooth := e.contMDiff_toFun
  anchor := a
  anchor_smooth := ha
  act q := q.val.1
  act_smooth := (sheets _ _).smooth_proj
  invariant _ := rfl
  act_anchor q := q.property
  act_unit _ := rfl
  act_comp _ _ _ _ _ := rfl
  projection_etale := e.isLocalDiffeomorph
  projection_surjective := e.surjective
  unique_arrows x y hxy := by
    refine ⟨⟨a y,rfl⟩,(e.injective hxy).symm,?_⟩
    intro g _
    exact Subtype.ext g.property.symm
end SquareKit.SmoothNativePrincipalBundle.Unit
