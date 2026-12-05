import SquareKit.SmoothNativeAnafunctor
import SquareKit.SmoothNativeGroupoidPullbackRealization

/-! Smooth refinements act on actual cover pullback groupoids. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeGroupoid.Pullback
open ManifoldRealization SmoothEtalePullback
open scoped Manifold ContDiff
variable {m d e : ℕ} {B C X Y : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace X] [ChartedSpace (Space d) X] [IsManifold (modelWithCorners d) ∞ X]
  [TopologicalSpace Y] [ChartedSpace (Space e) Y] [IsManifold (modelWithCorners e) ∞ Y]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (p : X → B) (hp : IsLocalDiffeomorph (modelWithCorners d) (modelWithCorners m) ∞ p)
  (q : Y → B) (hq : IsLocalDiffeomorph (modelWithCorners e) (modelWithCorners m) ∞ q)
  (r : Y → X) (hr : ContMDiff (modelWithCorners e) (modelWithCorners d) ∞ r)
  (comm : ∀ y, p (r y) = q y)

def refinementArrow (a : Arrow G SG q hq) : Arrow G SG p hp :=
  arrow G SG p hp (r a.val.1.val.1) a.val.1.val.2 (r a.val.2)
    ((comm a.val.1.val.1).trans a.val.1.property) (a.property.trans (comm a.val.2).symm)

include hr in
theorem refinementArrow_smooth : ContMDiff (modelWithCorners e) (modelWithCorners d) ∞
    (refinementArrow G SG p hp q hq r comm) :=
  lift_smooth G SG p hp (r ∘ source G SG q hq) (middle G SG q hq) (r ∘ target G SG q hq) _ _
    (hr.comp (source_etale G SG q hq).contMDiff) (middle_smooth G SG q hq)
    (hr.comp (target_etale G SG q hq).contMDiff)

/-- Refinement preserves the middle arrow and changes the two chosen lifts by the actual map. -/
def refinementFunctor : Functor (m := e) (n := d) (operations G SG q hq) (operations G SG p hp) where
  obj := r
  map := refinementArrow G SG p hp q hq r comm
  obj_smooth := hr
  map_smooth := refinementArrow_smooth G SG p hp q hq r hr comm
  source _ := rfl
  target _ := rfl
  unit y := by
    refine arrow_ext G SG p hp ?_ ?_ ?_
    · rfl
    · exact congrArg G.unit (comm y).symm
    · rfl
  composition _ _ _ := rfl

/-- The refined functor has exactly the original map to the ambient groupoid. -/
theorem refinement_projection :
    (refinementFunctor G SG p hp q hq r hr comm).comp (projection G SG p hp) = projection G SG q hq := by
  apply Functor.ext
  · exact funext comm
  · rfl

abbrev Common := Model hp.contMDiff hq

def commonCover (z : Common p hp q hq) : B := p z.val.1

theorem commonCover_etale : IsLocalDiffeomorph (modelWithCorners d) (modelWithCorners m) ∞
    (commonCover p hp q hq) := fun z =>
  (model_first_localDiffeomorph hp.contMDiff hq z).comp (modelWithCorners m) B (hp z.val.1)

theorem commonCover_surjective (hps : Function.Surjective p) (hqs : Function.Surjective q) :
    Function.Surjective (commonCover p hp q hq) := by
  intro b
  obtain ⟨x,hx⟩ := hps b
  obtain ⟨y,hy⟩ := hqs b
  exact ⟨⟨(x,y),hx.trans hy.symm⟩,hx⟩

theorem commonFirst_surjective (hqs : Function.Surjective q) :
    Function.Surjective (fun z : Common p hp q hq => z.val.1) := by
  intro x
  obtain ⟨y,hy⟩ := hqs (p x)
  exact ⟨⟨(x,y),hy.symm⟩,rfl⟩

theorem commonSecond_surjective (hps : Function.Surjective p) :
    Function.Surjective (fun z : Common p hp q hq => z.val.2) := by
  intro y
  obtain ⟨x,hx⟩ := hps (q y)
  exact ⟨⟨(x,y),hx⟩,rfl⟩

def commonFirst : Functor (m := d) (n := d)
    (operations G SG (commonCover p hp q hq) (commonCover_etale p hp q hq)) (operations G SG p hp) :=
  refinementFunctor G SG p hp (commonCover p hp q hq) (commonCover_etale p hp q hq)
    (fun z => z.val.1) (sheets hp.contMDiff hq).smooth_proj (fun _ => rfl)

def commonSecond : Functor (m := d) (n := e)
    (operations G SG (commonCover p hp q hq) (commonCover_etale p hp q hq)) (operations G SG q hq) :=
  refinementFunctor G SG q hq (commonCover p hp q hq) (commonCover_etale p hp q hq)
    (fun z => z.val.2) (model_second_smooth hp.contMDiff hq) (fun z => z.property.symm)

@[simp] theorem refinement_ident :
    refinementFunctor G SG p hp p hp id contMDiff_id (fun _ => rfl) =
      Functor.ident (operations G SG p hp) := by
  apply Functor.ext <;> rfl

variable {f : ℕ} {Z : Type} [TopologicalSpace Z] [ChartedSpace (Space f) Z]
  [IsManifold (modelWithCorners f) ∞ Z]
  (s : Z → B) (hs : IsLocalDiffeomorph (modelWithCorners f) (modelWithCorners m) ∞ s)
  (t : Z → Y) (ht : ContMDiff (modelWithCorners f) (modelWithCorners e) ∞ t)
  (ct : ∀ z, q (t z) = s z)

theorem refinement_comp :
    (refinementFunctor G SG q hq s hs t ht ct).comp (refinementFunctor G SG p hp q hq r hr comm) =
      refinementFunctor G SG p hp s hs (r ∘ t) (hr.comp ht)
        (fun z => (comm (t z)).trans (ct z)) := by
  apply Functor.ext <;> rfl

abbrev TripleLeft := Common (commonCover p hp q hq) (commonCover_etale p hp q hq) s hs
abbrev TripleRight := Common p hp (commonCover q hq s hs) (commonCover_etale q hq s hs)

/-- Actual reassociation of the two nested cover pullbacks. -/
def tripleEquiv : TripleLeft p hp q hq s hs ≃ TripleRight p hp q hq s hs where
  toFun z := ⟨(z.val.1.val.1,⟨(z.val.1.val.2,z.val.2),z.val.1.property.symm.trans z.property⟩),z.val.1.property⟩
  invFun z := ⟨(⟨(z.val.1,z.val.2.val.1),z.property⟩,z.val.2.val.2),z.property.trans z.val.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem tripleEquiv_continuous : Continuous (tripleEquiv p hp q hq s hs) := by
  dsimp only [tripleEquiv, Equiv.coe_fn_mk]
  fun_prop

/-- The canonical triple-cover rebracketing respects the independently constructed smooth atlases. -/
def tripleDiffeomorph : Diffeomorph (modelWithCorners d) (modelWithCorners d)
    (TripleLeft p hp q hq s hs) (TripleRight p hp q hq s hs) ∞ :=
  SmoothEtaleMaps.diffeomorphOver
    (commonCover_etale (commonCover p hp q hq) (commonCover_etale p hp q hq) s hs)
    (commonCover_etale p hp (commonCover q hq s hs) (commonCover_etale q hq s hs))
    (tripleEquiv p hp q hq s hs) (tripleEquiv_continuous p hp q hq s hs)
    (tripleEquiv p hp q hq s hs).bijective rfl

@[simp] theorem tripleDiffeomorph_apply (z : TripleLeft p hp q hq s hs) :
    tripleDiffeomorph p hp q hq s hs z = tripleEquiv p hp q hq s hs z := rfl

theorem tripleCover_surjective (hps : Function.Surjective p) (hqs : Function.Surjective q)
    (hss : Function.Surjective s) :
    Function.Surjective (commonCover (commonCover p hp q hq) (commonCover_etale p hp q hq) s hs) :=
  commonCover_surjective _ _ _ _ (commonCover_surjective p hp q hq hps hqs) hss

/-- Two actual first refinements have the direct first-coordinate map, including their arrow maps. -/
theorem tripleFirst_path :
    (commonFirst G SG (commonCover p hp q hq) (commonCover_etale p hp q hq) s hs).comp
      (commonFirst G SG p hp q hq) =
    refinementFunctor G SG p hp
      (commonCover (commonCover p hp q hq) (commonCover_etale p hp q hq) s hs)
      (commonCover_etale (commonCover p hp q hq) (commonCover_etale p hp q hq) s hs)
      (fun z : TripleLeft p hp q hq s hs => z.val.1.val.1)
      ((sheets hp.contMDiff hq).smooth_proj.comp
        (sheets (commonCover_etale p hp q hq).contMDiff hs).smooth_proj) (fun _ => rfl) := by
  apply Functor.ext <;> rfl

def tripleRebracket : Functor (m := d) (n := d)
    (operations G SG (commonCover (commonCover p hp q hq) (commonCover_etale p hp q hq) s hs)
      (commonCover_etale (commonCover p hp q hq) (commonCover_etale p hp q hq) s hs))
    (operations G SG (commonCover p hp (commonCover q hq s hs) (commonCover_etale q hq s hs))
      (commonCover_etale p hp (commonCover q hq s hs) (commonCover_etale q hq s hs))) :=
  refinementFunctor G SG
    (commonCover p hp (commonCover q hq s hs) (commonCover_etale q hq s hs))
    (commonCover_etale p hp (commonCover q hq s hs) (commonCover_etale q hq s hs))
    (commonCover (commonCover p hp q hq) (commonCover_etale p hp q hq) s hs)
    (commonCover_etale (commonCover p hp q hq) (commonCover_etale p hp q hq) s hs)
    (tripleDiffeomorph p hp q hq s hs) (tripleDiffeomorph p hp q hq s hs).contMDiff (fun _ => rfl)

/-- Rebracketing the common cover preserves the actual refinement to its first atlas. -/
theorem triple_first_coherence :
    (commonFirst G SG (commonCover p hp q hq) (commonCover_etale p hp q hq) s hs).comp
      (commonFirst G SG p hp q hq) =
    (tripleRebracket G SG p hp q hq s hs).comp
      (commonFirst G SG p hp (commonCover q hq s hs) (commonCover_etale q hq s hs)) := by
  apply Functor.ext <;> rfl

theorem triple_second_coherence :
    (commonFirst G SG (commonCover p hp q hq) (commonCover_etale p hp q hq) s hs).comp
      (commonSecond G SG p hp q hq) =
    (tripleRebracket G SG p hp q hq s hs).comp
      ((commonSecond G SG p hp (commonCover q hq s hs) (commonCover_etale q hq s hs)).comp
        (commonFirst G SG q hq s hs)) := by
  apply Functor.ext <;> rfl

theorem triple_third_coherence :
    commonSecond G SG (commonCover p hp q hq) (commonCover_etale p hp q hq) s hs =
    (tripleRebracket G SG p hp q hq s hs).comp
      ((commonSecond G SG p hp (commonCover q hq s hs) (commonCover_etale q hq s hs)).comp
        (commonSecond G SG q hq s hs)) := by
  apply Functor.ext <;> rfl

end SquareKit.SmoothNativeGroupoid.Pullback

namespace SquareKit.SmoothNativeAnafunctor
open ManifoldRealization SmoothNativeGroupoid
open scoped Manifold ContDiff
variable {m n : ℕ} {B C O A : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m)) (H : Operations O A)
  (S T : Span (m := m) (n := n) G SG H)

/-- Refining a span changes its actual covering manifold and precomposes its smooth functor. -/
def Span.refine {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Space d) Y]
    [IsManifold (modelWithCorners d) ∞ Y]
    (q : Y → B) (hq : IsLocalDiffeomorph (modelWithCorners d) (modelWithCorners m) ∞ q)
    (hqs : Function.Surjective q) (r : Y → S.Carrier)
    (hr : ContMDiff (modelWithCorners d) (modelWithCorners S.dimension) ∞ r)
    (comm : ∀ y, S.cover (r y) = q y) : Span (m := m) (n := n) G SG H where
  dimension := d
  Carrier := Y
  cover := q
  cover_etale := hq
  cover_surjective := hqs
  functor := (Pullback.refinementFunctor G SG S.cover S.cover_etale q hq r hr comm).comp S.functor

abbrev Span.Common := Pullback.Common S.cover S.cover_etale T.cover T.cover_etale
abbrev Span.commonCover := Pullback.commonCover S.cover S.cover_etale T.cover T.cover_etale
abbrev Span.commonCover_etale := Pullback.commonCover_etale S.cover S.cover_etale T.cover T.cover_etale

def Span.commonLeftFunctor : SmoothNativeGroupoid.Functor (m := S.dimension) (n := n)
    (Pullback.operations G SG (S.commonCover G SG H T) (S.commonCover_etale G SG H T)) H :=
  (Pullback.commonFirst G SG S.cover S.cover_etale T.cover T.cover_etale).comp S.functor

def Span.commonRightFunctor : SmoothNativeGroupoid.Functor (m := S.dimension) (n := n)
    (Pullback.operations G SG (S.commonCover G SG H T) (S.commonCover_etale G SG H T)) H :=
  (Pullback.commonSecond G SG S.cover S.cover_etale T.cover T.cover_etale).comp T.functor

end SquareKit.SmoothNativeAnafunctor
