import Applications.Orbifolds.CircleDescent
import Examples.SourceLifts

/-! A nontrivial descent datum and two stabilizer controls. -/
noncomputable section
namespace Examples.CircleDescent
open CategoryTheory Limits Orbifolds Orbifolds.SourceLifts Orbifolds.VerticalAction
open Orbifolds.FormalCircle Orbifolds.CircleChange Orbifolds.CircleDescent Examples.SourceLifts

abbrev Deck := SingleObj (Rot ℝ)

def twisted : Deck ⥤ P where
  obj _ := rest 0
  map g := ⟨(g,1,1),by
    change (act g (0,0),velocity g 0 (0,0) (0,0),velocity g 0 (0,0) (0,0)) = _
    simp [act,velocity,rest]⟩
  map_id _ := Arrow.ext rfl
  map_comp _ _ := Arrow.ext (Prod.ext rfl (Prod.ext (one_mul _).symm (one_mul _).symm))

theorem no_representative (x : P) (i : twisted ≅ (Functor.const Deck).obj x) : False := by
  have h := i.hom.naturality (X := SingleObj.star _) (Y := SingleObj.star _) half
  have k := congrArg Arrow.label h
  let a := (i.hom.app (SingleObj.star _)).label
  change a * (half,1,1) = 1*a at k
  rw [one_mul] at k
  have e : (half,(1 : Multiplicative ℝ),(1 : Multiplicative ℝ)) = 1 :=
    mul_left_cancel (k.trans (mul_one a).symm)
  have b := congrArg (fun z : Labels ℝ => z.1.x) e
  change (-1 : ℝ) = 1 at b
  norm_num at b

def speed (u v : ℝ) : twisted ⟶ twisted :=
  SingleObj.natTrans (loop u v) (by
    intro a
    apply Orbifolds.SourceLifts.Arrow.ext
    change turns u v * (a,1,1) = (a,1,1) * turns u v
    simp [turns])

def descent := (pairSections Deck ℝ).trans (mixed Deck ℝ)

theorem independent (a b c d : ℝ)
    (h : descent.functor.map (speed a b) = descent.functor.map (speed c d)) :
    a = c ∧ b = d := by
  have k := NatTrans.congr_app (descent.functor.map_injective h) (SingleObj.star _)
  exact retained _ _ _ _ (congrArg (vertical ℝ).functor.map
    (congrArg (pair_square ℝ).compare.map k))

def freeSection := (Functor.const Deck).obj (rest 1)

theorem free_after (h : descent.functor.obj freeSection ⟶ descent.functor.obj freeSection) :
    h = 𝟙 _ := by
  let j := descent.fullyFaithfulFunctor.preimage h
  have e : j = 𝟙 _ := local_detection _ _ (free (j.app _))
  rw [← descent.fullyFaithfulFunctor.map_preimage h]
  change descent.functor.map j = _
  rw [e,descent.functor.map_id]


theorem still_twisted (x : P)
    (i : descent.functor.obj twisted ≅ descent.functor.obj ((Functor.const Deck).obj x)) :
    False :=
  no_representative x (descent.unitIso.app _ ≪≫ descent.inverse.mapIso i ≪≫
    (descent.unitIso.app _).symm)

/-- Restrict along the unique cover and forget the deck arrows. -/
def localObject := twisted.obj (SingleObj.star _)

theorem locally_resting : localObject = rest 0 := rfl

def infinitesimal := TangentStages.e.app scalarStage
def familyChange := mixedChange infinitesimal (twisted ⋙ (pair_square ℝ).compare)
def familySum := addChange infinitesimal (twisted ⋙ (pair_square ℝ).compare)
theorem twice :
    Functor.isoWhiskerLeft (vertical_square ℝ).compare
      (rawComp infinitesimal (TangentStages.D.map infinitesimal)) ≪≫
        rawSquare (infinitesimal ≫ TangentStages.D.map infinitesimal) =
      Functor.isoWhiskerRight (rawSquare infinitesimal) (raw (TangentStages.D.map infinitesimal)) ≪≫
        Functor.isoWhiskerLeft (changePairs (scalar infinitesimal)).toFunctor
          (rawSquare (TangentStages.D.map infinitesimal)) :=
  square_comp infinitesimal (TangentStages.D.map infinitesimal)

theorem after_thickening (a b c d : ℝ)
    (h : Functor.whiskerRight (speed a b) (changePairs (scalar infinitesimal)).toFunctor =
      Functor.whiskerRight (speed c d) (changePairs (scalar infinitesimal)).toFunctor) :
    a = c ∧ b = d := by
  have k := congrArg Orbifolds.SourceLifts.Arrow.label (NatTrans.congr_app h (SingleObj.star _))
  exact ⟨congrArg (fun z : Labels (DualNumber ℝ) => z.2.1.toAdd.fst) k,
    congrArg (fun z : Labels (DualNumber ℝ) => z.2.2.toAdd.fst) k⟩

def threeSlots : Deck ⥤ Point (family ℝ (Fin 3)) where
  obj _ := ⟨(0,fun _ => 0)⟩
  map g := ⟨(g,1),by
    apply Prod.ext
    · change act g (0,0) = _
      simp [act]
    · funext i
      change velocity g 0 (0,0) (0,0) = _
      simp [velocity,act]⟩
  map_id _ := Arrow.ext rfl
  map_comp _ _ := Arrow.ext (Prod.ext rfl (one_mul _).symm)

def threePastings := paste ℝ threeSlots
def generated := mixedOnPairs Deck ℝ
def compared := compareWitness ((pairSections Deck ℝ).functor.obj twisted)

theorem flip_speed (a b : ℝ) :
    let j := (mix ℝ).labels ((speed a b).app (SingleObj.star _)).label
    ProbeTangent.flip (spin j.1 j.2.toAdd).y =
      (⟨⟨0,a⟩,⟨0,b⟩⟩ : DualNumber (DualNumber ℝ)) := by
  change ProbeTangent.flip (spin ((mix ℝ).labels (turns a b)).1
    ((mix ℝ).labels (turns a b)).2.toAdd).y = _
  rw [both_coordinates,swapped]


def regularData := descentData (Rot ℝ) P

theorem refines (S : Sieve (terminal (Rot ℝ))) :
    S ∈ GrothendieckTopology.dense _ ↔ regular (Rot ℝ) ≤ S := common _ _

theorem local_models :
    let p := (pairSections Deck ℝ).functor.obj twisted
    let v := descent.functor.obj twisted
    ∃ a b : P, Nonempty ((pair_square ℝ).compare.obj a ≅
      ((CategoricalPullback.functorEquiv _ _ _).inverse.obj p).obj (SingleObj.star _)) ∧
      Nonempty ((vertical_square ℝ).compare.obj b ≅
      ((CategoricalPullback.functorEquiv _ _ _).inverse.obj v).obj (SingleObj.star _)) :=
  common_lifts _ _ _

theorem free_thick (h : (changePairs (scalar infinitesimal)).toFunctor.obj (rest 1) ⟶
    (changePairs (scalar infinitesimal)).toFunctor.obj (rest 1)) : h = 𝟙 _ := by
  have e : (act h.label.1 (1,0),velocity h.label.1 h.label.2.1.toAdd (1,0) (0,0),
      velocity h.label.1 h.label.2.2.toAdd (1,0) (0,0)) =
      ((1,0),(0,0),(0,0)) := h.hit
  have u : h.label.1 = unit _ := by
    apply Rot.ext <;> simp [act] at e <;> tauto
  rw [u] at e
  simp [unit_act,velocity] at e
  exact Arrow.ext (Prod.ext u (Prod.ext (Multiplicative.toAdd.injective e.1)
    (Multiplicative.toAdd.injective e.2)))


theorem constant_recovery (j : freeSection ⟶ freeSection) :
    (Functor.const Deck).map (j.app (SingleObj.star _)) = j :=
  (representatives (Rot ℝ) P).map_preimage j

abbrev thickDescent := (pairSections Deck (DualNumber ℝ)).trans (mixed Deck (DualNumber ℝ))
def extend := (changePairs (scalar infinitesimal)).toFunctor

theorem thick_independent (a b c d : ℝ)
    (h : thickDescent.functor.map (Functor.whiskerRight (speed a b) extend) =
      thickDescent.functor.map (Functor.whiskerRight (speed c d) extend)) :
    a = c ∧ b = d :=
  after_thickening _ _ _ _ (thickDescent.functor.map_injective h)

theorem thick_free (h : thickDescent.functor.obj (freeSection ⋙ extend) ⟶
    thickDescent.functor.obj (freeSection ⋙ extend)) : h = 𝟙 _ := by
  let j := thickDescent.fullyFaithfulFunctor.preimage h
  have e : j = 𝟙 _ := local_detection _ _ (free_thick (j.app _))
  rw [← thickDescent.fullyFaithfulFunctor.map_preimage h]
  change thickDescent.functor.map j = _
  rw [e,thickDescent.functor.map_id]

/-- The cones (identity, identity) and (identity, half-turn) over the
cover cannot both factor. Thus the site cannot supply all pullbacks. -/
theorem no_common_cone (Z : Site (Rot ℝ)) (p q : Z ⟶ atlas (Rot ℝ))
    (a b : atlas (Rot ℝ) ⟶ Z) (ha : a ≫ p = 𝟙 _) (hb : b ≫ p = 𝟙 _)
    (ka : a ≫ q = 𝟙 _) (kb : b ≫ q = (show atlas (Rot ℝ) ⟶ atlas (Rot ℝ) from half)) :
    False := by
  cases Z with
  | star => exact PEmpty.elim p
  | of z =>
    have h : a = b := mul_left_cancel (a := (show Rot ℝ from p)) (ha.trans hb.symm)
    rw [h] at ka
    have e : half = (1 : Rot ℝ) := kb.symm.trans ka
    have k := congrArg Rot.x e
    change (-1 : ℝ) = 1 at k
    norm_num at k


theorem half_turn_after_flip :
    let j := (((verticalSections Deck ℝ).functor.obj twisted).fst.map
      (X := SingleObj.star _) (Y := SingleObj.star _) half).label
    let r := spin j.1 j.2.toAdd
    ProbeTangent.flip r.x = exchanged scalarStage (-1) 0 0 := by
  have h := congrArg Prod.fst (flip_arrow scalarStage twisted
    (x := SingleObj.star _) (y := SingleObj.star _) half)
  change _ = exchanged scalarStage (-1) (-(0 : ℝ)*0) (-(0 : ℝ)*0) at h
  rw [mul_zero] at h
  exact h

theorem family_paste :
    let P := twisted ⋙ (pair_square ℝ).compare
    let g := TangentStages.D.map infinitesimal
    let x := SingleObj.star (Rot ℝ)
    (mixedChange (infinitesimal ≫ g) P).hom.app x =
      (mixedChange g (P ⋙ direct infinitesimal)).hom.app x ≫
      (normalized g).map ((mixedChange infinitesimal P).hom.app x) ≫
      (normComp infinitesimal g).hom.app ((vertical ℝ).functor.obj (P.obj x)) :=
  mixed_comp _ _ _ _

end Examples.CircleDescent
