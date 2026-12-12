import SquareKit.Internal.Cubical.SmoothDecoderLine

/-! Read a moving code in a fresh dimension and evaluate its chosen
composition along the generic line. Restriction recovers every choice. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Decoding
open CategoryTheory Limits Opposite SmoothPresentationSite RepresentableClassification
open SplitPresheaf PresheafFamily.Projection
universe u
open IndexedTree
variable {Γ Δ : Base.{u}} {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {P Q : Ordinary.{u+1}} {L : Line P baseCodes} {φ : Extent P} (b : Box decoderMap L φ)
open Vertical
open Presheaf (dropOpp)
def codeAt (L : Line P baseCodes) (x : Value P X I) : Filled.{u} (rep X (next I)) :=
  body (Ξ := filledSystem.codes) L x

theorem move_codes (D : Filled.{u} (rep X I)) (f : X ⟶ Y) (k : I ⟶ J) :
    move (W := baseCodes.{u}) (X := X) (I := I) D f k = D.reindex (arrow f k) := by
  refine (D.reindex_comp (arrow f (𝟙 I)) (arrow (𝟙 Y) k)).trans ?_
  apply congrArg D.reindex
  apply NatTrans.ext
  funext R
  apply ConcreteCategory.hom_ext
  intro z
  apply ULift.ext
  change ((z.down.1 ≫ 𝟙 _) ≫ f.unop, (z.down.2 ≫ k.unop) ≫ 𝟙 _) =
    (z.down.1 ≫ f.unop, z.down.2 ≫ k.unop)
  simp

theorem codeAt_move (L : Line P baseCodes) (x : Value P X I) (f : X ⟶ Y) (k : I ⟶ J) :
    codeAt L (move x f k) = (codeAt L x).reindex (arrow f (step k)) := by
  rw [← move_codes]
  unfold codeAt body
  rw [L.natural, move_move,move_move,Category.comp_id,Category.id_comp,drop_step]
  exact congrArg (L.val _) (Cube.extensionMap_fresh k.unop).symm

theorem project_line (L : Line P baseCodes) (x : Value P X I) :
    L.reindex (inspect x) = (generic X I).post (nameMap (codeAt L x)) :=
  read_body (Ξ := filledSystem.codes) L x

def solve (x : Value P X I) :=
  run (codeAt L x) (b.reindex (inspect x)) (generic X I) (project_line L x)

theorem solve_eq (x : Value P X I) (s : probe.{u} X I ⟶ P)
    (A : Filled (rep X (next I))) (p : L.reindex s = (generic X I).post (nameMap A))
    (m : inspect x = s) (a : codeAt L x = A) :
    solve b x = run A (b.reindex s) (generic X I) p := by
  subst s A
  rfl

theorem solve_move (x : Value P X I) (f : X ⟶ Y) (k : I ⟶ J) :
    solve b (move x f k) = pre f k ≫ solve b x := by
  have h := project_line L (move x f k)
  rw [inspect_move,codeAt_move] at h
  refine (solve_eq b _ _ _ h (inspect_move x f k) (codeAt_move L x f k)).trans ?_
  refine Eq.trans ?_ (Composition.project_reindex (raised_pullback underlying (codeAt L x))
    (b.reindex (inspect x)) (generic X I) (project_line L x)
    (Composition.up_lawful (codeAt L x).lawful) (pre f k)).symm
  exact run_pre (codeAt L x) (b.reindex (pre f k ≫ inspect x)) ((generic X I).reindex (pre f k))
    (congrArg (fun t => Line.reindex t (pre f k)) (project_line L x)) (arrow f (step k))
    (generic Y J) (generic_pre f k) h

def result (x : Value P X I) := atLabel (solve b x) (center X I)

theorem result_move (x : Value P X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (result b x) f k = result b (move x f k) := by
  have g : move (center.{u} X I) f k = atLabel (pre f k) (center Y J) := by
    rw [move_rep]
    apply ULift.ext
    apply ULift.ext
    change (f.unop ≫ 𝟙 _, k.unop ≫ 𝟙 _) = (𝟙 _ ≫ f.unop, 𝟙 _ ≫ k.unop)
    simp
  unfold result
  rw [solve_move,← label_move,g]
  rfl

def composition : Composition decoderMap.{u} where
  comp _ _ b := transformation (result b) (result_move b)

theorem composition_lawful : composition.{u}.Lawful where
  over {_} L φ b := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    have p : solve b x ≫ decoderMap = (L.reindex (inspect x)).atEnd true :=
      Composition.project_over (raised_pullback underlying (codeAt L x))
        (b.reindex (inspect x)) _ (project_line L x) (Composition.up_lawful (codeAt L x).lawful)
    exact (congrArg (fun t => atLabel t (center X I)) p).trans
      (congrArg (atLabel (L.atEnd true)) (inspect_center x))
  full {_} L φ b {X I} x hx := by
    have q : Face.Full ((φ.reindex (inspect x)).val (center X I)) := by
      change Face.Full (φ.val (atLabel (inspect x) (center X I)))
      rw [inspect_center]
      exact hx
    refine (Composition.project_full (raised_pullback underlying (codeAt L x))
      (b.reindex (inspect x)) _ (project_line L x) (Composition.up_lawful (codeAt L x).lawful)
      (center X I) q).trans ?_
    change b.tube (atLabel (inspect x) (center X I)) q _ = _
    revert q
    change ∀ q : Face.Full (φ.val (atLabel (inspect x) (center X I))), _
    rw [inspect_center]
    intro
    rfl
  uniform {_ _} L φ b s := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    have a : codeAt L (atLabel s x) = codeAt (L.reindex s) x := by
      unfold codeAt body
      rw [← label_move]
      rfl
    exact congrArg (fun t => atLabel t (center X I))
      (solve_eq b (atLabel s x) (inspect x ≫ s) _ (project_line (L.reindex s) x)
        (inspect_post s x) a)

abbrev atFresh (K : Line P (raise.{u,u+1}.obj (presentation.functor.obj Γ))) (x : Value P X I) :
    rep.{u} X (next I) ⟶ Γ :=
  represented (Γ.elementsMk (op (X.unop,(next I).unop))
    (body (Ξ := raisedContext Γ) K x).down)

theorem read_fresh (K : Line P (raise.{u,u+1}.obj (presentation.functor.obj Γ))) (x : Value P X I) :
    K.reindex (inspect x) = (generic X I).post (raise.map (presentation.functor.map (atFresh K x))) :=
  read_body (Ξ := raisedContext Γ) K x

theorem run_eq (D : Filled Γ) (b : Box decoderMap L φ)
    (K : Line P (raise.{u,u+1}.obj (presentation.functor.obj Γ))) (h : L = K.post (nameMap D)) :
    run D b K h = composition.comp L φ b := by
  subst L
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  have a : solve b x = inspect x ≫ run D b K rfl := by
    refine Eq.trans ?_ (Composition.project_reindex (raised_pullback underlying D)
      b K rfl (Composition.up_lawful D.lawful) (inspect x)).symm
    exact run_pre D (b.reindex (inspect x)) (K.reindex (inspect x)) rfl
      (atFresh K x) (generic X I) (read_fresh K x) (project_line _ x)
  exact (congrArg (atLabel (run D b K rfl)) (inspect_center x)).symm.trans
    (congrArg (fun t => atLabel t (center X I)) a.symm)

theorem recover (D : Filled Γ) :
    Composition.pull composition_lawful (raised_pullback underlying D) =
      Composition.up D.lawful := by
  apply Composition.ext
  intro P K φ b
  let e := raised_pullback underlying D
  apply e.hom_ext
  · refine (Composition.pull_label composition_lawful e b).trans ?_
    exact (run_eq D (b.post e.w) K rfl).symm.trans
      (Composition.project_post e K (Composition.up D.lawful) b)
  · exact (Composition.pull_base composition_lawful e b).trans
      ((Composition.up_lawful D.lawful).over K φ b).symm

abbrev forgetCode : localSystem.{u}.codes ⟶ filledSystem.{u}.codes :=
  Functor.whiskerLeft representables.op forgetPatch

abbrev localMap := universal (forgetPatch.{u} ≫ underlying)
abbrev forgetTotal := lift (decoding underlying.{u}) forgetCode

theorem forget_square :
    IsPullback (presentation.functor.map forgetTotal.{u}) localMap decoderMap
      (presentation.functor.map forgetCode) :=
  (extension_pullback (decoding underlying) forgetCode).map _

def localComposition := Composition.pull composition_lawful forget_square.{u}

theorem local_lawful : localComposition.{u}.Lawful :=
  Composition.pull_lawful composition_lawful forget_square

theorem local_recover (D : Local Γ) :
    Composition.pull local_lawful (raised_pullback (forgetPatch ≫ underlying) D) =
      Composition.up D.lawful := by
  refine Eq.trans (Composition.pull_paste composition_lawful forget_square
    (raised_pullback (forgetPatch ≫ underlying) D)) ?_
  exact recover D.toFilled
end SquareKit.Cubical.SmoothModes.Mixed.Decoding
