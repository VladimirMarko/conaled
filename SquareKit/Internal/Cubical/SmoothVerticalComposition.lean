import SquareKit.Internal.Cubical.SmoothVerticalPath

/-! Compose vertical paths by adding their two endpoint walls to
the supplied box and composing in the underlying family. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes.Vertical
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Box PathStart
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {A W P Q : Ordinary.{u}} {q : A ⟶ W} {a : Bool → (W ⟶ A)}
  {L : Line P W} {φ : Extent P} (b : Box (proj q a) L φ)

abbrev extent (φ : Extent P) : Extent (cylinder P) :=
  (φ.reindex (parameter (Extent.top P))).join (edge P)

open Classical in
def tube (z : Value (cylinder P) X I) (s : Chain.Weight I) : Value A X I :=
  if h : Face.Full (φ.val z.x) then (b.tube z.x h s).eval z.r
  else atLabel (a (if z.r = Cube.endpoint _ false then false else true)) (L.val z.x s)

theorem tube_full (z : Value (cylinder P) X I) (s : Chain.Weight I) (hx : Face.Full (φ.val z.x)) :
    tube b z s = (b.tube z.x hx s).eval z.r := by
  unfold tube
  rw [dite_eq_left hx]

theorem tube_end (z : Value (cylinder P) X I) (s : Chain.Weight I) (i : Bool)
    (e : z.r = Cube.endpoint _ i) : tube b z s = atLabel (a i) (L.val z.x s) := by
  unfold tube
  split
  next h =>
    rw [e]
    exact ((b.tube z.x h s).boundary i).trans (congrArg (atLabel (a i)) (b.over z.x h s))
  next =>
    cases i
    · rw [ite_eq_left e]
    · rw [ite_eq_right (fun h => Raw.endpoint_ne _ (e.symm.trans h))]

theorem on_face (z : Value (cylinder P) X I) (h : Face.Full ((extent φ).val z)) :
    Face.Full (φ.val z.x) ∨ ∃ i, z.r = Cube.endpoint _ i := by
  rcases (Face.full_join _ _).mp h with e | e
  · exact .inl e
  · rcases cases_edge z e with l | r
    · exact .inr ⟨false,l⟩
    · exact .inr ⟨true,r⟩

variable (ha : ∀ i, a i ≫ q = 𝟙 W)

def openBox (ha : ∀ i, a i ≫ q = 𝟙 W) :
    Box q (L.reindex (parameter (Extent.top P))) (extent φ) where
  cap := (eval b.cap).traceMap
  start := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro z
    exact ((atLabel b.cap z.x).eval_over z.r).trans
      (congrArg (fun d => atLabel d z.x) b.start)
  tube z _ s := tube b z s
  over z h s := by
    rcases on_face z h with hx | ⟨i,e⟩
    · rw [tube_full _ _ _ hx]
      exact ((b.tube z.x hx s).eval_over z.r).trans (b.over z.x hx s)
    · rw [tube_end _ _ _ i e]
      exact congrArg (fun d => atLabel d (L.val z.x s)) (ha i)
  bottom z h := by
    rcases on_face z h with hx | ⟨i,e⟩
    · rw [tube_full _ _ _ hx, b.bottom]
      rfl
    · rw [tube_end _ _ _ i e]
      change _ = (atLabel b.cap z.x).eval z.r
      rw [e]
      exact (congrArg (atLabel (a i)) (congrArg (fun d => atLabel d z.x) b.start).symm).trans
        ((atLabel b.cap z.x).boundary i).symm
  natural z h s f k _ := by
    rw [Side.move_eq (φ := Extent.top P) z f k]
    rcases on_face z h with hx | ⟨i,e⟩
    · have hy : Face.Full (φ.val (move z.x f k)) := by
        rw [← φ.natural]; exact Face.full_substitute _ _ hx
      rw [tube_full _ _ _ hx, tube_full b (Side.restrict z f k) _ hy, Path.eval_move (b.tube z.x hx s) _ _ _,
        b.natural _ hx _ _ _ hy]
      rfl
    · have d : (Side.restrict z f k).r = Cube.endpoint _ i := by
        change Cube.comp k.unop z.r = _
        rw [e, Cube.comp_endpoint]
      rw [tube_end _ _ _ i e, tube_end _ _ _ i d, ← label_move, L.natural]
      rfl

variable (F : Composition q)

def finish : Line P A := Line.fromTrace (F.comp _ _ (openBox b ha))

theorem finish_over (hF : F.Lawful) : (finish b ha F).Above q (Line.const (L.atEnd true)) := by
  intro X I x r
  exact congrArg (fun d : cylinder P ⟶ W => atLabel d (X := X) (I := I) ⟨x,rfl,r⟩) (hF.over _ _ (openBox b ha))

theorem edge_end (x : Value P X I) (i : Bool) :
    Face.Full ((edge P).val (X := X) (I := I) ⟨x,rfl,Cube.endpoint _ i⟩) := by
  apply (Face.full_join _ _).mpr
  cases i
  · exact .inl ((Face.full_endpoint_iff _ _).mpr rfl)
  · exact .inr ((Face.full_endpoint_iff _ _).mpr rfl)

theorem finish_end (hF : F.Lawful) (i : Bool) :
    (finish b ha F).atEnd i = L.atEnd true ≫ a i := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  let z : Value (cylinder P) X I := ⟨x,rfl,Cube.endpoint _ i⟩
  have h : Face.Full ((extent φ).val z) := (Face.full_join _ _).mpr (.inr (edge_end x i))
  exact (hF.full _ _ (openBox b ha) z h).trans (tube_end b z _ i rfl)

def compose (ha : ∀ i, a i ≫ q = 𝟙 W) {F : Composition q} (hF : F.Lawful) :
    Composition (proj q a) where
  comp L _ b := abstractPath (L.atEnd true) _ (finish_over b ha F hF) (finish_end b ha F hF)

theorem finish_full (hF : F.Lawful) (x : Value P X I) (hx : Face.Full (φ.val x)) :
    atLabel ((compose ha hF).comp L φ b) x = b.tube x hx (Cube.endpoint _ true) := by
  refine Path.ext (b.over x hx _).symm ?_
  let k := Presheaf.dropOpp I
  let z : Value (cylinder P) X (next I) := ⟨move x (𝟙 X) k, rfl, Cube.fresh I.unop⟩
  have hy : Face.Full (φ.val z.x) := by
    change Face.Full (φ.val (move x (𝟙 X) k))
    rw [← φ.natural]; exact Face.full_substitute _ _ hx
  have h : Face.Full ((extent φ).val z) := (Face.full_join _ _).mpr (.inl hy)
  refine (hF.full _ _ (openBox b ha) z h).trans ((tube_full b z _ hy).trans ?_)
  have e := b.natural x hx (Cube.endpoint _ true) (𝟙 X) k hy
  rw [Cube.comp_endpoint] at e
  exact (congrArg (fun y : Path q a X (next I) => y.eval (Cube.fresh I.unop)) e.symm).trans
    (recover_body _)

theorem finish_reindex (hF : F.Lawful) (σ : Q ⟶ P) :
    (finish b ha F).reindex σ = finish (b.reindex σ) ha F := by
  let m := sideChange (Extent.top P) σ
  have e : m ≫ F.comp _ _ (openBox b ha) = F.comp _ _ (openBox (b.reindex σ) ha) := by
    rw [hF.uniform]
    apply Composition.comp_congr
    · rfl
    · rfl
    · rfl
    · intro X I z hx hy s
      change tube b (atLabel m z) s = tube (b.reindex σ) z s
      rfl
  apply Line.ext
  intro X I x s
  exact congrArg (fun d : cylinder Q ⟶ A => atLabel d (X := X) (I := I) ⟨x,rfl,s⟩) e

theorem compose_lawful (ha : ∀ i, a i ≫ q = 𝟙 W) {F : Composition q} (hF : F.Lawful) :
    (compose ha hF).Lawful where
  over _ _ _ := rfl
  full _ _ b := fun x h => finish_full b ha F hF x h
  uniform _ _ b σ := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    refine Path.ext rfl ?_
    have e := congrArg (fun L => Line.val L (move x (𝟙 X) (Presheaf.dropOpp I)) (Cube.fresh I.unop))
      (finish_reindex b ha F hF σ)
    exact (congrArg (fun y => (finish b ha F).val y (Cube.fresh I.unop))
      (label_move σ x (𝟙 X) (Presheaf.dropOpp I)).symm).trans e

end SquareKit.Cubical.SmoothModes.Vertical
