import SquareKit.Internal.Cubical.SmoothGlueFiber
import SquareKit.Internal.Cubical.SmoothGlueBoundary

/-! Extending partial homotopy fibers of the ungluing map. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Glue
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {W T A P Q : Ordinary.{u}} {θ : Extent W} {a : A ⟶ W}
    {t : T ⟶ θ.part} {e : T ⟶ A} {φ : Extent P}
    (g : Glue θ a t e)

theorem ext_over {w : P ⟶ W} (s r : P ⟶ g.glued) (hr : r ≫ g.proj = w)
    (u : s ≫ g.unglue = r ≫ g.unglue)
    (f : (θ.reindex w).incl ≫ s = (θ.reindex w).incl ≫ r) : s = r := by
  subst w
  apply g.ext s r u
  intro v hs hr
  apply (cancel_mono g.embed).1
  rw [g.face_embed, g.face_embed]
  exact congrArg ((θ.reindex (r ≫ g.proj)).into v hr ≫ ·) f

theorem intro_exists (w : P ⟶ W) (b : P ⟶ A) (h : b ≫ a = w)
    (y : (θ.reindex w).part ⟶ T) (k : y ≫ e = (θ.reindex w).incl ≫ b) :
    ∃ s : P ⟶ g.glued, s ≫ g.unglue = b ∧ (θ.reindex w).incl ≫ s = y ≫ g.embed := by
  subst w
  let s := g.introMap b y k
  have r := g.intro_unglue b y k
  refine ⟨s, r, ?_⟩
  have l : s ≫ g.proj = b ≫ a := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) r)
  let z := θ.reindex (b ≫ a)
  have f : ((θ.reindex (s ≫ g.proj)).reindex z.incl).Full := by
    rw [l]
    intro X I x
    exact x.property
  exact (g.face_embed s z.incl f).symm.trans
    (congrArg (· ≫ g.embed) (g.intro_face b y k z.incl f z.incl_full))

variable (d : PartialFiber a g.unglue φ)
abbrev whereFull (d : PartialFiber a g.unglue φ) := θ.reindex (d.b ≫ a)

theorem partial_full : ((θ.reindex (d.y ≫ g.proj)).reindex (φ.along (g.whereFull d).incl)).Full := by
  have p : d.y ≫ g.proj = φ.incl ≫ d.b ≫ a := d.over
  rw [p]
  intro X I x
  exact x.val.property

def onPart (d : PartialFiber a g.unglue φ) :
    PartialFiber a e (φ.reindex (g.whereFull d).incl) where
  b := (g.whereFull d).incl ≫ d.b
  y := g.atFace d.y _ (g.partial_full d)
  path := d.path.reindex (φ.along (g.whereFull d).incl)
  above x := d.above (atLabel (φ.along (g.whereFull d).incl) x)
  start := (congrArg (φ.along (g.whereFull d).incl ≫ ·) d.start).trans
    (g.face_unglue _ _ _).symm
  finish := congrArg (φ.along (g.whereFull d).incl ≫ ·) d.finish

theorem all_partial : (θ.reindex ((g.onPart d).b ≫ a)).Full :=
  fun x => x.property

theorem partial_pre (σ : Q ⟶ P) :
    g.onPart (d.pre σ) = (g.onPart d).pre ((g.whereFull d).along σ) := by
  unfold onPart PartialFiber.pre
  congr 1
  unfold atFace
  rw [g.get_pre]
  rfl

variable {E : FiberExtension a e θ} (hE : E.Lawful)
    {F : Composition a} (hF : F.Lawful)
    {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}

open Classical in
def side (E : FiberExtension a e θ) (x : Value P X I)
    (h : Face.Full ((φ.join (g.whereFull d)).val x)) (j : Chain.Weight I) : Value A X I :=
  if hx : Face.Full (φ.val x) then d.path.val (X := X) (I := I) ⟨x, hx⟩ j
  else (E.path (g.onPart d) (g.all_partial d)).val (X := X) (I := I)
    ⟨x, ((Face.full_join _ _).mp h).resolve_left hx⟩ j

theorem side_left (x : Value P X I) (h j) (hx : Face.Full (φ.val x)) :
    g.side d E x h j = d.path.val (X := X) (I := I) ⟨x, hx⟩ j := by
  unfold side
  rw [dite_eq_left hx]

include hE
theorem side_right (x : Value P X I) (h j) (hx : Face.Full ((g.whereFull d).val x)) :
    g.side d E x h j = (E.path (g.onPart d) (g.all_partial d)).val (X := X) (I := I) ⟨x, hx⟩ j := by
  unfold side
  split
  next l =>
    let z : Value (φ.reindex (g.whereFull d).incl).part X I := ⟨⟨x, hx⟩, l⟩
    exact (congrArg (fun K : Line (φ.reindex (g.whereFull d).incl).part A => K.val z j)
      (hE.path_face (g.onPart d) (g.all_partial d))).symm
  next => rfl

def adjust (hE : E.Lawful) : EndBox a (Line.const (d.b ≫ a)) (φ.join (g.whereFull d)) where
  cap := d.b
  start := rfl
  tube := g.side d E
  over {X I} x h j := by
    rcases (Face.full_join _ _).mp h with l|r
    · rw [g.side_left d x h j l]
      exact d.above (X := X) (I := I) ⟨x, l⟩ j
    · rw [g.side_right d hE x h j r]
      exact hE.above (g.onPart d) (g.all_partial d) (X := X) (I := I) ⟨x, r⟩ j
  top {X I} x h := by
    rcases (Face.full_join _ _).mp h with l|r
    · rw [g.side_left d x h _ l]
      exact congrArg (fun m : φ.part ⟶ A => atLabel m (X := X) (I := I) ⟨x, l⟩) d.finish
    · rw [g.side_right d hE x h _ r]
      exact congrArg (fun m : (g.whereFull d).part ⟶ A => atLabel m (X := X) (I := I) ⟨x, r⟩)
        (hE.finish (g.onPart d) (g.all_partial d))
  natural {X Y I J} x h j f k h' := by
    rcases (Face.full_join _ _).mp h with l|r
    · have l' : Face.Full (φ.val (move x f k)) := by
        rw [← φ.natural]; exact Face.full_substitute _ _ l
      rw [g.side_left d x h j l, g.side_left d _ h' _ l']
      have q := d.path.natural (X := X) (I := I) ⟨x, l⟩ j f k
      rw [φ.part_move] at q
      exact q
    · have r' : Face.Full ((g.whereFull d).val (move x f k)) := by
        rw [← Extent.natural]; exact Face.full_substitute _ _ r
      rw [g.side_right d hE x h j r, g.side_right d hE _ h' _ r']
      have q := (E.path (g.onPart d) (g.all_partial d)).natural (X := X) (I := I) ⟨x, r⟩ j f k
      rw [Extent.part_move] at q
      exact q

abbrev correction (hE : E.Lawful) (F : Composition a) := F.backwards (g.adjust d hE)

include hF
theorem correction_over : (g.correction d hE F).Above a (Line.const (d.b ≫ a)) :=
  fun x j => F.backwards_over _ hF x j

theorem correction_left : (g.correction d hE F).reindex φ.incl = d.path := by
  apply Line.ext
  intro X I x j
  have h : Face.Full ((φ.join (g.whereFull d)).val x.val) := (Face.full_join _ _).mpr (.inl x.property)
  exact (F.backwards_tube (g.adjust d hE) hF _ h j).trans (g.side_left d x.val h j x.property)

theorem correction_right : (g.correction d hE F).reindex (g.whereFull d).incl =
    E.path (g.onPart d) (g.all_partial d) := by
  apply Line.ext
  intro X I x j
  have h : Face.Full ((φ.join (g.whereFull d)).val x.val) := (Face.full_join _ _).mpr (.inr x.property)
  exact (F.backwards_tube (g.adjust d hE) hF _ h j).trans (g.side_right d hE x.val h j x.property)

omit hF in
theorem extend_pre (σ : Q ⟶ P) :
    (g.whereFull d).along σ ≫ E.lift (g.onPart d) (g.all_partial d) =
      E.lift (g.onPart (d.pre σ)) (g.all_partial (d.pre σ)) ∧
    (E.path (g.onPart d) (g.all_partial d)).reindex ((g.whereFull d).along σ) =
      E.path (g.onPart (d.pre σ)) (g.all_partial (d.pre σ)) := by
  erw [hE.lift_pre, hE.path_pre]
  have aux {S : Ordinary.{u}} {ψ : Extent S} (x y : PartialFiber a e ψ) (hx hy) (p : x = y) :
      E.lift x hx = E.lift y hy ∧ E.path x hx = E.path y hy := by
    subst y
    exact ⟨rfl, rfl⟩
  exact aux _ _ _ _ (g.partial_pre d σ).symm

theorem correction_pre (σ : Q ⟶ P) :
    (g.correction d hE F).reindex σ = g.correction (d.pre σ) hE F := by
  have e' : (g.adjust d hE).reverse.reindex σ = (g.adjust (d.pre σ) hE).reverse := by
    apply Box.ext
    · rfl
    intro X I x h j
    change g.side d E (atLabel σ x) h (Chain.reverse j) =
      g.side (d.pre σ) E x h (Chain.reverse j)
    rcases (Face.full_join _ _).mp h with l|r
    · erw [g.side_left d _ _ _ l, g.side_left (d.pre σ) _ _ _ l]
      rfl
    · erw [g.side_right d hE _ _ _ r, g.side_right (d.pre σ) hE _ _ _ r]
      exact congrArg (fun M : Line (g.whereFull (d.pre σ)).part A =>
        M.val (X := X) (I := I) ⟨x, r⟩ (Chain.reverse j)) (g.extend_pre d hE σ).2
  exact congrArg Line.reverse ((F.fill_uniform _ hF σ).trans (congrArg F.fill e'))

theorem solve :
    ∃ s : P ⟶ g.glued, s ≫ g.unglue = (g.correction d hE F).atEnd false ∧
      (g.whereFull d).incl ≫ s = E.lift (g.onPart d) (g.all_partial d) ≫ g.embed := by
  refine g.intro_exists _ _ (Line.Above.atEnd (g.correction_over d hE hF) false) _ ?_
  exact (hE.start (g.onPart d) (g.all_partial d)).symm.trans
    (congrArg (fun K => Line.atEnd K false) (g.correction_right d hE hF).symm)

def solution (hE : E.Lawful) (hF : F.Lawful) := (g.solve d hE hF).choose

theorem solution_over : g.solution d hE hF ≫ g.proj = d.b ≫ a :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ a) (g.solve d hE hF).choose_spec.1).trans
      (Line.Above.atEnd (g.correction_over d hE hF) false))

theorem solution_pre (σ : Q ⟶ P) :
    σ ≫ g.solution d hE hF = g.solution (d.pre σ) hE hF := by
  apply g.ext_over _ _ (g.solution_over (d.pre σ) hE hF)
  · rw [Category.assoc]
    exact (congrArg (σ ≫ ·) (g.solve d hE hF).choose_spec.1).trans
      ((congrArg (fun M => Line.atEnd M false) (g.correction_pre d hE hF σ)).trans
        (g.solve (d.pre σ) hE hF).choose_spec.1.symm)
  · let k := (g.whereFull d).along σ
    exact (congrArg (k ≫ ·) (g.solve d hE hF).choose_spec.2).trans
      ((congrArg (· ≫ g.embed) (g.extend_pre d hE σ).1).trans
        (g.solve (d.pre σ) hE hF).choose_spec.2.symm)

theorem solution_face : φ.incl ≫ g.solution d hE hF = d.y := by
  apply g.ext_over _ _ (show d.y ≫ g.proj = φ.incl ≫ d.b ≫ a from d.over)
  · rw [Category.assoc]
    exact (congrArg (φ.incl ≫ ·) (g.solve d hE hF).choose_spec.1).trans
      ((congrArg (fun M => Line.atEnd M false) (g.correction_left d hE hF)).trans d.start)
  · let f := φ.reindex (g.whereFull d).incl
    let k := (g.whereFull d).along φ.incl
    let v := f.into k (by intro X I x; exact x.val.property)
    have eq := (congrArg (f.incl ≫ ·) (g.solve d hE hF).choose_spec.2).trans
      ((congrArg (· ≫ g.embed) (hE.lift_face (g.onPart d) (g.all_partial d))).trans
        (g.face_embed d.y _ (g.partial_full d)))
    exact congrArg (v ≫ ·) eq

def unglueExtension (hE : E.Lawful) (hF : F.Lawful) :
    FiberExtension a g.unglue (Extent.top W) where
  lift z _ := g.solution z hE hF
  path z _ := g.correction z hE F

theorem unglueExtension_lawful : (g.unglueExtension hE hF).Lawful where
  above z _ := g.correction_over z hE hF
  start z _ := (g.solve z hE hF).choose_spec.1.symm
  finish z _ := F.backwards_start (g.adjust z hE) hF
  lift_face z _ := g.solution_face z hE hF
  path_face z _ := g.correction_left z hE hF
  lift_pre z _ σ := g.solution_pre z hE hF σ
  path_pre z _ σ := g.correction_pre z hE hF σ
end SquareKit.Cubical.SmoothModes.Glue
