import SquareKit.Internal.Cubical.SmoothPatchUniformity
import SquareKit.Internal.Cubical.SmoothPatchAdjustment

/-! Composition on patch inputs by applying the chosen composition
to each chain. The base parameter is retained even for empty data. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes.PatchInput
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Chain
universe u
variable {I J K : Cubeᵒᵖ} {X Y Z U V : Siteᵒᵖ}
variable {M W A P : Ordinary.{u}} {p : M ⟶ W} {q : A ⟶ M}

open Observation
variable {L : Line P (all p)} {φ : Extent P} (b : Box (induced p q) L φ)
  {F : Composition q} (hF : F.Lawful)

def atChain (L : Line P (all p)) (x : Value P X I) (k : I ⟶ J)
    (f : X ⟶ Y) (hf : (L.val x (Cube.endpoint _ true)).sieve f.unop)
    (c : Chain J Y Z) (hc : c.Valid) : Observation L X Y Z J where
  x := move x (𝟙 X) k
  f := f
  hf := by
    rw [sieve_line _ _ _ (Cube.comp k.unop (Cube.endpoint _ true)), ← L.natural]
    rw [sieve_move (p := p) (L.val x _) (𝟙 X) k]
    simpa using hf
  c := c
  hc := hc

def result (x : Value P X I) : Descent A (L.val x (Cube.endpoint _ true)).sieve I where
  get {_} k {_ _} f hf c hc := (atChain L x k f hf c hc).finish b F
  natural {_ _} k l {_ Z} f hf c hc := by
    let t := atChain L x k f hf c hc
    let v := atChain L x (k ≫ l) f hf (c.subst l) (valid_subst l hc)
    have e : move t.x (𝟙 X) l = atLabel (𝟙 P) v.x := by
      change move (move x (𝟙 X) k) (𝟙 X) l = move x (𝟙 X) (k ≫ l)
      rw [move_move, Category.id_comp]
    have w := t.finish_move b (𝟙 P) v (𝟙 X) (𝟙 Z) l hF e
      (t.reads_move (𝟙 P) (𝟙 X) l v rfl rfl)
    simp only [move, A.map_id, NatTrans.id_app, types_id_apply] at w
    exact w
  omit_zero {J} k {_ Z _ _} f hf {c d} hc hd {g h} e := by
    let t := atChain L x k (f ≫ g) (Sieve.downward_closed _ hf g.unop) d hd
    let v := atChain L x k f hf c hc
    have w := t.finish_move b (𝟙 P) v (𝟙 X) h (𝟙 J) hF (move_id _)
      (t.reads_omit (𝟙 P) h v g rfl e)
    simp only [move, (A.obj Z).map_id, types_id_apply] at w
    exact w.symm

theorem read_at {N : Ordinary.{u}} {d : N ⟶ W} (x : PatchInput d X I) (k : I ⟶ J)
    (f : X ⟶ Y) (hf hg) (c : Chain J Y Z) (hc) :
    (move (W := all d) x (𝟙 X) k).data.get (𝟙 J) f hf c hc = x.data.get k f hg c hc := by
  revert hf
  rw [move_eq]
  intro hf
  change x.data.get (k ≫ 𝟙 J) (𝟙 X ≫ f) hf c hc = _
  simp only [Category.id_comp, Category.comp_id]

theorem result_over (x : Value P X I) :
    Descent.map q (result b hF x) = (L.val x (Cube.endpoint _ true)).data := by
  apply Descent.ext
  funext J k Y Z f hf c hc
  have e : L.val (move x (𝟙 X) k) (Cube.endpoint _ true) =
      move (L.val x (Cube.endpoint _ true)) (𝟙 X) k := by rw [L.natural, Cube.comp_endpoint]
  have h : (L.val (move x (𝟙 X) k) (Cube.endpoint _ true)).sieve f.unop := by
    rw [sieve_line _ _ _ (Cube.endpoint _ false)]
    exact (atChain L x k f hf c hc).hf
  refine ((atChain L x k f hf c hc).finish_over b hF h).trans ?_
  change (L.val (move x (𝟙 X) k) (Cube.endpoint _ true)).data.get (𝟙 J) f h c hc = _
  revert h
  rw [e]
  intro h
  exact read_at _ _ _ _ _ _ _

def output (x : Value P X I) : PatchInput (q ≫ p) X I where
  sieve := (L.val x (Cube.endpoint _ true)).sieve
  covers := (L.val x (Cube.endpoint _ true)).covers
  base := (L.val x (Cube.endpoint _ true)).base
  data := result b hF x
  over := by
    intro J k Y Z f hf c hc
    have e := congrArg (fun d => d.get k f hf c hc) (result_over b hF x)
    exact (congrArg (atLabel p) e).trans ((L.val x (Cube.endpoint _ true)).over k f hf c hc)

theorem output_move (x : Value P X I) (a : X ⟶ Y) (k : I ⟶ J) :
    (output b hF x).act a k = output b hF (move x a k) := by
  have e : (L.val x (Cube.endpoint _ true)).act a k =
      L.val (move x a k) (Cube.endpoint _ true) := by
    rw [← move_eq (p := p) (L.val x _) a k, L.natural, Cube.comp_endpoint]
  refine ext (congrArg (PatchInput.sieve (p := p)) e) (congrArg (PatchInput.base (p := p)) e) ?_
  intro K l U V f hf hg c hc
  let t := atChain L x (k ≫ l) (a ≫ f) hf c hc
  let v := atChain L (move x a k) l f hg c hc
  have em : move t.x a (𝟙 K) = atLabel (𝟙 P) v.x := by
    change move (move x (𝟙 X) (k ≫ l)) a (𝟙 K) = move (move x a k) (𝟙 Y) l
    rw [move_move, move_move, Category.id_comp, Category.comp_id, Category.comp_id]
  have w := t.finish_move b (𝟙 P) v a (𝟙 V) (𝟙 K) hF em
    (t.reads_move (𝟙 P) a (𝟙 K) v rfl (subst_id c).symm)
  rw [move_id] at w
  exact w

def compose (p : M ⟶ W) {F : Composition q} (hF : F.Lawful) : Composition (induced p q) where
  comp _ _ b := transformation (P := _) (W := all (q ≫ p)) (output b hF)
    (fun x f k => (move_eq _ _ _).trans (output_move b hF x f k))

theorem output_full (x : Value P X I) (hx : Face.Full (φ.val x)) :
    output b hF x = b.tube x hx (Cube.endpoint _ true) := by
  have e := (b.over x hx (Cube.endpoint _ true)).symm
  refine ext (congrArg (PatchInput.sieve (p := p)) e) (congrArg (PatchInput.base (p := p)) e) ?_
  intro J k Y Z f hf hg c hc
  have hz : Face.Full (φ.val (move x (𝟙 X) k)) := by
    rw [← φ.natural]
    exact Face.full_substitute _ _ hx
  have eq := b.natural x hx (Cube.endpoint _ true) (𝟙 X) k hz
  rw [Cube.comp_endpoint] at eq
  have ht : (b.tube (move x (𝟙 X) k) hz (Cube.endpoint _ true)).sieve f.unop := by
    rw [← eq, sieve_move (p := q ≫ p) (b.tube x hx _) _ _]
    simpa using hg
  refine ((atChain L x k f hf c hc).finish_full b hF hz ht).trans ?_
  change (b.tube (move x (𝟙 X) k) hz (Cube.endpoint _ true)).data.get (𝟙 J) f ht c hc = _
  revert ht
  rw [← eq]
  intro ht
  exact read_at _ _ _ _ _ _ _

theorem output_reindex {D : Ordinary.{u}} (σ : D ⟶ P) (x : Value D X I) :
    output b hF (atLabel σ x) = output (b.reindex σ) hF x := by
  refine ext rfl rfl ?_
  intro J k Y Z f hf hg c hc
  let t := atChain L (atLabel σ x) k f hf c hc
  let v := atChain (L.reindex σ) x k f hg c hc
  have e : move t.x (𝟙 X) (𝟙 J) = atLabel σ v.x :=
    (move_id _).trans (label_move σ x (𝟙 X) k).symm
  have w := t.finish_move b σ v (𝟙 X) (𝟙 Z) (𝟙 J) hF e
    (t.reads_move σ (𝟙 X) (𝟙 J) v (Category.id_comp _).symm (subst_id c).symm)
  rw [move_id] at w
  exact w

theorem compose_lawful (p : M ⟶ W) {F : Composition q} (hF : F.Lawful) :
    (compose p hF).Lawful where
  over L φ b := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    refine ext rfl rfl ?_
    intro J k Y Z f hf hg c hc
    exact congrArg (fun d => d.get k f hg c hc) (result_over b hF x)
  full {_} _ _ b {_ _} x hx := output_full b hF x hx
  uniform _ _ b σ := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact output_reindex b hF σ x

end SquareKit.Cubical.SmoothModes.PatchInput

namespace SquareKit.Cubical.SmoothModes.Covered
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u
variable {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {M W A : Ordinary.{u}}

def post (q : A ⟶ M) (x : Covered A X I) : Covered M X I :=
  ⟨x.sieve, x.covers, atLabel q x.val⟩

def postMap (q : A ⟶ M) : all A ⟶ all M :=
  transformation (P := all A) (W := all M) (post q) (fun x f k => by
    refine (move_eq _ _ _).trans (Eq.trans ?_ (congrArg (post q) (move_eq x f k).symm))
    exact Covered.ext rfl (label_move q x.val f k).symm)

theorem unitMap_induced (p : M ⟶ W) (q : A ⟶ M) :
    unitMap (q ≫ p) ≫ PatchInput.induced p q = postMap q ≫ unitMap p := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  refine PatchInput.ext rfl rfl ?_
  intro J k Y Z f hf hg c hc
  exact label_move q x.val (f ≫ c.path) k

end SquareKit.Cubical.SmoothModes.Covered

namespace SquareKit.Cubical.SmoothModes.PatchInput
open CategoryTheory IndexedTree
universe u
variable {M W A : Ordinary.{u}} {p : M ⟶ W} {q : A ⟶ M}

/-- Lift the canonicalization of descent data through q, retaining
the whole inverse line on canonical inputs. -/
theorem lift (R : Patching (Projection.ofMap p)) {F : Composition q} (hF : F.Lawful) :
    ∃ (b : all (q ≫ p) ⟶ all (q ≫ p)) (K : Line (Covered.all A) (all (q ≫ p))),
      b ≫ induced p q = induced p q ≫ (adjustment R).second.atEnd true ∧
      K.Above (induced p q) ((inverse R).reindex (Covered.postMap q ≫ Covered.unitMap p)) ∧
      K.atEnd false = Covered.unitMap (q ≫ p) ≫ b ∧ K.atEnd true = Covered.unitMap (q ≫ p) := by
  have h := lift_along_unit R (Covered.postMap q) (Covered.unitMap_induced p q)
    (compose_lawful p hF) (𝟙 _) (Category.id_comp _)
  simpa only [Category.comp_id] using h

end SquareKit.Cubical.SmoothModes.PatchInput
