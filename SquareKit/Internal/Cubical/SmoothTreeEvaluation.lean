import SquareKit.Internal.Cubical.SmoothTreeAlgebra

/-! Evaluation of good trees into an algebra, including a larger displayed target. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite
universe u v
namespace IndexedTree
variable {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ}
variable {A W : Ordinary.{u}} {M : Ordinary.{v}}

variable {D : Projection M W} {w : Value W X I} {m : Value M X I}

variable {π : A ⟶ W}

/-- Evaluation as a relation, so matching can be established on the
evaluated children before forming their parent's descent datum. -/
inductive Eval (B : Algebra π D) :
    {X : Siteᵒᵖ} → {I : Cubeᵒᵖ} → Value W X I → Raw A X I → Value M X I → Prop where
  | leaf {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {w : Value W X I} (a : Value A X I) (eq : (π.app X).app I a = w) :
      Eval B w (.leaf a) (B.leaf a)
  | patch {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {w : Value W X I} {S : Sieve X.unop} {hs}
      {p : PatchBranches (Raw A) S I} (d : Descent M S I) (hd : PatchOver D w d)
      (children : ∀ {J : Cubeᵒᵖ} (k : I ⟶ J) {Y Z : Siteᵒᵖ} (f : X ⟶ Y) (hf)
        (c : Chain J Y Z) (hc), Eval B (move w (f ≫ c.path) k) (p k f hf c hc) (d.get k f hf c hc)) :
      Eval B w (.patch S hs (@p)) (B.patch hs w d hd)
  | linv {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {w : Value W X I} {S : Sieve X.unop} {hs}
      {a : Raw A X I} {r h0 h1} {m : Value M X I} (ha : Eval B w a m) :
      Eval B w (.linv S hs a r h0 h1) (B.inverse S hs m r)
  | hcomp {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {w : Value W X I} {φ : Face.Carrier I.unop.dimension}
      {h} {a : Raw A X I} {t : TubeBranches (Raw A) X (I := I) φ}
      {m : Value M X I} (s : TubeBranches (Value M) X (I := I) φ)
      (ha : Eval B w a m) (hs : TubeOver D m s)
      (children : ∀ {J : Cubeᵒᵖ} (k : I ⟶ J) (hk) {Y : Siteᵒᵖ} (f : X ⟶ Y) (r),
        Eval B (move w f k) (t k hk f r) (s k hk f r)) :
      Eval B w (.hcomp φ h a (@t)) (B.hcomp h m s hs)

namespace Eval
variable {B : Algebra π D} {a : Raw A X I}

theorem over (e : Eval B w a m) : D.get m = w := by
  induction e with
  | leaf _ eq => exact (B.leaf_over _).trans eq
  | patch => exact B.patch_over _ _ _ _
  | linv _ ih => exact (B.inverse_over _ _ _ _).trans ih
  | hcomp _ _ _ _ ih _ => exact (B.hcomp_over _ _ _ _).trans ih

theorem unique (e : Eval B w a m) {n : Value M X I} (e' : Eval B w a n) : m = n := by
  induction e with
  | leaf => cases e'; rfl
  | patch d hd _ ih =>
    cases e' with
    | patch d' hd' children =>
      have : d = d' := by
        apply Descent.ext
        funext J k Y Z f hf c hc
        exact ih k f hf c hc (children k f hf c hc)
      subst d'
      rfl
  | linv _ ih =>
    cases e' with
    | linv ha => rw [ih ha]
  | hcomp s _ _ _ ih is =>
    cases e' with
    | hcomp s' ha _ children =>
      have : @s = @s' := by
        funext J k hk Y f r
        exact is k hk f r (children k hk f r)
      subst s'
      cases ih ha
      rfl

theorem restrict (e : Eval B w a m) (f : X ⟶ Y) (k : I ⟶ J) :
    Eval B (move w f k) (a.act f k) (move m f k) := by
  induction e generalizing Y J with
  | leaf a eq =>
    rw [B.leaf_move]
    refine Eval.leaf (move a f k) ?_
    rw [← B.leaf_over, ← B.leaf_move, D.natural, B.leaf_over, eq]
  | @patch X I w S hs p d hd children ih =>
    rw [B.patch_move]
    apply Eval.patch
    intro K l U V g hg c hc
    rw [move_move, ← Category.assoc f]
    exact children _ _ _ _ _
  | @linv X I w S hs a r h0 h1 m ha ih =>
    rw [B.inverse_move]
    by_cases e : Cube.comp k.unop r = Cube.endpoint _ false
    · rw [Raw.linv_zero a f k e, e, B.zero, ← ha.over, ← D.natural]
      apply Eval.patch
      intro K l U V g hg c hc
      rw [D.natural, ha.over, move_move]
      change Eval B _ _ (move (move m f k) (g ≫ c.path) l)
      rw [move_move]
      exact ih _ _
    by_cases e' : Cube.comp k.unop r = Cube.endpoint _ true
    · rw [Raw.linv_one a f k e', e', B.one]
      exact ih f k
    rw [Raw.linv_inner a f k e e']
    exact .linv (ih f k)
  | @hcomp X I w φ h a t m s ha hs children ih _ =>
    by_cases e : Face.Full (Face.substitute k.unop φ)
    · rw [Raw.comp_full a t f k e, B.full _ _ _ _ f k e]
      exact children _ _ _ _
    rw [Raw.comp_partial a t f k e, B.partial_move _ _ _ _ f k e]
    apply Eval.hcomp _ (ih f k) (hs.restrict f k)
    intros
    rw [move_move]
    exact children _ _ _ _

theorem total (B : Algebra π D) (ha : Good π w a) : ∃ m, Eval B w a m := by
  induction ha with
  | leaf e => exact ⟨_, .leaf _ e⟩
  | @patch X I w S hs p hp children ih =>
    choose q hq using @ih
    let d : Descent M S I := {
      get := @q
      natural := by
        intro J K k l Y Z f hf c hc
        have e := (hq k f hf c hc).restrict (𝟙 Z) l
        rw [move_move, Category.comp_id, hp.natural] at e
        have e' := hq (k ≫ l) f hf (c.subst l) (Chain.valid_subst l hc)
        rw [Chain.path_subst] at e'
        have r := e.unique e'
        unfold move at r
        rw [M.map_id] at r
        exact r
      omit_zero := by
        intro J k Y Z U V f hf c b hc hb g h del
        have e := (hq k (f ≫ g) (S.downward_closed hf g.unop) b hb).restrict h (𝟙 J)
        have e' := hq k f hf c hc
        rw [hp.omit_zero k f hf hc hb del, del.path_eq] at e'
        rw [move_move, Category.comp_id, Category.assoc, Category.assoc] at e
        have r := e'.unique e
        unfold move at r
        rw [(M.obj Z).map_id] at r
        exact r }
    have hd : PatchOver D w d := by
      intro J k Y Z f hf c hc
      exact (hq k f hf c hc).over
    exact ⟨_, .patch d hd (@hq)⟩
  | linv _ ih =>
    obtain ⟨_, e⟩ := ih
    exact ⟨_, .linv e⟩
  | @hcomp X I w φ h a t ha ht bottom children ih is =>
    obtain ⟨m, em⟩ := ih
    choose s es using @is
    have hs : TubeOver D m (@s) (φ := φ) := by
      constructor
      · intro J k hk Y f r
        rw [em.over]
        exact (es k hk f r).over
      · intro J k hk Y f
        have e := es k hk f (Cube.endpoint _ false)
        rw [bottom] at e
        exact e.unique (em.restrict f k)
      · intro Y Z J K f k hk r g l hl
        have e := (es k hk f r).restrict g l
        rw [move_move, ht f k hk r g l hl] at e
        exact e.unique (es _ _ _ _)
    exact ⟨_, .hcomp (@s) em hs (@es)⟩

end Eval

namespace Algebra
variable (B : Algebra π D)

/-- Handle leaves by reduction, including when the target is larger.
Elsewhere the unique witness suffices. -/
def fold (t : Total π X I) : Value M X I :=
  match t.tree with
  | .leaf a => B.leaf a
  | _ => (Eval.total B t.good).choose

theorem fold_leaf (a : Value A X I) :
    B.fold (((includeLeaf π).app X).app I a) = B.leaf a := rfl

theorem eval_fold (t : Total π X I) : Eval B t.base t.tree (B.fold t) := by
  obtain ⟨w, a, ha⟩ := t
  cases a with
  | leaf a =>
    cases ha with
    | leaf e => exact .leaf a e
  | _ => exact (Eval.total B ha).choose_spec

theorem fold_over (t : Total π X I) : D.get (B.fold t) = t.base := (B.eval_fold t).over

theorem fold_move (t : Total π X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (B.fold t) f k = B.fold (t.restrict f k) :=
  ((B.eval_fold t).restrict f k).unique (B.eval_fold (t.restrict f k))

/-- A displayed algebra also projects the constructors to the corresponding
trees. Endpoint equations follow from those of the algebra. -/
structure Displays (q : Projection M (trees π)) : Prop where
  base : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (m : Value M X I), (q.get m).base = D.get m
  leaf : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (a : Value A X I), (q.get (B.leaf a)).tree = .leaf a
  patch : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {S : Sieve X.unop}
    (hs : S ∈ SmoothOpenSite.topology X.unop) (w : Value W X I) (d : Descent M S I) (hd),
    (q.get (B.patch hs w d hd)).tree =
      .patch S hs (fun {_} k {_ _} f hf c hc => (q.get (d.get k f hf c hc)).tree)
  linv : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (S : Sieve X.unop) (hs) (m : Value M X I) (r) (h0 h1),
    (q.get (B.inverse S hs m r)).tree = .linv S hs (q.get m).tree r h0 h1
  hcomp : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {φ : Face.Carrier I.unop.dimension} (h : ¬ Face.Full φ)
    (m : Value M X I) (t : TubeBranches (Value M) X (I := I) φ) (ht),
    (q.get (B.hcomp h m t ht)).tree =
      .hcomp φ h (q.get m).tree (fun {_} k hk {_} f r => (q.get (t k hk f r)).tree)

variable {B} {q : Projection M (trees π)}

theorem Displays.tree (hq : B.Displays q) {a : Raw A X I} (e : Eval B w a m) :
    (q.get m).tree = a := by
  induction e with
  | leaf => exact hq.leaf _
  | patch _ _ _ ih =>
    refine (hq.patch _ _ _ _).trans ?_
    exact Raw.patch_ext rfl (by intros; exact ih _ _ _ _ _)
  | @linv _ _ _ S hs a r h0 h1 m _ ih => rw [hq.linv S hs m r h0 h1, ih]
  | hcomp _ _ _ _ ih is =>
    refine (hq.hcomp _ _ _ _).trans ?_
    exact Raw.hcomp_ext rfl ih (by intros; exact is _ _ _ _)

theorem Displays.section_fold (hq : B.Displays q) (t : Total π X I) :
    q.get (B.fold t) = t :=
  Total.ext ((hq.base _).trans (B.fold_over t)) (hq.tree (B.eval_fold t))

end Algebra
end IndexedTree
end SquareKit.Cubical.SmoothModes
