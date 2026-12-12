import SquareKit.Internal.Cubical.SmoothTreeLabels

/-! Operations on a target over the base of an indexed tree. The target
can live in a larger universe. The base is explicit even on empty patches. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite
universe u v
namespace IndexedTree
variable {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ}
variable {A W : Ordinary.{u}} {M : Ordinary.{v}}

structure Projection (M : Ordinary.{v}) (W : Ordinary.{u}) where
  get : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ}, Value M X I → Value W X I
  natural : ∀ {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} (m : Value M X I) (f : X ⟶ Y) (k : I ⟶ J),
    get (move m f k) = move (get m) f k

def Projection.ofMap {N : Ordinary.{u}} (p : N ⟶ W) : Projection N W where
  get m := atLabel p m
  natural m f k := label_move p m f k

variable {D : Projection M W} {S : Sieve X.unop} {w : Value W X I}

def PatchOver (D : Projection M W) (w : Value W X I) (d : Descent M S I) : Prop :=
  ∀ {J : Cubeᵒᵖ} (k : I ⟶ J) {Y Z : Siteᵒᵖ} (f : X ⟶ Y) (hf) (c : Chain J Y Z) (hc),
    D.get (d.get k f hf c hc) = move w (f ≫ c.path) k

theorem PatchOver.unit (D : Projection M W) (S : Sieve X.unop) (m : Value M X I) :
    PatchOver D (D.get m) (Descent.unit S m) :=
  by intro J k Y Z f hf c hc; exact D.natural m (f ≫ c.path) k

theorem PatchOver.restrict {d : Descent M S I} (hd : PatchOver D w d)
    (f : X ⟶ Y) (k : I ⟶ J) :
    PatchOver D (move w f k) (((Descent.restrict M S f).app I d).cube k) := by
  intro K l U V g hg c hc
  change D.get (d.get (k ≫ l) (f ≫ g) hg c hc) = _
  exact (hd (k ≫ l) (f ≫ g) hg c hc).trans (by rw [move_move, Category.assoc])

variable {φ : Face.Carrier I.unop.dimension} {m : Value M X I}

structure TubeOver (D : Projection M W) (m : Value M X I)
    (t : TubeBranches (Value M) X (I := I) φ) : Prop where
  over : ∀ {J : Cubeᵒᵖ} (k : I ⟶ J) (hk) {Y : Siteᵒᵖ} (f : X ⟶ Y) (r),
    D.get (t k hk f r) = move (D.get m) f k
  bottom : ∀ {J : Cubeᵒᵖ} (k : I ⟶ J) (hk) {Y : Siteᵒᵖ} (f : X ⟶ Y),
    t k hk f (Cube.endpoint _ false) = move m f k
  natural : ∀ {Y Z : Siteᵒᵖ} {J K : Cubeᵒᵖ} (f : X ⟶ Y) (k : I ⟶ J) (hk) (r : Chain.Weight J)
    (g : Y ⟶ Z) (l : J ⟶ K) (hl),
    move (t k hk f r) g l = t (k ≫ l) hl (f ≫ g) (Cube.comp l.unop r)

theorem TubeOver.restrict {t : TubeBranches (Value M) X (I := I) φ}
    (ht : TubeOver D m t) (f : X ⟶ Y) (k : I ⟶ J) :
    TubeOver (φ := Face.substitute k.unop φ) D (move m f k)
      (fun {_} l hl {_} g s =>
        t (k ≫ l) (by rw [Face.substitute_comp] at hl; exact hl) (f ≫ g) s) where
  over := by intros; rw [ht.over, D.natural, move_move]
  bottom := by intros; rw [ht.bottom, move_move]
  natural := by
    intro U V K L g l hl r i n hn
    have hx : Face.Full (Face.substitute ((k ≫ l) ≫ n).unop φ) := by
      rw [Category.assoc]
      rw [Face.substitute_comp] at hn
      exact hn
    simpa only [Category.assoc] using ht.natural (f ≫ g) (k ≫ l)
      (by rw [Face.substitute_comp] at hl; exact hl) r i n hx

/-- Relative patch and its inverse path, with no branch or composition
chosen yet. -/
structure Patching (D : Projection M W) where
  patch : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {S : Sieve X.unop}, S ∈ SmoothOpenSite.topology X.unop →
    ∀ (w : Value W X I) (d : Descent M S I), PatchOver D w d → Value M X I
  patch_over : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {S : Sieve X.unop}
    (hs : S ∈ SmoothOpenSite.topology X.unop) (w : Value W X I) (d : Descent M S I) (hd),
    D.get (patch hs w d hd) = w
  patch_move : ∀ {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {S : Sieve X.unop}
    (hs : S ∈ SmoothOpenSite.topology X.unop) (w : Value W X I) (d : Descent M S I)
    (hd : PatchOver D w d) (f : X ⟶ Y) (k : I ⟶ J),
    move (patch hs w d hd) f k =
      patch (SmoothOpenSite.topology.pullback_stable f.unop hs) _ _ (hd.restrict f k)
  inverse : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (S : Sieve X.unop), S ∈ SmoothOpenSite.topology X.unop →
    Value M X I → Chain.Weight I → Value M X I
  inverse_over : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (S : Sieve X.unop) (hs) (m : Value M X I) (r),
    D.get (inverse S hs m r) = D.get m
  zero : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (S : Sieve X.unop) (hs) (m : Value M X I),
    inverse S hs m (Cube.endpoint _ false) = patch hs _ _ (PatchOver.unit D S m)
  one : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (S : Sieve X.unop) (hs) (m : Value M X I),
    inverse S hs m (Cube.endpoint _ true) = m
  inverse_move : ∀ {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} (S : Sieve X.unop) (hs) (m : Value M X I)
    (r) (f : X ⟶ Y) (k : I ⟶ J),
    move (inverse S hs m r) f k = inverse _ (SmoothOpenSite.topology.pullback_stable f.unop hs)
      (move m f k) (Cube.comp k.unop r)

/-- A target with the same constructors and boundary rules. The equations
are on actual elements. They do not assume a map out of the trees. -/
structure Algebra (π : A ⟶ W) (D : Projection M W) extends Patching D where
  leaf : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ}, Value A X I → Value M X I
  leaf_over : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (a : Value A X I), D.get (leaf a) = (π.app X).app I a
  leaf_move : ∀ {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} (a : Value A X I) (f : X ⟶ Y) (k : I ⟶ J),
    move (leaf a) f k = leaf (move a f k)
  hcomp : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {φ : Face.Carrier I.unop.dimension}, ¬ Face.Full φ →
    ∀ (m : Value M X I) (t : TubeBranches (Value M) X (I := I) φ), TubeOver D m t → Value M X I
  hcomp_over : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {φ : Face.Carrier I.unop.dimension} (h : ¬ Face.Full φ)
    (m : Value M X I) (t : TubeBranches (Value M) X (I := I) φ) (ht),
    D.get (hcomp h m t ht) = D.get m
  full : ∀ {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {φ : Face.Carrier I.unop.dimension} (h : ¬ Face.Full φ)
    (m : Value M X I) (t : TubeBranches (Value M) X (I := I) φ) (ht)
    (f : X ⟶ Y) (k : I ⟶ J) (e),
    move (hcomp h m t ht) f k = t k e f (Cube.endpoint _ true)
  partial_move : ∀ {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {φ : Face.Carrier I.unop.dimension} (h : ¬ Face.Full φ)
    (m : Value M X I) (t : TubeBranches (Value M) X (I := I) φ) (ht : TubeOver D m t)
    (f : X ⟶ Y) (k : I ⟶ J) (e : ¬ Face.Full (Face.substitute k.unop φ)),
    move (hcomp h m t ht) f k = hcomp e _ _ (ht.restrict f k)

section
variable {N : Ordinary.{u}} {p : N ⟶ W}
theorem PatchOver.map {S : Sieve X.unop} {w : Value W X I} {d : Descent N S I}
    (hd : PatchOver (Projection.ofMap p) w d) :
    Descent.map p d = Descent.unit S w := by
  apply Descent.ext
  funext J k Y Z f hf c hc
  exact hd k f hf c hc
end
end IndexedTree
end SquareKit.Cubical.SmoothModes
