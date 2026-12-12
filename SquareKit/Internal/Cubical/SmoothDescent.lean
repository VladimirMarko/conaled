import SquareKit.Internal.Cubical.SmoothModes
import SquareKit.Internal.Cubical.Interval
import SquareKit.Internal.Cubical.PartialDimension

/-! Coherent descent data for a sieve on the smooth site, using cubical
weights as in Coquand, Ruch and Sattler, Definition 17 and §5.5.
The first arrow is in the sieve. After that arrow the pulled-back
sieve is maximal. Arrows run in the opposite site throughout. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite
universe u

/-- One weight per vertex after the first arrow. A singleton chain
records its target and weight, with no further arrows. -/
inductive Chain (I : Cubeᵒᵖ) : Siteᵒᵖ → Siteᵒᵖ → Type where
  | last {X} (r : Cube.Hom I.unop ⟨1⟩) : Chain I X X
  | step {X Y Z} (r : Cube.Hom I.unop ⟨1⟩) (f : X ⟶ Y) (c : Chain I Y Z) : Chain I X Z

namespace Chain
variable {I J K : Cubeᵒᵖ} {X Y Z W : Siteᵒᵖ}

def path {X Y : Siteᵒᵖ} : Chain I X Y → (X ⟶ Y)
  | .last _ => 𝟙 _
  | .step _ f c => f ≫ c.path

/-- Membership in the cubical weight object Pₙ requires a unit coordinate. -/
def Valid {X Y : Siteᵒᵖ} : Chain I X Y → Prop
  | .last r => r = Cube.endpoint _ true
  | .step r _ c => r = Cube.endpoint _ true ∨ c.Valid

def subst {X Y : Siteᵒᵖ} (k : I ⟶ J) : Chain I X Y → Chain J X Y
  | .last r => .last (Cube.comp k.unop r)
  | .step r f c => .step (Cube.comp k.unop r) f (c.subst k)

theorem valid_subst (k : I ⟶ J) {c : Chain I X Y} (h : c.Valid) : (c.subst k).Valid := by
  induction c with
  | last r => exact (congrArg (Cube.comp k.unop) h).trans (Cube.comp_endpoint _ _)
  | step r f c ih =>
    exact Or.imp (fun e => (congrArg (Cube.comp k.unop) e).trans (Cube.comp_endpoint _ _)) ih h

theorem path_subst (k : I ⟶ J) (c : Chain I X Y) : (c.subst k).path = c.path := by
  induction c with
  | last => rfl
  | step r f c ih => exact congrArg (f ≫ ·) ih

/-- Delete one zero weight. The two residual arrows change the first
and last vertices. Deleting a middle vertex composes adjacent arrows. -/
inductive Omit {I : Cubeᵒᵖ} :
    {X Y Z W : Siteᵒᵖ} → Chain I X Y → Chain I Z W → (X ⟶ Z) → (W ⟶ Y) → Prop where
  | first {X Y Z : Siteᵒᵖ} (f : X ⟶ Y) (c : Chain I Y Z) :
      Omit (.step (Cube.endpoint _ false) f c) c f (𝟙 _)
  | final {X Y : Siteᵒᵖ} (r : Cube.Hom I.unop ⟨1⟩) (f : X ⟶ Y) :
      Omit (.step r f (.last (Cube.endpoint _ false))) (.last r) (𝟙 _) f
  | later {X Y Z W V : Siteᵒᵖ} {c : Chain I Y Z} {d : Chain I W V} {g : Y ⟶ W} {h : V ⟶ Z}
      (r : Cube.Hom I.unop ⟨1⟩) (f : X ⟶ Y) (e : Omit c d g h) :
      Omit (.step r f c) (.step r (f ≫ g) d) (𝟙 _) h

theorem Omit.path_eq {c : Chain I X Y} {d : Chain I Z W}
    {g : X ⟶ Z} {h : W ⟶ Y} (e : Omit c d g h) : c.path = g ≫ d.path ≫ h := by
  induction e with
  | first => simp [path]
  | final => simp [path]
  | later r f e ih => simp [path, ih]

theorem Omit.valid {c : Chain I X Y} {d : Chain I Z W}
    {g : X ⟶ Z} {h : W ⟶ Y} (e : Omit c d g h) (hc : c.Valid) : d.Valid := by
  have ne : Cube.endpoint I.unop false ≠ Cube.endpoint I.unop true := by
    intro eq
    have bad := PartialDimension.sound (fun _ => none) (Quotient.exact eq 0)
    cases bad
  induction e with
  | first => exact Or.resolve_left hc ne
  | final => exact Or.resolve_right hc ne
  | later r f e ih => exact Or.imp_right ih hc

end Chain

variable {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ}

/-- A compatible value at every cube substitution and weighted chain.
The last omitted vertex requires restriction by h. -/
@[ext] structure Descent (A : Ordinary.{u}) (S : Sieve X.unop) (I : Cubeᵒᵖ) where
  get : ∀ {J : Cubeᵒᵖ}, (I ⟶ J) → ∀ {Y Z : Siteᵒᵖ} (f : X ⟶ Y), S f.unop →
    ∀ c : Chain J Y Z, c.Valid → (A.obj Z).obj J
  natural : ∀ {J K : Cubeᵒᵖ} (k : I ⟶ J) (l : J ⟶ K)
    {Y Z : Siteᵒᵖ} (f : X ⟶ Y) (hf : S f.unop) (c : Chain J Y Z) (hc : c.Valid),
    (A.obj Z).map l (get k f hf c hc) =
      get (k ≫ l) f hf (c.subst l) (Chain.valid_subst l hc)
  omit_zero : ∀ {J : Cubeᵒᵖ} (k : I ⟶ J)
    {Y Z W V : Siteᵒᵖ} (f : X ⟶ Y) (hf : S f.unop)
    {c : Chain J Y Z} {d : Chain J W V} (hc : c.Valid) (hd : d.Valid)
    {g : Y ⟶ W} {h : V ⟶ Z}, Chain.Omit c d g h →
    get k f hf c hc = (A.map h).app J (get k (f ≫ g) (S.downward_closed hf g.unop) d hd)

namespace Descent
variable {A : Ordinary.{u}} {S : Sieve X.unop}
def unit (S : Sieve X.unop) (a : (A.obj X).obj I) : Descent A S I where
  get {_} k {_ _} f _ c _ := (A.obj _).map k ((A.map (f ≫ c.path)).app _ a)
  natural {_ _} k l {_ _} f hf c hc := by
    simp only [Chain.path_subst, Functor.map_comp, types_comp_apply]
  omit_zero {_} k {_ _ _ _} f hf {_ _} hc hd {_ _} e := by
    simp only [e.path_eq, Functor.map_comp, NatTrans.comp_app, types_comp_apply,
      ← NatTrans.naturality_apply]

def cube (d : Descent A S I) (k : I ⟶ J) : Descent A S J where
  get l := d.get (k ≫ l)
  natural {_ _} l m {_ _} f hf c hc := by
    rw [← Category.assoc]
    exact d.natural _ _ _ _ _ _
  omit_zero {_} l {_ _ _ _} f hf {_ _} hc hd {_ _} e := d.omit_zero _ _ _ hc hd e

theorem cube_id (d : Descent A S I) : d.cube (𝟙 I) = d := by
  apply Descent.ext
  funext J k
  simp only [cube, Category.id_comp]

theorem cube_comp (d : Descent A S I) (k : I ⟶ J) (l : J ⟶ K) :
    (d.cube k).cube l = d.cube (k ≫ l) := by
  apply Descent.ext
  funext L m
  simp only [cube, Category.assoc]

/-- The cubical set of descent data at one smooth stage. -/
def dataAt (A : Ordinary.{u}) (S : Sieve X.unop) : Presheaf.Context.{u} where
  obj I := Descent A S I
  map k := TypeCat.ofHom fun d => d.cube k
  map_id _ := ConcreteCategory.hom_ext _ _ fun d => cube_id d
  map_comp k l := ConcreteCategory.hom_ext _ _ fun d => (cube_comp d k l).symm

/-- Restrict the first arrow and optionally refine the covering sieve. -/
def along (A : Ordinary.{u}) {T : Sieve Y.unop} (f : X ⟶ Y)
    (h : T ≤ S.pullback f.unop) : dataAt A S ⟶ dataAt A T where
  app _ := TypeCat.ofHom fun d => {
    get {_} k {_ _} g hg := d.get k (f ≫ g) (h _ hg)
    natural {_ _} k l {_ _} g hg c hc := d.natural k l _ (h _ hg) c hc
    omit_zero {_} k {_ _ _ _} g hg {_ _} hc hd {_ _} e := by
      have eq := d.omit_zero k (f ≫ g) (h _ hg) hc hd e
      simpa only [Category.assoc] using eq }
  naturality _ _ _ := rfl

theorem along_id (A : Ordinary.{u}) (h : S ≤ S.pullback (𝟙 X).unop := by simp) :
    along A (𝟙 X) h = 𝟙 (dataAt A S) := by
  ext I x
  apply Descent.ext
  funext J k Y Z g hg c hc
  change x.get k (𝟙 _ ≫ g) (h _ hg) c hc = x.get k g hg c hc
  simp only [Category.id_comp]

theorem along_comp (A : Ordinary.{u}) {T : Sieve Y.unop} {R : Sieve Z.unop}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : T ≤ S.pullback f.unop) (k : R ≤ T.pullback g.unop)
    (l : R ≤ S.pullback (f ≫ g).unop := by
      intro W r hr
      change S (r ≫ g.unop ≫ f.unop)
      rw [← Category.assoc]
      exact h _ (k _ hr)) :
    along A f h ≫ along A g k = along A (f ≫ g) l := by
  ext I x
  apply Descent.ext
  funext J m W V r hr c hc
  change x.get m (f ≫ g ≫ r) (h _ (k _ hr)) c hc = x.get m ((f ≫ g) ≫ r) (l _ hr) c hc
  simp only [Category.assoc]

def restrict (A : Ordinary.{u}) (S : Sieve X.unop) (g : X ⟶ Y) :
    dataAt A S ⟶ dataAt A (X := Y) (S.pullback g.unop) :=
  along A g le_rfl

def eta (A : Ordinary.{u}) (S : Sieve X.unop) : A.obj X ⟶ dataAt A S where
  app _ := TypeCat.ofHom (unit (A := A) S)
  naturality I J k := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Descent.ext
    funext K l Y Z f hf c hc
    change (A.obj Z).map l ((A.map _).app _ ((A.obj X).map k x)) =
      (A.obj Z).map (k ≫ l) ((A.map _).app _ x)
    rw [NatTrans.naturality_apply, (A.obj Z).map_comp]
    rfl

theorem eta_restrict (A : Ordinary.{u}) (S : Sieve X.unop) (g : X ⟶ Y) :
    eta A S ≫ restrict A S g = A.map g ≫ eta A (X := Y) (S.pullback g.unop) := by
  ext I x
  apply Descent.ext
  funext J k Z W f hf c hc
  change (A.obj W).map k ((A.map ((g ≫ f) ≫ c.path)).app I x) =
    (A.obj W).map k ((A.map (f ≫ c.path)).app I ((A.map g).app I x))
  rw [Category.assoc, A.map_comp g]
  rfl

/-- Read the singleton chain at weight one. -/
def sample (A : Ordinary.{u}) (S : Sieve X.unop) (f : X ⟶ Y) (hf : S f.unop) :
    dataAt A S ⟶ A.obj Y where
  app I := TypeCat.ofHom fun d =>
    d.get (𝟙 I) f hf (.last (Cube.endpoint _ true)) rfl
  naturality I J k := by
    apply ConcreteCategory.hom_ext
    intro d
    have h := d.natural (𝟙 I) k f hf (.last (Cube.endpoint _ true)) rfl
    change d.get (k ≫ 𝟙 J) f hf (.last (Cube.endpoint _ true)) rfl =
      (A.obj Y).map k (d.get (𝟙 I) f hf (.last (Cube.endpoint _ true)) rfl)
    simpa only [Chain.subst, Cube.comp_endpoint, Category.id_comp, Category.comp_id] using h.symm

theorem eta_sample (A : Ordinary.{u}) (S : Sieve X.unop) (f : X ⟶ Y) (hf : S f.unop) :
    eta A S ≫ sample A S f hf = A.map f := by
  ext I x
  change (A.obj Y).map (𝟙 I) ((A.map (f ≫ 𝟙 _)).app I x) = _
  simp

theorem restrict_sample (A : Ordinary.{u}) (S : Sieve X.unop) (f : X ⟶ Y)
    (g : Y ⟶ Z) (hg : S (f ≫ g).unop) :
    restrict A S f ≫ sample A (X := Y) (S.pullback f.unop) g hg =
      sample A S (f ≫ g) hg := rfl

variable {B : Ordinary.{u}}

def map (α : A ⟶ B) (d : Descent A S I) : Descent B S I where
  get {J} k {_ Z} f hf c hc := (α.app Z).app J (d.get k f hf c hc)
  natural {_ _} k l {_ _} f hf c hc := by
    rw [← NatTrans.naturality_apply, d.natural]
  omit_zero {J} k {_ Z _ V} f hf {_ _} hc hd {_ h} e := by
    rw [d.omit_zero k f hf hc hd e]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality h) J) _

def post (S : Sieve X.unop) (α : A ⟶ B) : dataAt A S ⟶ dataAt B S where
  app _ := TypeCat.ofHom (map α)
  naturality _ _ _ := rfl

theorem sample_post (S : Sieve X.unop) (α : A ⟶ B) (f : X ⟶ Y) (hf : S f.unop) :
    post S α ≫ sample B S f hf = sample A S f hf ≫ α.app Y := rfl

theorem eta_post (S : Sieve X.unop) (α : A ⟶ B) :
    eta A S ≫ post S α = α.app X ≫ eta B S := by
  ext I a
  apply Descent.ext
  funext J k Y Z f hf c hc
  change (α.app Z).app J ((A.obj Z).map k ((A.map (f ≫ c.path)).app I a)) =
    (B.obj Z).map k ((B.map (f ≫ c.path)).app I ((α.app X).app I a))
  rw [NatTrans.naturality_apply]
  exact congrArg ((B.obj Z).map k)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality (f ≫ c.path)) I) a)

theorem restrict_post (S : Sieve X.unop) (α : A ⟶ B) (g : X ⟶ Y) :
    restrict A S g ≫ post (X := Y) (S.pullback g.unop) α =
      post S α ≫ restrict B S g := rfl

theorem post_id (S : Sieve X.unop) (A : Ordinary.{u}) :
    post S (𝟙 A) = 𝟙 (dataAt A S) := rfl

theorem post_comp (S : Sieve X.unop) {C : Ordinary.{u}} (α : A ⟶ B) (β : B ⟶ C) :
    post S (α ≫ β) = post S α ≫ post S β := rfl

end Descent
end SquareKit.Cubical.SmoothModes
