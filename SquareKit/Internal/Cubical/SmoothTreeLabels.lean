import SquareKit.Internal.Cubical.SmoothIndexedTree

/-! Relabel the leaves. Arbitrary functions suffice for a size bound.
Only natural maps are used to change the underlying presheaf. The
injectivity test examines just the fibers reached from the given root. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite
universe u v w
variable {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ}
open IndexedTree
variable {A W : Ordinary.{u}} {B : Ordinary.{v}}

def Raw.relabel (ρ : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ}, Value A X I → Value B X I)
    (a : Raw A X I) : Raw B X I :=
  Raw.rec (motive := fun U L _ => Raw B U L)
    (fun {_ _} a => .leaf (ρ a))
    (fun {_ _} S hs _ ih => .patch S hs ih)
    (fun {_ _} S hs _ r h0 h1 ih => .linv S hs ih r h0 h1)
    (fun {_ _} φ h _ _ cap tube => .hcomp φ h cap tube)
    a

variable {π : A ⟶ W} {w : Value W X I}

/-- A possible label over a restriction of w. -/
def Reachable (π : A ⟶ W) (w : Value W X I) {Y : Siteᵒᵖ} {J : Cubeᵒᵖ} (a : Value A Y J) : Prop :=
  ∃ (f : X ⟶ Y) (k : I ⟶ J), (π.app Y).app J a = move w f k

theorem relabel_injective_at (ρ : ∀ {Y : Siteᵒᵖ} {J : Cubeᵒᵖ}, Value A Y J → Value B Y J)
    (hρ : ∀ {Y : Siteᵒᵖ} {J : Cubeᵒᵖ} {a b : Value A Y J}, Reachable π w a → (π.app Y).app J a = (π.app Y).app J b → ρ a = ρ b → a = b)
    {w' : Value W Y J} {a : Raw A Y J} (ha : Good π w' a)
    (f : X ⟶ Y) (k : I ⟶ J) (hw : w' = move w f k)
    {b : Raw A Y J} (hb : Good π w' b) (h : a.relabel ρ = b.relabel ρ) : a = b := by
  induction ha with
  | leaf e =>
    cases hb with
    | leaf e' =>
      apply congrArg Raw.leaf
      exact hρ ⟨f, k, e.trans hw⟩ (e.trans e'.symm) (Raw.leaf.inj h)
    | _ => cases h
  | @patch Y J v S hs p hp children ih =>
    cases hb with
    | patch _ children' =>
      obtain ⟨rfl, eq⟩ := Raw.patch.inj h
      have he := eq_of_heq eq
      apply congrArg (Raw.patch S hs)
      funext K l U V g hg c hc
      exact ih l g hg c hc (f ≫ g ≫ c.path) (k ≫ l) (by rw [hw, move_move]) (children' l g hg c hc)
        (congrArg (fun t : PatchBranches (Raw B) S J => t l g hg c hc) he)
    | _ => cases h
  | @linv Y J v S hs a r h0 h1 ha ih =>
    cases hb with
    | linv hb =>
      obtain ⟨rfl, e, rfl⟩ := Raw.linv.inj h
      exact congrArg (fun t => Raw.linv S hs t r h0 h1) (ih f k hw hb e)
    | _ => cases h
  | @hcomp Y J v φ hφ a t ha ht bottom children ih it =>
    cases hb with
    | hcomp hb _ _ children' =>
      obtain ⟨rfl, ec, et⟩ := Raw.hcomp.inj h
      have he := eq_of_heq et
      apply congrArg₂ (Raw.hcomp φ hφ) (ih f k hw hb ec)
      funext K l hl U g r
      exact it l hl g r (f ≫ g) (k ≫ l) (by rw [hw, move_move]) (children' l hl g r)
        (congrArg (fun t : TubeBranches (Raw B) Y (I := J) φ => t l hl g r) he)
    | _ => cases h

variable {A B W V : Ordinary.{u}} {π : A ⟶ W} {τ : B ⟶ V}
  {σ : W ⟶ V} {α : A ⟶ B} {w : Value W X I} {a : Raw A X I}

abbrev atLabel (α : A ⟶ B) {X : Siteᵒᵖ} {I : Cubeᵒᵖ} := (α.app X).app I

def Raw.map (α : A ⟶ B) (a : Raw A X I) : Raw B X I :=
  a.relabel (fun {_ _} x => atLabel α x)

theorem label_move (α : A ⟶ B) (x : Value A X I) (f : X ⟶ Y) (k : I ⟶ J) :
    atLabel α (move x f k) = move (atLabel α x) f k := by
  unfold atLabel move
  rw [NatTrans.naturality_apply (α.app Y) k]
  exact congrArg ((B.obj Y).map k) (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality f) I) x)

namespace IndexedTree
/-- A smooth natural map whose source and target levels may differ. -/
structure Projection (M : Ordinary.{v}) (W : Ordinary.{u}) where
  get : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ}, Value M X I → Value W X I
  natural : ∀ {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} (m : Value M X I) (f : X ⟶ Y) (k : I ⟶ J),
    get (move m f k) = move (get m) f k

def Projection.ofMap {N : Ordinary.{u}} (p : N ⟶ W) : Projection N W where
  get m := atLabel p m
  natural m f k := label_move p m f k
end IndexedTree

theorem Raw.relabel_act {A : Ordinary.{u}} {B : Ordinary.{v}} (α : Projection A B)
    (a : Raw A X I) (f : X ⟶ Y) (k : I ⟶ J) :
    (a.act f k).relabel α.get = (a.relabel α.get).act f k := by
  induction a generalizing Y J with
  | leaf a => exact congrArg Raw.leaf (α.natural a f k)
  | patch => rfl
  | @linv X I S hs a r h0 h1 ih =>
    change _ = (linv S hs (a.relabel α.get) r h0 h1).act f k
    by_cases z : Cube.comp k.unop r = Cube.endpoint _ false
    · rw [linv_zero a f k z, linv_zero _ f k z]
      refine patch_ext rfl ?_
      intros
      exact ih _ _
    by_cases o : Cube.comp k.unop r = Cube.endpoint _ true
    · rw [linv_one a f k o, linv_one _ f k o]
      exact ih _ _
    rw [linv_inner a f k z o, linv_inner _ f k z o]
    exact congrArg (fun b => linv _ _ b _ z o) (ih f k)
  | @hcomp X I φ h a t ih _ =>
    change _ = (hcomp φ h (a.relabel α.get) (fun {_} l hl {_} g s => (t l hl g s).relabel α.get)).act f k
    by_cases e : Face.Full (Face.substitute k.unop φ)
    · rw [comp_full _ _ f k e, comp_full _ _ f k e]
    rw [comp_partial _ _ f k e, comp_partial _ _ f k e]
    refine hcomp_ext rfl (ih f k) ?_
    intros
    rfl

theorem Raw.relabel_comp {A : Ordinary.{u}} {B : Ordinary.{v}} {C : Ordinary.{w}}
    (a : Raw A X I) (α : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ}, Value A X I → Value B X I)
    (β : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ}, Value B X I → Value C X I) :
    a.relabel (fun {_ _} x => β (α x)) = (a.relabel α).relabel β := by
  induction a with
  | leaf => rfl
  | @patch X I S hs p ih =>
    apply congrArg (patch S hs)
    funext J k Y Z f hf c hc
    exact ih _ _ _ _ _
  | @linv X I S hs a r h0 h1 ih =>
    exact congrArg (fun b => linv S hs b r h0 h1) ih
  | @hcomp X I φ h a t ih it =>
    apply congrArg₂ (hcomp φ h) ih
    funext J k hk Y f r
    exact it _ _ _ _

theorem Raw.map_act (α : A ⟶ B) (a : Raw A X I) (f : X ⟶ Y) (k : I ⟶ J) :
    (a.act f k).map α = (a.map α).act f k :=
  Raw.relabel_act (Projection.ofMap α) a f k

theorem Raw.map_id (a : Raw A X I) : a.map (𝟙 A) = a := by
  induction a with
  | leaf => rfl
  | @patch X I S hs p ih =>
    apply congrArg (patch S hs)
    funext J k Y Z f hf c hc
    exact ih _ _ _ _ _
  | @linv X I S hs a r h0 h1 ih =>
    exact congrArg (fun b => linv S hs b r h0 h1) ih
  | @hcomp X I φ h a t ih it =>
    apply congrArg₂ (hcomp φ h) ih
    funext J k hk Y f r
    exact it _ _ _ _

theorem Raw.map_comp {C : Ordinary.{u}} (a : Raw A X I) (α : A ⟶ B) (β : B ⟶ C) :
    a.map (α ≫ β) = (a.map α).map β :=
  Raw.relabel_comp (B := B) (C := C) a (Projection.ofMap α).get (Projection.ofMap β).get

end SquareKit.Cubical.SmoothModes
