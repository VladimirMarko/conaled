import SquareKit.Internal.Cubical.SmoothTreeLabels
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! Relabeling a displayed map acts on indexed trees. For a pullback,
lift the children at their specified base values. Uniqueness in each
fiber recovers the matching equations on the lifted children. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite
universe u v
variable {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ}
open IndexedTree
variable {A B W V : Ordinary.{u}} {π : A ⟶ W} {τ : B ⟶ V}
  {σ : W ⟶ V} {α : A ⟶ B} {w : Value W X I} {a : Raw A X I}

namespace IndexedTree
theorem Good.relabel {A W : Ordinary.{u}} {B V : Ordinary.{v}} {π : A ⟶ W} {τ : B ⟶ V}
    {w : Value W X I} {a : Raw A X I} (α : Projection A B) (σ : Projection W V)
    (e : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (a : Value A X I),
      atLabel τ (α.get a) = σ.get (atLabel π a)) (ha : Good π w a) :
    Good τ (σ.get w) (a.relabel α.get) := by
  induction ha with
  | @leaf X I w a h =>
    apply Good.leaf
    rw [← h]
    exact e a
  | @patch X I w S hs p hp _ ih =>
    apply Good.patch (p := fun {_} k {_ _} f hf c hc => (p k f hf c hc).relabel α.get)
    · constructor
      · intros
        rw [← Raw.relabel_act α, hp.natural]
      · intro J k Y Z U V f hf c d hc hd g h del
        rw [← Raw.relabel_act α, hp.omit_zero _ _ _ hc hd del]
    · intro J k Y Z f hf c hc
      rw [← σ.natural]
      exact ih _ _ _ _ _
  | linv _ ih => exact .linv ih
  | @hcomp X I w φ h a t ha ht bottom _ ih it =>
    apply Good.hcomp (t := fun {_} k hk {_} f r => (t k hk f r).relabel α.get) ih
    · intro Y Z J K f k hk r g l hl
      rw [← Raw.relabel_act α, ht f k hk r g l hl]
    · intros
      rw [bottom, Raw.relabel_act α]
    · intros
      rw [← σ.natural]
      exact it _ _ _ _

theorem Good.map (e : α ≫ τ = π ≫ σ) (ha : Good π w a) :
    Good τ (atLabel σ w) (a.map α) :=
  Good.relabel (Projection.ofMap α) (Projection.ofMap σ)
    (fun {_ _} x => congrArg (fun g => atLabel g x) e) ha

/-- The map on total tree presheaves induced by a commuting square. -/
def mapTrees (e : α ≫ τ = π ≫ σ) : trees π ⟶ trees τ where
  app X := {
    app I := TypeCat.ofHom fun t => ⟨atLabel σ t.base, t.tree.map α, Good.map e t.good⟩
    naturality I J k := by
      apply ConcreteCategory.hom_ext
      intro t
      exact Total.ext (label_move σ t.base _ _) (Raw.map_act α t.tree _ _) }
  naturality X Y f := by
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro t
    exact Total.ext (label_move σ t.base _ _) (Raw.map_act α t.tree _ _)

def FiberInjective (π : A ⟶ W) (α : A ⟶ B) : Prop :=
  ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {a b : Value A X I}, atLabel π a = atLabel π b → atLabel α a = atLabel α b → a = b

theorem map_injective (hρ : FiberInjective π α) (ha : Good π w a)
    {b : Raw A X I} (hb : Good π w b) (h : a.map α = b.map α) : a = b := by
  exact relabel_injective_at (π := π) (w := w) (B := B) (fun {_ _} x => atLabel α x)
    (fun _ => hρ) ha (𝟙 X) (𝟙 I) (move_id w).symm hb h

def FiberSurjective (π : A ⟶ W) (α : A ⟶ B) (τ : B ⟶ V) (σ : W ⟶ V) : Prop :=
  ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (w : Value W X I) (b : Value B X I), atLabel τ b = atLabel σ w →
    ∃ a, atLabel π a = w ∧ atLabel α a = b

theorem lift_tree (hi : FiberInjective π α) (hs : FiberSurjective π α τ σ)
    {v : Value V X I} {b : Raw B X I} (hb : Good τ v b)
    (w : Value W X I) (e : v = atLabel σ w) :
    ∃ a, Good π w a ∧ a.map α = b := by
  induction hb with
  | @leaf X I v b h =>
    obtain ⟨a, ha, rfl⟩ := hs w b (h.trans e)
    exact ⟨.leaf a, .leaf ha, rfl⟩
  | linv _ ih =>
    obtain ⟨a, ha, rfl⟩ := ih w e
    exact ⟨.linv _ _ a _ _ _, .linv ha, rfl⟩
  | @patch X I v S hS p hp children ih =>
    subst v
    have ex : ∀ {J : Cubeᵒᵖ} (k : I ⟶ J) {Y Z : Siteᵒᵖ} (f : X ⟶ Y) (hf : S f.unop)
        (c : Chain J Y Z) (hc : c.Valid),
        ∃ a, Good π (move w (f ≫ c.path) k) a ∧ a.map α = p k f hf c hc :=
      fun {_} k {_ _} f hf c hc => ih k f hf c hc _ (label_move σ w _ _).symm
    choose q hq eq using @ex
    refine ⟨.patch S hS @q, .patch ?_ @hq, ?_⟩
    · constructor
      · intro J K k l Y Z f hf c hc
        apply map_injective hi ((hq k f hf c hc).act (𝟙 Z) l)
        · rw [move_move, Category.comp_id]
          simpa only [Chain.path_subst] using hq (k ≫ l) f hf (c.subst l) (Chain.valid_subst l hc)
        · rw [Raw.map_act, eq, eq, hp.natural]
      · intro J k Y Z U L f hf c d hc hd g h del
        apply map_injective hi (hq k f hf c hc)
        · have hq' := (hq k (f ≫ g) (S.downward_closed hf g.unop) d hd).act h (𝟙 J)
          rw [move_move, Category.comp_id] at hq'
          simpa only [del.path_eq, Category.assoc] using hq'
        · rw [Raw.map_act, eq, eq, hp.omit_zero _ _ _ hc hd del]
    · apply congrArg (Raw.patch S hS)
      funext J k Y Z f hf c hc
      exact eq _ _ _ _ _
  | @hcomp X I v φ h a t ha ht bottom children ih it =>
    subst v
    obtain ⟨b, hb, rfl⟩ := ih w rfl
    have ex : ∀ {J : Cubeᵒᵖ} (k : I ⟶ J) (hk : Face.Full (Face.substitute k.unop φ))
        {Y : Siteᵒᵖ} (f : X ⟶ Y) (r : Chain.Weight J),
        ∃ a, Good π (move w f k) a ∧ a.map α = t k hk f r :=
      fun {_} k hk {_} f r => it k hk f r _ (label_move σ w _ _).symm
    choose q hq eq using @ex
    refine ⟨.hcomp φ h b @q, .hcomp hb ?_ ?_ @hq, ?_⟩
    · intro Y Z J K f k hk r g l hl
      apply map_injective hi ((hq k hk f r).act g l)
      · rw [move_move]
        exact hq _ _ _ _
      · rw [Raw.map_act, eq, eq, ht f k hk r g l hl]
    · intro J k hk Y f
      apply map_injective hi (hq k hk f _) (hb.act _ _)
      rw [eq, Raw.map_act, bottom]
    · apply congrArg (Raw.hcomp φ h (b.map α))
      funext J k hk Y f r
      exact eq _ _ _ _

open CategoryTheory.Limits
/-- Forming trees over the changed base gives the categorical pullback. -/
theorem mapTrees_pullback (e : IsPullback α π τ σ) :
    IsPullback (mapTrees e.w) (baseMap π) (baseMap τ) σ := by
  have hi : FiberInjective π α := fun {X I} {_ _} h k =>
    Types.ext_of_isPullback ((e.app X).app I) k h
  have hs : FiberSurjective π α τ σ := by
    intro X I w b h
    obtain ⟨a, ha, hb⟩ := Types.exists_of_isPullback ((e.app X).app I) b w h
    exact ⟨a, hb, ha⟩
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply IsPullback.of_forall_isPullback_app
  intro I
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · intro t s h
    have eb : t.base = s.base := h.2
    refine Total.ext eb (map_injective hi t.good ?_ (congrArg Total.tree h.1))
    rw [eb]
    exact s.good
  · intro b w h
    obtain ⟨a, ha, ea⟩ := lift_tree hi hs b.good w h
    exact ⟨⟨w, a, ha⟩, Total.ext h.symm ea, rfl⟩

end IndexedTree

namespace IndexedTree
theorem mapTrees_id (π : A ⟶ W) :
    mapTrees (show 𝟙 A ≫ π = π ≫ 𝟙 W by simp) = 𝟙 _ := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro t
  exact Total.ext rfl t.tree.map_id

theorem mapTrees_comp {C U : Ordinary.{u}} {β : B ⟶ C} {υ : C ⟶ U} {δ : V ⟶ U}
    (e : α ≫ τ = π ≫ σ) (e' : β ≫ υ = τ ≫ δ) :
    mapTrees (show (α ≫ β) ≫ υ = π ≫ (σ ≫ δ) by rw [Category.assoc, e', ← Category.assoc, e, Category.assoc]) =
      mapTrees e ≫ mapTrees e' := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro t
  exact Total.ext rfl (t.tree.map_comp α β)

end IndexedTree

namespace IndexedTree
theorem mapTrees_base (e : α ≫ τ = π ≫ σ) : mapTrees e ≫ baseMap τ = baseMap π ≫ σ := rfl

theorem mapTrees_leaf (e : α ≫ τ = π ≫ σ) :
    includeLeaf π ≫ mapTrees e = α ≫ includeLeaf τ := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro a
  refine Total.ext ?_ rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e.symm X) I) a

theorem mapTrees_reassemble (e : α ≫ τ = π ≫ σ) {S : Sieve X.unop}
    (hs : S ∈ SmoothOpenSite.topology X.unop) (t : Total π X I) :
    atLabel (mapTrees e) (reassemble S hs t) =
      reassemble S hs (atLabel (mapTrees e) t) := by
  refine Total.ext rfl ?_
  refine Raw.patch_ext rfl ?_
  intro J k Y Z f hf hg c hc
  change (branches (Descent.unit (A := trees π) S t) k f hf c hc).map α =
    branches (Descent.unit (A := trees τ) S (atLabel (mapTrees e) t)) k f hg c hc
  rw [reassemble_branch, Raw.map_act]
  exact (reassemble_branch S (atLabel (mapTrees e) t) k f hg c hc).symm

theorem mapTrees_inverse (e : α ≫ τ = π ≫ σ) {S : Sieve X.unop}
    (hs : S ∈ SmoothOpenSite.topology X.unop) (t : Total π X I) (r : Chain.Weight I) :
    atLabel (mapTrees e) (inverse S hs t r) = inverse S hs (atLabel (mapTrees e) t) r := by
  let t' : Total τ X I := atLabel (mapTrees e) t
  change _ = inverse S hs t' r
  by_cases z : r = Cube.endpoint _ false
  · rw [z, inverse_zero, inverse_zero, mapTrees_reassemble]
  by_cases o : r = Cube.endpoint _ true
  · rw [o, inverse_one, inverse_one]
  simp only [inverse, z, o, ↓reduceDIte]
  rfl
end IndexedTree

end SquareKit.Cubical.SmoothModes
