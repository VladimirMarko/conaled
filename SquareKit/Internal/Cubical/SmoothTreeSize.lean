import SquareKit.Internal.Cubical.SmoothTreeChange
import Mathlib.Logic.Small.Basic

/-! Two different smallness statements. At a fixed parameter only
reachable labels matter. At a fixed output tree its shape already
determines which input labels may occur at each leaf. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite
universe u v
variable {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ}
open IndexedTree
variable {A W : Ordinary.{u}} {π : A ⟶ W}

abbrev SmallFibers (π : A ⟶ W) : Prop :=
  ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (w : Value W X I),
    Small.{v} {a : Value A X I // (π.app X).app I a = w}

namespace TreeSize
variable (π : A ⟶ W) (hπ : SmallFibers.{u,v} π) (w : Value W X I)
include hπ in
theorem reachable_small (Y : Siteᵒᵖ) (J : Cubeᵒᵖ) :
    Small.{v} {a : Value A Y J // Reachable π w a} := by
  let P := Σ (f : X ⟶ Y) (k : I ⟶ J), {a : Value A Y J // (π.app Y).app J a = move w f k}
  let forget : P → {a : Value A Y J // Reachable π w a} :=
    fun p => ⟨p.2.2.val, p.1, p.2.1, p.2.2.property⟩
  have : Small.{v} P := by
    have : ∀ f : X ⟶ Y, ∀ k : I ⟶ J, Small.{v} {a : Value A Y J // (π.app Y).app J a = move w f k} :=
      fun f k => hπ (move w f k)
    unfold P
    infer_instance
  apply small_of_surjective (f := forget)
  rintro ⟨a, f, k, h⟩
  exact ⟨⟨f, k, a, h⟩, rfl⟩

/-- Ambient constant presheaf for encoding only. No action on descent data is inferred. -/
def codes (hπ : SmallFibers.{u,v} π) (w : Value W X I) : Ordinary.{v} :=
  let := reachable_small π hπ w
  let P := Σ (Y : Siteᵒᵖ) (J : Cubeᵒᵖ), Shrink.{v} {a : Value A Y J // Reachable π w a}
  (Functor.const Siteᵒᵖ).obj ((Functor.const Cubeᵒᵖ).obj (Option P))

open Classical in
def encode (hπ : SmallFibers.{u,v} π) (w : Value W X I) {Y : Siteᵒᵖ} {J : Cubeᵒᵖ}
    (a : Value A Y J) : Value (codes π hπ w) Y J :=
  let := reachable_small π hπ w
  if h : Reachable π w a then some ⟨Y, J, equivShrink.{v} _ ⟨a, h⟩⟩ else none

theorem separate {Y : Siteᵒᵖ} {J : Cubeᵒᵖ} {a b : Value A Y J} (h : Reachable π w a)
    (e : encode π hπ w a = encode π hπ w b) : a = b := by
  let := reachable_small π hπ w
  by_cases hb : Reachable π w b
  · simp only [encode, h, hb, ↓reduceDIte] at e
    have e := Option.some.inj e
    simp only [Sigma.mk.injEq, heq_eq_eq,
      true_and] at e
    exact congrArg Subtype.val ((equivShrink.{v} {a : Value A Y J // Reachable π w a}).injective e)
  · simp [encode, h, hb] at e
end TreeSize

open TreeSize in
theorem SmallFibers.trees (hπ : SmallFibers.{u,v} π) : SmallFibers.{u,v} (baseMap π) := by
  intro X I w
  let code : {t : Total π X I // t.base = w} → Raw (codes π hπ w) X I :=
    fun t => t.val.tree.relabel (encode π hπ w)
  have inj : Function.Injective code := by
    rintro ⟨t, ht⟩ ⟨s, hs⟩ e
    apply Subtype.ext
    refine Total.ext (ht.trans hs.symm) ?_
    exact relabel_injective_at (encode π hπ w) (fun h _ => separate π hπ w h) t.good
      (𝟙 X) (𝟙 I) (ht.trans (move_id w).symm) (show Good π t.base s.tree by rw [ht, ← hs]; exact s.good) e
  exact small_of_injective inj

variable {A B W V : Ordinary.{u}} {π : A ⟶ W} {τ : B ⟶ V}
  {σ : W ⟶ V} {α : A ⟶ B} {w : Value W X I} {a : Raw A X I}

abbrev Raw.Preimage (α : A ⟶ B) (b : Raw B X I) := {a : Raw A X I // a.map α = b}

theorem Raw.small_preimage (hα : SmallFibers.{u,v} α) (b : Raw B X I) :
    Small.{v} (Raw.Preimage α b) := by
  induction b with
  | @leaf X I b =>
    have := hα b
    apply small_of_surjective (f := fun a : {a : Value A X I // atLabel α a = b} =>
      (⟨leaf a.val, congrArg leaf a.property⟩ : Raw.Preimage α (.leaf b)))
    rintro ⟨a, e⟩
    cases a with
    | leaf a => exact ⟨⟨a, leaf.inj e⟩, rfl⟩
    | _ => cases e
  | @linv X I S hs b r h0 h1 ih =>
    apply small_of_surjective (f := fun t : Raw.Preimage α b =>
      (⟨linv S hs t.val r h0 h1, congrArg (fun a => linv S hs a r h0 h1) t.property⟩ :
        Raw.Preimage α (.linv S hs b r h0 h1)))
    rintro ⟨a, e⟩
    cases a with
    | linv T ht a s z o =>
      obtain ⟨rfl, h, rfl⟩ := linv.inj e
      exact ⟨⟨a, h⟩, rfl⟩
    | _ => cases e
  | @patch X I S hs p ih =>
    let P := ∀ (J : Cubeᵒᵖ) (k : I ⟶ J) (Y Z : Siteᵒᵖ) (f : X ⟶ Y)
      (hf : PLift (S f.unop)) (c : Chain J Y Z) (hc : PLift c.Valid), Raw.Preimage α (p k f hf.down c hc.down)
    have : Small.{v} P := by unfold P; infer_instance
    let pack : P → Raw.Preimage α (.patch S hs p) := fun t =>
      ⟨patch S hs (fun {J} k {Y Z} f hf c hc => (t J k Y Z f ⟨hf⟩ c ⟨hc⟩).val), by
        apply congrArg (patch S hs)
        funext J k Y Z f hf c hc
        exact (t J k Y Z f ⟨hf⟩ c ⟨hc⟩).property⟩
    apply small_of_surjective (f := pack)
    rintro ⟨a, e⟩
    cases a with
    | patch T ht q =>
      obtain ⟨rfl, eq⟩ := patch.inj e
      have h := eq_of_heq eq
      exact ⟨fun J k Y Z f hf c hc => ⟨q k f hf.down c hc.down,
        congrArg (fun t : PatchBranches (Raw B) T I => t k f hf.down c hc.down) h⟩, rfl⟩
    | _ => cases e
  | @hcomp X I φ h b t ih it =>
    let P := Raw.Preimage α b × (∀ (J : Cubeᵒᵖ) (k : I ⟶ J) (hk : PLift (Face.Full (Face.substitute k.unop φ)))
      (Y : Siteᵒᵖ) (f : X ⟶ Y) (r : Chain.Weight J), Raw.Preimage α (t k hk.down f r))
    have : Small.{v} P := by unfold P; infer_instance
    let pack : P → Raw.Preimage α (.hcomp φ h b t) := fun p =>
      ⟨hcomp φ h p.1.val (fun {J} k hk {Y} f r => (p.2 J k ⟨hk⟩ Y f r).val), by
        apply congrArg₂ (hcomp φ h) p.1.property
        funext J k hk Y f r
        exact (p.2 J k ⟨hk⟩ Y f r).property⟩
    apply small_of_surjective (f := pack)
    rintro ⟨a, e⟩
    cases a with
    | hcomp ψ hψ a s =>
      obtain ⟨rfl, ec, et⟩ := hcomp.inj e
      have ht := eq_of_heq et
      exact ⟨⟨⟨a, ec⟩, fun J k hk Y f r => ⟨s k hk.down f r,
        congrArg (fun t : TubeBranches (Raw B) X (I := I) ψ => t k hk.down f r) ht⟩⟩, rfl⟩
    | _ => cases e

theorem SmallFibers.mapTrees {α : A ⟶ B} (e : α ≫ τ = π ≫ σ)
    (hα : SmallFibers.{u,v} α) (hσ : SmallFibers.{u,v} σ) :
    SmallFibers.{u,v} (mapTrees e) := by
  intro X I t
  let P := {w : Value W X I // atLabel σ w = t.base}
  have : Small.{v} P := hσ _
  have := Raw.small_preimage hα t.tree
  let code : {s : Total π X I // atLabel (IndexedTree.mapTrees e) s = t} → P × Raw.Preimage α t.tree :=
    fun s => ⟨⟨s.val.base, congrArg Total.base s.property⟩, ⟨s.val.tree, congrArg Total.tree s.property⟩⟩
  apply small_of_injective (f := code)
  intro a b h
  exact Subtype.ext (Total.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h))

end SquareKit.Cubical.SmoothModes
