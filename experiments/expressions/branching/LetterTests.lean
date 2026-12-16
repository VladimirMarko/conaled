import ConeModels
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-! Turn a local finite witness into a test on representatives and conversely. -/

namespace Branch
open CategoryTheory Cut.Fork

structure Site where
  point : Stage

instance : Preorder Site where
  le w v := Later v.point w.point
  le_refl _ := .inr rfl
  le_trans _ _ _ h k := k.elim Or.inl (fun e => e.symm ▸ h)

abbrev World := Siteᵒᵖ

def letters : World ⥤ Type where
  obj w := {a : Letter // view w.unop.point a = a}
  map {w v} _ := ↾fun a => ⟨view v.unop.point a.val, by
    simp [view]⟩
  map_id w := by
    ext a : 3
    apply Subtype.ext
    exact a.property
  map_comp {w v u} f g := by
    ext a : 3
    apply Subtype.ext
    exact (stable_view (show Later v.unop.point u.unop.point from leOfHom g.unop)
      (x := view v.unop.point a.val) (y := a.val) (by simp [view])).symm


open CategoryTheory Cut.Fork

def showAt (w : World) (x : Letter) : letters.obj w :=
  ⟨view w.unop.point x, by simp [view]⟩

theorem move {w v : World} (i : w ⟶ v) (x : Letter) :
    letters.map i (showAt w x) = showAt v x :=
  Subtype.ext (stable_view (show Later w.unop.point v.unop.point from leOfHom i.unop)
    (x := view w.unop.point x) (y := x) (by simp [view]))

abbrev bits : World ⥤ Type := (Functor.const World).obj Bool

def localTest (w : World) (f : Letter → Bool) (h : Respects w.unop.point f) :
    (letters.functorHom bits).obj w where
  app _ _ := ↾fun x => f x.val
  naturality {v u} g i := by
    ext a : 3
    exact h u.unop.point (leOfHom (i ≫ g).unop) (view u.unop.point a.val) a.val (by simp [view])

theorem distinguishes (w : World) (a b : letters.obj w)
    (ne : ∀ (v : World) (i : w ⟶ v), letters.map i a ≠ letters.map i b) :
    ∃ f : (letters.functorHom bits).obj w, ∀ (v : World) (i : w ⟶ v),
      f.app v i (letters.map i a) ≠ f.app v i (letters.map i b) := by
  obtain ⟨f, h, d⟩ := observed w.unop.point a.val b.val
    (fun v hv e => ne (Opposite.op ⟨v⟩) (homOfLE hv).op (Subtype.ext e))
  refine ⟨localTest w f h, fun v i e => d ?_⟩
  have transport (x : Letter) : f x = f (view v.unop.point x) :=
    h _ (leOfHom i.unop) _ _ (by simp [view])
  exact (transport a.val).trans (e.trans (transport b.val).symm)

open CategoryTheory SquareKit.RepresentableClassification FreeMagma Cut.Fork

def Counter {C : Type} [Category.{0} C] (X : Cᵒᵖ ⥤ Type) (w : Cᵒᵖ)
    (p q : FreeMagma (X.obj w)) : Prop :=
  ∃ D : Model X w, D.Lists ∧ D.Decides ∧ D.Apart (D.eval p) (D.eval q)

abbrev tree (w : World) := FreeMagma.map (showAt w)

def fixed {B : Type} [Semigroup B] {w : World} (f : Letter → B)
    (h : Respects w.unop.point f) : Model letters w where
  algebra := (Functor.const _).obj (Semigrp.of B)
  assign := {
    app _ := ↾fun a => f a.val
    naturality {x y} g := by
      ext a : 3
      exact h y.obj.unop.point (leOfHom y.val.down) (view y.obj.unop.point a.val)
        a.val (by simp [view]) }

theorem respects {w : World} (D : Model letters w) (d : D.Decides) :
    Respects w.unop.point (D.val ∘ showAt w) := by
  intro v hv a b e
  let i : w ⟶ Opposite.op (Site.mk v) := (homOfLE hv).op
  apply Model.reflects d i
  have aux (x : Letter) :
      D.send i (D.val (showAt w x)) = (D.later i).val (showAt _ x) :=
    (assign_move letters _ _ i D _).trans (congrArg (D.later i).val (move i x))
  exact (aux a).trans ((congrArg (D.later i).val (Subtype.ext e)).trans (aux b).symm)


open Cut Cut.Fork FreeMagma FactorModel CategoryTheory
def Detect (w : Stage) (p q : FreeMagma Letter) :=
  ∃ (A : Type) (_ : Semigroup A) (_ : DecidableEq A) (xs : List A), (∀ a, a ∈ xs) ∧
    ∃ u : Letter → A, Respects w u ∧ lift u p ≠ lift u q

theorem distinguish_lists {A : Type} [DecidableEq A] (s t : List A) (ne : s ≠ t) :
    ∃ f : A → Bool, s.map f ≠ t.map f := by
  apply observe_lists _ _ s t ne
  · intro a b h
    exact ⟨fun y => decide (a = y), by simp [h]⟩
  · intro a b s t h
    by_cases e : a = b
    · exact .inr (fun k => h (congrArg₂ List.cons e k))
    · exact .inl e

theorem word_map {A B : Type} (u : A → B) (p : FreeMagma A) :
    word (FreeMagma.map u p) = (word p).map u := by
  induction p using FreeMagma.recOnMul with
  | ih1 x => rfl
  | ih2 p q hp hq => rw [map_mul, word_fork, word_fork, hp, hq, List.map_append]

theorem detect_iff (w : Stage) (p q : FreeMagma Letter) :
    Detect w p q ↔ ∃ f : Letter → Bool, Respects w f ∧ (word p).map f ≠ (word q).map f := by
  constructor
  · rintro ⟨A, m, d, _, _, u, hu, h⟩
    have ne : (word p).map u ≠ (word q).map u := by
      intro e
      rw [← word_map, ← word_map] at e
      have val := (Identities.criterion _ _).mpr (spell_injective e)
      have ee := val A id
      have same (x : FreeMagma Letter) : lift id (FreeMagma.map u x) = lift u x :=
        DFunLike.congr_fun (show (lift (id : A → A)).comp (FreeMagma.map u) = lift u from
          FreeMagma.hom_ext rfl) x
      exact h ((same _).symm.trans (ee.trans (same _)))
    obtain ⟨f, hf⟩ := distinguish_lists _ _ ne
    refine ⟨f ∘ u, fun v hv a b e => congrArg f (hu v hv a b e), ?_⟩
    simpa only [List.map_map] using hf
  · rintro ⟨f, hf, ne⟩
    let s := window ((word p).map f)
    refine ⟨Cell s, inferInstance, inferInstance, states s, cover s, input s ∘ f,
      fun v hv a b e => congrArg (input s) (hf v hv a b e), ?_⟩
    rw [color, color]
    exact fun e => ne (FactorModel.reflect s ((mem_factors _ _).mpr (List.infix_refl _)) e)

theorem eval_tree (w : World) (D : Model letters w) (p : FreeMagma Letter) :
    D.eval (tree w p) = lift (D.val ∘ showAt w) p :=
  DFunLike.congr_fun (show D.eval.comp (tree w) = lift (D.val ∘ showAt w) from
    FreeMagma.hom_ext rfl) p

theorem local_iff (w : World) (p q : FreeMagma Letter) :
    Branch.Counter letters w (tree w p) (tree w q) ↔ Detect w.unop.point p q := by
  constructor
  · rintro ⟨D, ⟨xs, h⟩, d, ne⟩
    classical
    refine ⟨D.here, inferInstance, inferInstance, xs, ?_, D.val ∘ showAt w, respects D d, ?_⟩
    · intro a
      obtain ⟨b, hb, e⟩ := List.mem_map.mp (h w (𝟙 w) (D.send (𝟙 w) a))
      exact Model.reflects d _ e ▸ hb
    · rw [← eval_tree, ← eval_tree]
      exact fun e => ne w (𝟙 w) (congrArg (D.send (𝟙 w)) e)
  · rintro ⟨B, m, d, xs, cover, f, hf, ne⟩
    refine ⟨fixed f hf, ⟨xs, fun v i b => List.mem_map.mpr ⟨b, cover b, rfl⟩⟩, ?_, ?_⟩
    · intro v i a b
      by_cases h : (a : B) = b
      · exact .inl h
      · exact .inr fun _ _ => h
    · unfold Model.Apart
      rw [eval_tree, eval_tree]
      have e : (fixed f hf).val ∘ showAt w = f := by
        funext x
        exact hf _ (.inr rfl) (view w.unop.point x) x (by simp [view])
      rw [e]
      exact fun _ _ => ne

end Branch
