import Mathlib.Algebra.Category.Semigrp.Basic
import SquareKit.Internal.RepresentableClassification
import Fork

/-! Small semigroup assignments vary over representable contexts. Only finite
separation imposes a covering list and an internal decision. -/

namespace Branch
open CategoryTheory SquareKit
variable {C : Type} [Category.{0} C] {A B : Cᵒᵖ ⥤ Type}
open SquareKit.RepresentableClassification
structure Target (X Γ : Cᵒᵖ ⥤ Type) where
  algebra : Γ.Elements ⥤ Semigrp.{0}
  assign : Functor.Elements.π Γ ⋙ X ⟶ algebra ⋙ forget Semigrp

def models (X : Cᵒᵖ ⥤ Type) : System.{0} C where
  Data := Target X
  restrict D σ := ⟨σ.mapElements ⋙ D.algebra, Functor.whiskerLeft σ.mapElements D.assign⟩
  restrict_id _ := rfl
  restrict_comp _ _ _ := rfl

theorem at_stage (X : Cᵒᵖ ⥤ Type) (u : Cᵒᵖ) :
    (models X).codes.obj u = Target X (representable.{0} u.unop) := rfl


theorem assign_move (X : Cᵒᵖ ⥤ Type) (u v : Cᵒᵖ) (g : u ⟶ v)
    (D : (models X).codes.obj u) (x : X.obj u) :
    D.algebra.map (representableGenericHom g.unop)
        (D.assign.app (representableGeneric u.unop) x) =
      ((models X).codes.map g D).assign.app (representableGeneric v.unop) (X.map g x) :=
  (D.assign.naturality_apply (representableGenericHom g.unop) x).symm

def freeTarget (X Γ : Cᵒᵖ ⥤ Type) : Target X Γ where
  algebra := {
    obj i := Semigrp.of (FreeSemigroup (X.obj i.obj))
    map g := Semigrp.ofHom (FreeSemigroup.map (X.map g.hom))
    map_id i := by
      apply Semigrp.hom_ext
      apply FreeSemigroup.hom_ext
      funext x
      change FreeSemigroup.of (X.map (𝟙 i.obj) x) = FreeSemigroup.of x
      rw [X.map_id]
      rfl
    map_comp f g := by
      apply Semigrp.hom_ext
      apply FreeSemigroup.hom_ext
      funext x
      exact congrArg FreeSemigroup.of (ConcreteCategory.congr_hom (X.map_comp f.hom g.hom) x)
  }
  assign := { app i := ↾FreeSemigroup.of, naturality := by intros; rfl }


open CategoryTheory SquareKit.RepresentableClassification FreeMagma Identities
variable {C : Type} [Category.{0} C] {X : Cᵒᵖ ⥤ Type} {w v : Cᵒᵖ}

abbrev Model (X : Cᵒᵖ ⥤ Type) (w : Cᵒᵖ) := (models X).codes.obj w

namespace Model
abbrev here (D : Model X w) := D.algebra.obj (representableGeneric w.unop)
abbrev later (D : Model X w) (i : w ⟶ v) : Model X v := (models X).codes.map i D
abbrev send (D : Model X w) (i : w ⟶ v) : D.here ⟶ (D.later i).here :=
  D.algebra.map (representableGenericHom i.unop)
abbrev val (D : Model X w) : X.obj w → D.here := D.assign.app (representableGeneric w.unop)
abbrev eval (D : Model X w) := lift D.val

theorem eval_move (D : Model X w) (i : w ⟶ v) (p : FreeMagma (X.obj w)) :
    D.send i (D.eval p) = (D.later i).eval (FreeMagma.map (X.map i) p) := by
  have h : (D.send i).hom.comp D.eval =
      (D.later i).eval.comp (FreeMagma.map (X.map i)) := by
    apply FreeMagma.hom_ext
    funext a
    exact assign_move X w v i D a
  exact DFunLike.congr_fun h p
end Model

def Holds (X : Cᵒᵖ ⥤ Type) (w : Cᵒᵖ) (p q : FreeMagma (X.obj w)) : Prop :=
  ∀ (v : Cᵒᵖ) (i : w ⟶ v) (D : Model X v),
    D.eval (FreeMagma.map (X.map i) p) = D.eval (FreeMagma.map (X.map i) q)

theorem criterion_at (p q : FreeMagma (X.obj w)) : Holds X w p q ↔ Valid p q := by
  have unit (t : FreeMagma (X.obj w)) : FreeMagma.map (X.map (𝟙 w)) t = t := by
    exact DFunLike.congr_fun (show FreeMagma.map (X.map (𝟙 w)) = MulHom.id _ by
      apply FreeMagma.hom_ext
      funext a
      simp) t
  constructor
  · intro h
    have e := h w (𝟙 w) (freeTarget X (representable w.unop))
    rw [unit, unit] at e
    exact (criterion p q).mpr e
  · intro h v i D
    have eq : (lift D.val).comp (FreeMagma.map (X.map i)) =
        lift (fun a => D.val (X.map i a)) := FreeMagma.hom_ext rfl
    exact (DFunLike.congr_fun eq p).trans
      ((h D.here (fun a => D.val (X.map i a))).trans (DFunLike.congr_fun eq q).symm)

end Branch

namespace Branch.Model
open CategoryTheory
variable {C : Type} [Category.{0} C] {X : Cᵒᵖ ⥤ Type} {w v : Cᵒᵖ}

def Apart (D : Model X w) (a b : D.here) :=
  ∀ (v : Cᵒᵖ) (i : w ⟶ v), D.send i a ≠ D.send i b

def Decides (D : Model X w) :=
  ∀ (v : Cᵒᵖ) (i : w ⟶ v) (x y : (D.later i).here),
    x = y ∨ (D.later i).Apart x y

def Lists (D : Model X w) :=
  ∃ xs : List D.here, ∀ (v : Cᵒᵖ) (i : w ⟶ v) (x : (D.later i).here),
    x ∈ xs.map (D.send i)

theorem reflects {D : Model X w} (h : D.Decides) (i : w ⟶ v) :
    Function.Injective (D.send i) := by
  intro x y e
  have a := h w (𝟙 w)
  unfold later at a
  rw [(models X).codes.map_id] at a
  exact (a x y).resolve_right fun ne => ne v i e

theorem transports {D : Model X w} (h : D.Decides) (l : D.Lists) (i : w ⟶ v) :
    Function.Bijective (D.send i) := by
  obtain ⟨xs, cov⟩ := l
  refine ⟨reflects h i, fun x => ?_⟩
  obtain ⟨y, _, e⟩ := List.mem_map.mp (cov v i x)
  exact ⟨y, e⟩

end Branch.Model
