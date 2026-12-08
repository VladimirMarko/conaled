import SquareKit.ExecutableRealization
import SquareKit.RelationalCategory
import SquareKit.RelationComposition

/-! Executable observations of complete relational squares. The selected value
is an implementation function; recovery retains the original quantified relation
and both horizontal maps. Recovery is mathematical, not runtime extraction. -/
namespace SquareKit.RelationalRealization
open Relational ExecutableRealization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

abbrev Top (A B : RelRep.{u}) := Realization (@RelSquare.impl A B)

def retain {A B : RelRep.{u}} (f : RelSquare A B) : Top A B :=
  ⟨Erased.mk f, f.impl, by simp⟩

/-- Supply a runtime map and an erased semantic map once, at the primitive boundary. -/
def ofMaps {A B : RelRep.{u}} (impl : A.R → B.R) (spec : Erased (A.S → B.S))
    (preserves : ∀ {r s}, A.Rel r s → B.Rel (impl r) (spec.out s)) : Top A B :=
  ⟨Erased.mk ⟨impl, spec.out, preserves⟩, impl, by simp⟩

@[simp] theorem recover_retain {A B : RelRep.{u}} (f : RelSquare A B) :
    (retain f).recover = f := Erased.out_mk _

@[simp] theorem retain_recover {A B : RelRep.{u}} (f : Top A B) :
    retain f.recover = f := by
  apply Realization.ext
  · simp [retain, Realization.recover]
  · exact f.correct.symm

theorem preserves {A B : RelRep.{u}} (f : Top A B) {r : A.R} {s : A.S}
    (h : A.Rel r s) : B.Rel (f.value r) (f.recover.spec s) := by
  rw [f.correct]
  exact f.recover.preserves h

@[macro_inline] def identity (A : RelRep.{u}) : Top A A :=
  ⟨Erased.mk (Relational.identity A), id, by simp; rfl⟩

@[macro_inline] def horizontal {A B C : RelRep.{u}}
    (g : Top B C) (f : Top A B) : Top A C where
  model := Erased.mk (Relational.compose g.recover f.recover)
  value := fun x => g.value (f.value x)
  correct := by simp only [Erased.out_mk]; rw [g.correct, f.correct]; rfl

@[simp] theorem recover_horizontal {A B C : RelRep.{u}} (g : Top B C) (f : Top A B) :
    (horizontal g f).recover = Relational.compose g.recover f.recover := Erased.out_mk _

theorem horizontal_identity {A B : RelRep.{u}} (f : Top A B) :
    horizontal f (identity A) = f := by
  apply Realization.ext
  · simpa [horizontal, identity, Realization.recover] using
      Relational.compose_identity f.recover
  · rfl

theorem identity_horizontal {A B : RelRep.{u}} (f : Top A B) :
    horizontal (identity B) f = f := by
  apply Realization.ext
  · simpa [horizontal, identity, Realization.recover] using
      Relational.identity_compose f.recover
  · rfl

theorem horizontal_assoc {A B C D : RelRep.{u}} (h : Top C D) (g : Top B C) (f : Top A B) :
    horizontal h (horizontal g f) = horizontal (horizontal h g) f := by
  apply Realization.ext
  · simpa [horizontal, Realization.recover] using
      Relational.compose_assoc h.recover g.recover f.recover
  · rfl

/-- Existential pasting needs pointwise agreement on the shared horizontal edge.
The lower implementation is only mathematical data for this observation. -/
@[macro_inline] def vertical {A B : RelRep.{u}} {S T : Type u}
    (P : A.S → S → Prop) (Q : B.S → T → Prop) (f : Top A B)
    (g : Erased (RelSquare ⟨A.S, S, P⟩ ⟨B.S, T, Q⟩))
    (middle : ∀ s, f.recover.spec s = g.out.impl s) :
    Top (existential A.Rel P) (existential B.Rel Q) where
  model := Erased.mk (existentialSquare f.recover g.out middle)
  value := f.value
  correct := by simpa only [Erased.out_mk, existentialSquare, Realization.recover] using f.correct

@[simp] theorem recover_vertical {A B : RelRep.{u}} {S T : Type u}
    (P : A.S → S → Prop) (Q : B.S → T → Prop) (f : Top A B)
    (g : Erased (RelSquare ⟨A.S, S, P⟩ ⟨B.S, T, Q⟩))
    (middle : ∀ s, f.recover.spec s = g.out.impl s) :
    (vertical P Q f g middle).recover = existentialSquare f.recover g.out middle :=
  Erased.out_mk _

/-- Reassociation changes the relation predicates by the existing logical
equivalence; after that transport, the *whole* recovered squares agree. -/
theorem vertical_assoc {A B : RelRep.{u}} {S T U V : Type u}
    (P : A.S → S → Prop) (Q : B.S → T → Prop)
    (P' : S → U → Prop) (Q' : T → V → Prop)
    (f : Top A B)
    (g : Erased (RelSquare ⟨A.S, S, P⟩ ⟨B.S, T, Q⟩))
    (h : Erased (RelSquare ⟨S, U, P'⟩ ⟨T, V, Q'⟩))
    (fg : ∀ s, f.recover.spec s = g.out.impl s)
    (gh : ∀ s, g.out.spec s = h.out.impl s) :
    transportRelations ((vertical P' Q' (vertical P Q f g fg) h
      (by simpa [vertical, Realization.recover, existentialSquare] using gh)).recover)
      (CompRel A.Rel (CompRel P P')) (CompRel B.Rel (CompRel Q Q'))
      (compRel_assoc A.Rel P P') (compRel_assoc B.Rel Q Q') =
    (vertical (CompRel P P') (CompRel Q Q') f
      (Erased.mk (existentialSquare g.out h.out gh))
      (by simpa [existentialSquare] using fg)).recover := by
  simpa only [vertical, Realization.recover, Erased.out_mk] using
    existential_reassociate f.recover g.out h.out fg gh

theorem interchange {A B C : RelRep.{u}} {S T U : Type u}
    (P : A.S → S → Prop) (Q : B.S → T → Prop) (R : C.S → U → Prop)
    (f : Top A B) (g : Top B C)
    (f' : Erased (RelSquare ⟨A.S, S, P⟩ ⟨B.S, T, Q⟩))
    (g' : Erased (RelSquare ⟨B.S, T, Q⟩ ⟨C.S, U, R⟩))
    (hf : ∀ s, f.recover.spec s = f'.out.impl s)
    (hg : ∀ s, g.recover.spec s = g'.out.impl s) :
    horizontal (vertical Q R g g' hg) (vertical P Q f f' hf) =
    vertical P R (horizontal g f) (Erased.mk (Relational.compose g'.out f'.out))
      (by intro s; simp only [recover_horizontal, Erased.out_mk, Relational.compose, Function.comp_apply]
          rw [hg, hf]) := by
  apply Realization.ext
  · simp only [horizontal, vertical, Realization.recover, Erased.out_mk]
    exact RelSquare.ext (fun _ => rfl) (fun _ => rfl)
  · rfl

theorem compRel_eq_right (A : RelRep.{u}) (r : A.R) (s : A.S) :
    CompRel A.Rel Eq r s ↔ A.Rel r s := by
  constructor
  · rintro ⟨t, h, rfl⟩
    exact h
  · intro h
    exact ⟨s, h, rfl⟩

def verticalUnit {S T : Type u} (f : S → T) :
    RelSquare ⟨S, S, Eq⟩ ⟨T, T, Eq⟩ :=
  ⟨f, f, congrArg f⟩

/-- The right identity relation is isomorphic by predicate equivalence, rather
than definitionally identical to the existential relation. -/
theorem vertical_identity {A B : RelRep.{u}} (f : Top A B) :
    transportRelations
      (vertical Eq Eq f (Erased.mk (verticalUnit f.recover.spec))
        (by intro s; simp [verticalUnit])).recover
      A.Rel B.Rel (compRel_eq_right A) (compRel_eq_right B) = f.recover := by
  simp only [vertical, Realization.recover, Erased.out_mk]
  exact RelSquare.ext (fun _ => rfl) (fun _ => rfl)

theorem compRel_eq_left (A : RelRep.{u}) (r : A.R) (s : A.S) :
    CompRel Eq A.Rel r s ↔ A.Rel r s := by
  constructor
  · rintro ⟨t, rfl, h⟩
    exact h
  · intro h
    exact ⟨r, rfl, h⟩

@[macro_inline] def unitAbove {A B : RelRep.{u}} (f : Top A B) :
    Top ⟨A.R, A.R, Eq⟩ ⟨B.R, B.R, Eq⟩ where
  model := Erased.mk (verticalUnit f.recover.impl)
  value := f.value
  correct := by simpa [verticalUnit, Realization.recover] using f.correct

theorem identity_vertical {A B : RelRep.{u}} (f : Top A B) :
    transportRelations
      (vertical A.Rel B.Rel (unitAbove f) f.model
        (by intro r; simp [unitAbove, verticalUnit, Realization.recover])).recover
      A.Rel B.Rel (compRel_eq_left A) (compRel_eq_left B) = f.recover := by
  simp only [vertical, unitAbove, Realization.recover, Erased.out_mk]
  exact RelSquare.ext (fun _ => rfl) (fun _ => rfl)

@[macro_inline] def pair {X A B : RelRep.{u}} (f : Top X A) (g : Top X B) :
    Top X (product A B) where
  model := Erased.mk (Relational.pair f.recover g.recover)
  value x := (f.value x, g.value x)
  correct := by simp only [Erased.out_mk]; rw [f.correct, g.correct]; rfl

@[macro_inline] def curry {X A B : RelRep.{u}} (f : Top (product X A) B) :
    Top X (exponential A B) where
  model := Erased.mk (Relational.curry f.recover)
  value x a := f.value (x, a)
  correct := by simp only [Erased.out_mk]; rw [f.correct]; rfl

@[macro_inline] def evaluation (A B : RelRep.{u}) :
    Top (product (exponential A B) A) B :=
  ⟨Erased.mk (Relational.evaluation A B), fun p => p.1 p.2, by simp; rfl⟩

@[simp] theorem recover_pair {X A B : RelRep.{u}} (f : Top X A) (g : Top X B) :
    (pair f g).recover = Relational.pair f.recover g.recover := Erased.out_mk _

@[simp] theorem recover_curry {X A B : RelRep.{u}} (f : Top (product X A) B) :
    (curry f).recover = Relational.curry f.recover := Erased.out_mk _

/-- Indexed comparison presentation. The full square occurs only in the type. -/
structure Indexed {A B : RelRep.{u}} (f : RelSquare A B) where
  value : A.R → B.R
  correct : value = f.impl

@[macro_inline] def Indexed.horizontal {A B C : RelRep.{u}}
    {g : RelSquare B C} {f : RelSquare A B} (rg : Indexed g) (rf : Indexed f) :
    Indexed (Relational.compose g f) :=
  ⟨fun x => rg.value (rf.value x), by rw [rg.correct, rf.correct]; rfl⟩

@[macro_inline] def Indexed.toTop {A B : RelRep.{u}} {f : RelSquare A B}
    (r : Indexed f) : Top A B := ⟨Erased.mk f, r.value, by simpa using r.correct⟩

noncomputable def toIndexed {A B : RelRep.{u}} (r : Top A B) : Indexed r.recover :=
  ⟨r.value, r.correct⟩

theorem indexed_roundtrip {A B : RelRep.{u}} (r : Top A B) :
    (toIndexed r).toTop = r := by
  apply Realization.ext
  · simp [toIndexed, Indexed.toTop, Realization.recover]
  · rfl

@[macro_inline] def Indexed.vertical {A B : RelRep.{u}} {S T : Type u}
    (P : A.S → S → Prop) (Q : B.S → T → Prop) {f : RelSquare A B}
    (g : RelSquare ⟨A.S, S, P⟩ ⟨B.S, T, Q⟩)
    (middle : ∀ s, f.spec s = g.impl s) (r : Indexed f) :
    Indexed (existentialSquare f g middle) := ⟨r.value, r.correct⟩

theorem Indexed.toTop_vertical {A B : RelRep.{u}} {S T : Type u}
    (P : A.S → S → Prop) (Q : B.S → T → Prop) {f : RelSquare A B}
    (g : RelSquare ⟨A.S, S, P⟩ ⟨B.S, T, Q⟩)
    (middle : ∀ s, f.spec s = g.impl s) (r : Indexed f) :
    (Indexed.vertical P Q g middle r).toTop =
    RelationalRealization.vertical P Q r.toTop (Erased.mk g)
      (by simpa [Indexed.toTop, Realization.recover] using middle) := by
  apply Realization.ext
  · simp [Indexed.vertical, Indexed.toTop, RelationalRealization.vertical, Realization.recover]
  · rfl

theorem recover_indexed {A B : RelRep.{u}} {f : RelSquare A B} (r : Indexed f) :
    r.toTop.recover = f := Erased.out_mk _

theorem Indexed.toTop_horizontal {A B C : RelRep.{u}}
    {g : RelSquare B C} {f : RelSquare A B} (rg : Indexed g) (rf : Indexed f) :
    (Indexed.horizontal rg rf).toTop = RelationalRealization.horizontal rg.toTop rf.toTop := by
  apply Realization.ext
  · simp [Indexed.toTop, RelationalRealization.horizontal, Realization.recover]
  · rfl

/-- The selected witness's representation observation factors through the runtime
map. Its semantic component is deliberately not an output of this observer. -/
theorem witness_observation {A B : RelRep.{u}} (f : Top A B) (w : (witness A).R) :
    ((witnessSquare f.recover).impl w).val.1 = f.value w.val.1 :=
  congrFun f.correct.symm _

/-- Erase an already selected witness while retaining it for logical recovery. -/
def retainWitness {A : RelRep.{u}} (w : (witness A).R) :
    Realization (fun w : (witness A).R => w.val.1) :=
  ⟨Erased.mk w, w.val.1, by simp⟩

/-- Selected witnesses compose under their representation observation. The
erased model still retains the particular semantic input and output. -/
def mapWitness {A B : RelRep.{u}} (f : Top A B)
    (w : Realization (fun w : (witness A).R => w.val.1)) :
    Realization (fun w : (witness B).R => w.val.1) where
  model := Erased.mk ((witnessSquare f.recover).impl w.recover)
  value := f.value w.value
  correct := by
    simp only [Erased.out_mk]
    rw [f.correct, w.correct]
    rfl

@[simp] theorem recover_mapWitness {A B : RelRep.{u}} (f : Top A B)
    (w : Realization (fun w : (witness A).R => w.val.1)) :
    (mapWitness f w).recover = (witnessSquare f.recover).impl w.recover := Erased.out_mk _

theorem mapWitness_horizontal {A B C : RelRep.{u}} (g : Top B C) (f : Top A B)
    (w : Realization (fun w : (witness A).R => w.val.1)) :
    mapWitness (horizontal g f) w = mapWitness g (mapWitness f w) := by
  apply Realization.ext
  · simp only [mapWitness, horizontal, Realization.recover, Erased.out_mk]
    rw [RelationalCategory.witness_compose]
    rfl
  · rfl

theorem mapWitness_identity {A : RelRep.{u}}
    (w : Realization (fun w : (witness A).R => w.val.1)) :
    mapWitness (identity A) w = w := by
  apply Realization.ext
  · simp [mapWitness, identity, Realization.recover, witnessSquare, Relational.identity]
  · rfl

end SquareKit.RelationalRealization
