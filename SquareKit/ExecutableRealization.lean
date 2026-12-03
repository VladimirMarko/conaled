import Squares
import Init.Data.Erased

/-! Selected observations retain a complete erased mathematical model.
Recovery is logical; inhabitants are not certificates of compiler success.
Arrow roles are relative to the chosen observation. -/
namespace SquareKit.ExecutableRealization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v

/-- An executable value certified against an observation of an erased model. -/
structure Realization {M : Type u} {V : Type v} (observe : M → V) where
  model : Erased M
  value : V
  correct : value = observe model.out

noncomputable def Realization.recover {M : Type u} {V : Type v} {o : M → V}
    (r : Realization o) : M := r.model.out

theorem Realization.ext {M : Type u} {V : Type v} {o : M → V}
    {r s : Realization o} (hm : r.model.out = s.model.out)
    (hv : r.value = s.value) : r = s := by
  cases r; cases s
  cases Erased.out_inj hm
  cases hv
  rfl

open Squares
abbrev Top (A B : Rep.{u}) := Realization (@Square.impl A B)

/-- No computability assertion is made about converting arbitrary input squares. -/
def retain {A B : Rep.{u}} (f : Square A B) : Top A B where
  model := Erased.mk f
  value := f.impl
  correct := by simp

@[simp] theorem recover_retain {A B : Rep.{u}} (f : Square A B) :
    (retain f).recover = f := Erased.out_mk f

@[simp] theorem retain_recover {A B : Rep.{u}} (r : Top A B) :
    retain r.recover = r := by
  apply Realization.ext
  · simp [retain, Realization.recover]
  · exact r.correct.symm

def identity (A : Rep.{u}) : Top A A := retain (Squares.identity A)

def horizontal {A B C : Rep.{u}} (g : Top B C) (f : Top A B) : Top A C where
  model := Erased.mk (Squares.compose g.model.out f.model.out)
  value := fun x => g.value (f.value x)
  correct := by
    simp only [Erased.out_mk]
    rw [g.correct, f.correct]
    rfl

/-- The second square is needed only mathematically, including its top edge. -/
def vertical {A B : Rep.{u}} {AS BS : Type u}
    (da : A.S → AS) (db : B.S → BS) (f : Top A B)
    (g : Erased (Square (Rep.mk A.S AS da) (Rep.mk B.S BS db)))
    (middle : ∀ x, f.model.out.spec x = g.out.impl x) :
    Top (A.after da) (B.after db) where
  model := Erased.mk (Squares.vertical da db f.model.out g.out middle)
  value := f.value
  correct := by simpa only [Erased.out_mk, Squares.vertical] using f.correct

@[simp] theorem recover_horizontal {A B C : Rep.{u}} (g : Top B C) (f : Top A B) :
    (horizontal g f).recover = Squares.compose g.recover f.recover := Erased.out_mk _

@[simp] theorem recover_vertical {A B : Rep.{u}} {AS BS : Type u}
    (da : A.S → AS) (db : B.S → BS) (f : Top A B)
    (g : Erased (Square (Rep.mk A.S AS da) (Rep.mk B.S BS db)))
    (middle : ∀ x, f.model.out.spec x = g.out.impl x) :
    (vertical da db f g middle).recover =
      Squares.vertical da db f.recover g.out middle := Erased.out_mk _

theorem horizontal_identity {A B : Rep.{u}} (f : Top A B) :
    horizontal f (identity A) = f := by
  apply Realization.ext
  · simpa [Realization.recover, horizontal, identity, retain] using
      Squares.compose_identity f.model.out
  · rfl

theorem identity_horizontal {A B : Rep.{u}} (f : Top A B) :
    horizontal (identity B) f = f := by
  apply Realization.ext
  · simpa [horizontal, identity, retain] using Squares.identity_compose f.model.out
  · rfl

theorem horizontal_assoc {A B C D : Rep.{u}} (h : Top C D) (g : Top B C) (f : Top A B) :
    horizontal h (horizontal g f) = horizontal (horizontal h g) f := by
  apply Realization.ext
  · simp only [horizontal, Erased.out_mk]
    exact Squares.compose_assoc _ _ _
  · rfl

/-- A vertical identity over an arbitrary horizontal arrow. -/
def verticalUnit {X Y : Type u} (a : X → Y) :
    Square (Rep.mk X X id) (Rep.mk Y Y id) := ⟨a, a, fun _ => rfl⟩

theorem vertical_identity {A B : Rep.{u}} (f : Top A B) :
    vertical id id f (Erased.mk (verticalUnit f.model.out.spec))
      (by intro x; simp [verticalUnit]) = f := by
  apply Realization.ext
  · simp only [vertical, Erased.out_mk]
    apply Square.ext <;> intro x <;> rfl
  · rfl

/-- The identity above a square retains that square's selected executable edge. -/
def unitAbove {A B : Rep.{u}} (f : Top A B) :
    Top (Rep.mk A.R A.R id) (Rep.mk B.R B.R id) where
  model := Erased.mk (verticalUnit f.model.out.impl)
  value := f.value
  correct := by simpa [verticalUnit] using f.correct

theorem identity_vertical {A B : Rep.{u}} (f : Top A B) :
    vertical (A := Rep.mk A.R A.R id) (B := Rep.mk B.R B.R id)
      A.decode B.decode (unitAbove f) f.model
      (by intro x; simp [unitAbove, verticalUnit]) = f := by
  apply Realization.ext
  · simp only [vertical, unitAbove, Erased.out_mk]
    apply Square.ext <;> intro x <;> rfl
  · rfl

/-- Two stages of vertical pasting agree with pasting the lower stages first. -/
theorem vertical_assoc {A B : Rep.{u}} {AS BS AT BT : Type u}
    (da : A.S → AS) (db : B.S → BS) (ea : AS → AT) (eb : BS → BT)
    (f : Top A B)
    (g : Erased (Square (Rep.mk A.S AS da) (Rep.mk B.S BS db)))
    (h : Erased (Square (Rep.mk AS AT ea) (Rep.mk BS BT eb)))
    (fg : ∀ x, f.model.out.spec x = g.out.impl x)
    (gh : ∀ x, g.out.spec x = h.out.impl x) :
    vertical (A := A.after da) (B := B.after db) (AS := AT) (BS := BT) ea eb (vertical da db f g fg) h
      (by simpa only [vertical, Erased.out_mk, Squares.vertical, Rep.after] using gh) =
    vertical (ea ∘ da) (eb ∘ db) f
      (Erased.mk (Squares.vertical (A := Rep.mk A.S AS da) (B := Rep.mk B.S BS db) (AS := AT) (BS := BT) ea eb g.out h.out gh))
      (by simpa only [Erased.out_mk, Squares.vertical] using fg) := by
  apply Realization.ext
  · simp only [vertical, Erased.out_mk]
    apply Square.ext <;> intro x <;> rfl
  · rfl

/-- Interchange observes both full mathematical squares and selected functions. -/
theorem interchange {A B C : Rep.{u}} {AS BS CS : Type u}
    (da : A.S → AS) (db : B.S → BS) (dc : C.S → CS)
    (f : Top A B) (g : Top B C)
    (f' : Erased (Square (Rep.mk A.S AS da) (Rep.mk B.S BS db)))
    (g' : Erased (Square (Rep.mk B.S BS db) (Rep.mk C.S CS dc)))
    (hf : ∀ x, f.model.out.spec x = f'.out.impl x)
    (hg : ∀ x, g.model.out.spec x = g'.out.impl x) :
    horizontal (vertical db dc g g' hg) (vertical da db f f' hf) =
    vertical da dc (horizontal g f) (Erased.mk (Squares.compose g'.out f'.out))
      (by intro x; simp only [horizontal, Erased.out_mk, Squares.compose]; rw [hg, hf]) := by
  apply Realization.ext
  · simp only [horizontal, vertical, Erased.out_mk]
    apply Square.ext <;> intro x <;> rfl
  · rfl

/-- Specification-indexed comparison: the same entire square is the index. -/
structure Indexed {A B : Rep.{u}} (s : Square A B) where
  value : A.R → B.R
  correct : value = s.impl

def Indexed.horizontal {A B C : Rep.{u}} {g : Square B C} {f : Square A B}
    (rg : Indexed g) (rf : Indexed f) : Indexed (Squares.compose g f) where
  value := fun x => rg.value (rf.value x)
  correct := by rw [rg.correct, rf.correct]; rfl

@[macro_inline] def Indexed.vertical {A B : Rep.{u}} {AS BS : Type u}
    (da : A.S → AS) (db : B.S → BS) {f : Square A B}
    (g : Square (Rep.mk A.S AS da) (Rep.mk B.S BS db))
    (middle : ∀ x, f.spec x = g.impl x) (r : Indexed f) :
    Indexed (Squares.vertical da db f g middle) :=
  ⟨r.value, r.correct⟩

def Indexed.toTop {A B : Rep.{u}} {s : Square A B} (r : Indexed s) : Top A B where
  model := Erased.mk s
  value := r.value
  correct := by simpa using r.correct

theorem Indexed.toTop_horizontal {A B C : Rep.{u}} {g : Square B C} {f : Square A B}
    (rg : Indexed g) (rf : Indexed f) :
    (Indexed.horizontal rg rf).toTop = SquareKit.ExecutableRealization.horizontal rg.toTop rf.toTop := by
  apply Realization.ext
  · simp [Indexed.toTop, SquareKit.ExecutableRealization.horizontal]
  · rfl

theorem Indexed.toTop_vertical {A B : Rep.{u}} {AS BS : Type u}
    (da : A.S → AS) (db : B.S → BS) {f : Square A B}
    (g : Square (Rep.mk A.S AS da) (Rep.mk B.S BS db))
    (middle : ∀ x, f.spec x = g.impl x) (r : Indexed f) :
    (Indexed.vertical da db g middle r).toTop =
    SquareKit.ExecutableRealization.vertical da db r.toTop (Erased.mk g)
      (by simpa [Indexed.toTop] using middle) := by
  apply Realization.ext
  · simp [Indexed.toTop, SquareKit.ExecutableRealization.vertical]
  · rfl

noncomputable def Top.toIndexed {A B : Rep.{u}} (r : Top A B) : Indexed r.recover :=
  ⟨r.value, r.correct⟩

theorem indexed_roundtrip {A B : Rep.{u}} (r : Top A B) : r.toIndexed.toTop = r := by
  apply Realization.ext
  · simp [Top.toIndexed, Indexed.toTop, Realization.recover]
  · rfl
/-- Staging only changes when the same indexed construction is exposed. -/
@[macro_inline] def Indexed.stagedHorizontal {A B C : Rep.{u}}
    {g : Square B C} {f : Square A B} (rg : Indexed g) (rf : Indexed f) :
    Indexed (Squares.compose g f) :=
  ⟨fun x => rg.value (rf.value x), by rw [rg.correct, rf.correct]; rfl⟩

theorem Indexed.stagedHorizontal_eq {A B C : Rep.{u}}
    {g : Square B C} {f : Square A B} (rg : Indexed g) (rf : Indexed f) :
    Indexed.stagedHorizontal rg rf = Indexed.horizontal rg rf := rfl

/-- Expose irrelevant decoding parameters before compiler relevance checking. -/
@[macro_inline] def stagedVertical {A B : Rep.{u}} {AS BS : Type u}
    (da : A.S → AS) (db : B.S → BS) (f : Top A B)
    (g : Erased (Square (Rep.mk A.S AS da) (Rep.mk B.S BS db)))
    (middle : ∀ x, f.model.out.spec x = g.out.impl x) :
    Top (A.after da) (B.after db) where
  model := Erased.mk (Squares.vertical da db f.model.out g.out middle)
  value := f.value
  correct := by simpa only [Erased.out_mk, Squares.vertical] using f.correct

theorem stagedVertical_eq {A B : Rep.{u}} {AS BS : Type u}
    (da : A.S → AS) (db : B.S → BS) (f : Top A B)
    (g : Erased (Square (Rep.mk A.S AS da) (Rep.mk B.S BS db)))
    (middle : ∀ x, f.model.out.spec x = g.out.impl x) :
    stagedVertical da db f g middle = vertical da db f g middle := rfl
/-- Identity with potentially noncomputable representation decoding. -/
@[macro_inline] def stagedIdentity (A : Rep.{u}) : Top A A where
  model := Erased.mk (Squares.identity A)
  value := id
  correct := by simp only [Erased.out_mk]; rfl

theorem stagedIdentity_eq (A : Rep.{u}) : stagedIdentity A = identity A := rfl

/-- Horizontal composition with representation parameters staged away. -/
@[macro_inline] def stagedHorizontal {A B C : Rep.{u}} (g : Top B C) (f : Top A B) : Top A C where
  model := Erased.mk (Squares.compose g.model.out f.model.out)
  value := fun x => g.value (f.value x)
  correct := by simp only [Erased.out_mk]; rw [g.correct, f.correct]; rfl

theorem stagedHorizontal_eq {A B C : Rep.{u}} (g : Top B C) (f : Top A B) :
    stagedHorizontal g f = horizontal g f := rfl
end SquareKit.ExecutableRealization
