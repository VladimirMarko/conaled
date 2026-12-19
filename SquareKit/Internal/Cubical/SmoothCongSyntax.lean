import SquareKit.Internal.Cubical.SmoothMapWord

/-! Path arguments at moving endpoints. A crisp argument denotes a
path. An ordinary argument denotes Flat of the path type. Both endpoints
are crisp expressions even for an ordinary variable. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong
open CategoryTheory
universe u v w
variable {C D E : Type v} [Category.{w} C] [Category.{w} D] [Category.{w} E]

abbrev Slots (C : Type v) := C → Zone → Type u
structure Ends (Γ : C → Variables.{u}) (I : Slots.{u} C) where
  point : ∀ {A i}, I A i → Bool → Term Γ A .crisp .atom

inductive Arg (Γ : C → Variables.{u}) (I : Slots.{u} C) : C → Zone → Type (max u v w) where
  | var {A i} : I A i → Arg Γ I A i
  | refl {A} : Term Γ A .crisp .atom → Arg Γ I A .crisp
  | box {A} : Arg Γ I A .crisp → Arg Γ I A .ordinary
  | map {A B i} : (A ⟶ B) → Arg Γ I A i → Arg Γ I B i

variable {Γ : C → Variables.{u}} {Δ : D → Variables.{u}} {Θ : E → Variables.{u}}
    {I : Slots.{u} C} {J : Slots.{u} D} {L : Slots.{u} E}
    {A : C} {i : Zone} {F : C ⥤ D} {G : D ⥤ E}
    {P : Ends Γ I} {Q : Ends Δ J} {R : Ends Θ L}
    {r : Assignment Γ Δ F} {s : Assignment Δ Θ G}

def Arg.endAt (P : Ends Γ I) {A i} : Arg Γ I A i → Bool → Term Γ A .crisp .atom
  | .var x, j => P.point x j
  | .refl x, _ => x
  | .box t, j => t.endAt P j
  | .map f t, j => (t.endAt P j).apply f

structure Sub (P : Ends Γ I) (Q : Ends Δ J) (r : Assignment Γ Δ F) where
  image : ∀ {A i}, I A i → Arg Δ J (F.obj A) i
  typed : ∀ {A i} (x : I A i) j, (image x).endAt Q j = (P.point x j).subst r

variable (a : Sub P Q r) (b : Sub Q R s)

def Arg.subst (a : Sub P Q r) {A i} : Arg Γ I A i → Arg Δ J (F.obj A) i
  | .var x => a.image x
  | .refl x => .refl (x.subst r)
  | .box t => .box (t.subst a)
  | .map f t => .map (F.map f) (t.subst a)

theorem Arg.endAt_subst (t : Arg Γ I A i) (j : Bool) :
    (t.subst a).endAt Q j = (t.endAt P j).subst r := by
  induction t <;> simp only [subst, endAt, a.typed, Term.subst, *]

def Sub.paste : Sub P R (Mapped.paste r s) where
  image x := (a.image x).subst b
  typed x j := by rw [Arg.endAt_subst, a.typed, Term.comp]

def Sub.identity (P : Ends Γ I) : Sub P P (Mapped.identity Γ) where
  image := .var
  typed x j := (Term.unit (P.point x j)).symm

theorem Arg.unit (P : Ends Γ I) (t : Arg Γ I A i) : t.subst (Sub.identity P) = t := by
  induction t <;> simp [subst, Term.unit, *]
  rfl

theorem Arg.paste (t : Arg Γ I A i) : (t.subst a).subst b = t.subst (a.paste b) := by
  induction t <;> simp [subst, Sub.paste, Term.comp, *]

end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong
