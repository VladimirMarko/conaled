import SquareKit.Internal.Cubical.SmoothOrdinaryTerm
import SquareKit.Internal.Cubical.SmoothCodeScope

/-! Weakening and instantiation of ordinary Code and Path expressions.
A replacement under a binder can itself mention the fresh variable. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm
open Flat.Source (Zone)
universe v
variable {α β : Type v} {V W : Names.{v}} {Γ : Context α V} {Δ : Context β W}
    {σ : Sub α β V W} {h : σ.Typed Γ Δ} {I J : Kind → Type v} {s : Kind}
    (j : Zone) (b : Ty α) {P : Declarations Γ I} {Q : Declarations Δ J}

def Term.wk {s : Kind} : Term Γ I s → Term (extend Γ j b) I s
  | .var i => .var i
  | .refl k t => .refl k (t.wk j b)
  | .encode p => .encode (wk p)
  | .decode c => .decode (wk c)

abbrev weaken (P : Declarations Γ I) : Declarations (extend Γ j b) I :=
  fun k i => (P k i).wk j b

theorem Term.wk_boundary (P : Declarations Γ I) (t : Term Γ I s) :
    (t.wk j b).boundary (weaken j b P) = (t.boundary P).wk j b := by
  induction t with
  | var | refl => rfl
  | encode _ ih | decode _ ih => exact ih

def Assignment.lift (f : Assignment P Q h) :
    Assignment (weaken j b P) (weaken j (b.subst σ.types) Q) (h.lift j b) where
  value k i := (f.value k i).wk j (b.subst σ.types)
  typed k i := by
    unfold weaken
    rw [Term.wk_boundary, Boundary.lift_wk]
    exact (f.typed k i).wk _ _

theorem Term.lift_wk (f : Assignment P Q h) (m : Term Γ I s) :
    (m.wk j b).subst (f.lift j b) = (m.subst f).wk j (b.subst σ.types) := by
  induction m with
  | var => rfl
  | refl => exact refl_eq _ _ rfl (Raw.lift_wk _ _ _)
  | encode _ ih => exact congrArg encode ih
  | decode _ ih => exact congrArg decode ih

variable {j b} {z : Raw α V j} (t : HasType Γ z b)
    {U : Declarations (extend Γ j b) I} {Z : Declarations (extend Δ j (b.subst σ.types)) J}

abbrev atPoint (U : Declarations (extend Γ j b) I) : Declarations Γ I :=
  fun k i => (U k i).subst t.plug

def Assignment.plug (U : Declarations (extend Γ j b) I) :
    Assignment U (atPoint t U) t.plug where
  value _ := .var
  typed _ _ := .refl _

def Assignment.instantiate (h : σ.Typed Γ Δ) (r : Assignment U Z (h.lift j b)) :
    Assignment (atPoint t U) (atPoint (t.subst h) Z) h where
  value k i := (r.value k i).subst (Assignment.plug (t.subst h) Z)
  typed k i := by
    unfold atPoint
    rw [← CodeTerm.boundary_plug t (U k i) h]
    exact (Term.typed (Assignment.plug (t.subst h) Z) _).trans
      ((r.typed k i).subst (t.subst h).plug)

theorem Term.lift_plug (h : σ.Typed Γ Δ) (r : Assignment U Z (h.lift j b))
    (m : Term (extend Γ j b) I s) :
    (m.subst r).subst (Assignment.plug (t.subst h) Z) =
      (m.subst (Assignment.plug t U)).subst (r.instantiate t h) := by
  induction m with
  | var => rfl
  | @refl _ a _ _ =>
    exact refl_eq _ _ ((Ty.unit _).trans (congrArg (Ty.subst σ.types) a.unit.symm))
      (Raw.lift_plug _ _ _)
  | encode _ ih => exact congrArg encode ih
  | decode _ ih => exact congrArg decode ih

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm
