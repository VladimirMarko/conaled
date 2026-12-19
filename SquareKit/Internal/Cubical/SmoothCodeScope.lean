import SquareKit.Internal.Cubical.SmoothCodeTerm
import SquareKit.Internal.Cubical.SmoothCrispScope

/-! Lift assignments of Code variables under either kind of binder.
Instantiating the fresh variable commutes with the lifted assignment. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
open Flat.Source (Zone)
universe v
variable {α β : Type v} {V W : Names.{v}} {Γ : Context α V} {Δ : Context β W}
    {σ : Sub α β V W} {h : σ.Typed Γ Δ} {i : Zone} (j : Zone) (b : Ty α)
    {x y : Raw α V i} {a : Ty α} {m : HasType Γ x a} {n : HasType Γ y a}

theorem Conv.at_type {d : Ty α} (c : Conv m n) (e : a = d)
    (p : HasType Γ x d) (q : HasType Γ y d) : Conv p q := by
  subst d
  rw [Subsingleton.elim p m, Subsingleton.elim q n]
  exact c

theorem Conv.wk (c : Conv m n) : Conv (m.wk j b) (n.wk j b) := by
  have t : (Syntax.wk (α := α) (V := V) j).Typed Γ (extend Γ j b) := by
    intro k x
    erw [Ty.unit]
    exact HasType.var (Γ := extend Γ j b) (.old x)
  exact (c.subst t).at_type (Ty.unit _) _ _

def Boundary.wk (c : Boundary Γ) : Boundary (extend Γ j b) :=
  .ofTerms (c.left.wk j b) (c.right.wk j b)
variable {c d : Boundary Γ}
theorem Boundary.Same.wk (z : Same c d) : Same (c.wk j b) (d.wk j b) := by
  cases z with
  | congr l r => exact .congr (l.wk j b) (r.wk j b)

theorem Boundary.lift_wk (c : Boundary Γ) (h : σ.Typed Γ Δ) :
    (c.wk j b).subst (h.lift j b) = (c.subst h).wk j (b.subst σ.types) :=
  Boundary.ext _ _ rfl (Raw.lift_wk _ _ _) (Raw.lift_wk _ _ _)

variable {I J : Type v} {P : I → Boundary Γ} {Q : J → Boundary Δ}
namespace CodeTerm
def wk : CodeTerm Γ I → CodeTerm (extend Γ j b) I
  | .var i => .var i
  | .refl t => .refl (t.wk j b)

theorem wk_boundary (P : I → Boundary Γ) (t : CodeTerm Γ I) :
    (t.wk j b).boundary (fun i => (P i).wk j b) = (t.boundary P).wk j b := by
  cases t <;> rfl

def Assignment.lift (f : Assignment P Q h) :
    Assignment (fun i => (P i).wk j b) (fun i => (Q i).wk j (b.subst σ.types)) (h.lift j b) where
  value i := (f.value i).wk j (b.subst σ.types)
  typed i := by
    rw [wk_boundary, Boundary.lift_wk]
    exact (f.typed i).wk _ _

variable {j b}
def Assignment.plug {z : Raw α V j} (t : HasType Γ z b)
    (P : I → Boundary (extend Γ j b)) :
    Assignment P (fun i => (P i).subst t.plug) t.plug where
  value := .var
  typed _ := .refl _

theorem boundary_plug {z : Raw α V j} (t : HasType Γ z b)
    (c : Boundary (extend Γ j b)) (h : σ.Typed Γ Δ) :
    (c.subst (h.lift j b)).subst (t.subst h).plug = (c.subst t.plug).subst h :=
  Boundary.ext _ _ ((Ty.unit _).trans (congrArg (Ty.subst σ.types) c.ty.unit.symm))
    (Raw.lift_plug _ _ _) (Raw.lift_plug _ _ _)

theorem lift_wk (f : Assignment P Q h) (j : Zone) (b : Ty α) (m : CodeTerm Γ I) :
    (m.wk j b).subst (f.lift j b) = (m.subst f).wk j (b.subst σ.types) := by
  cases m with
  | var => rfl
  | refl => exact refl_eq _ _ rfl (Raw.lift_wk _ _ _)

theorem wk_plug {z : Raw α V j} (t : HasType Γ z b) (P : I → Boundary Γ) (m : CodeTerm Γ I) :
    (m.wk j b).subst (Assignment.plug t (fun i => (P i).wk j b)) = m := by
  cases m with
  | var => rfl
  | refl => exact refl_eq _ _ (Ty.unit _) (Raw.wk_plug _ _)

theorem lift_plug {z : Raw α V j} (t : HasType Γ z b) (f : Assignment P Q h)
    (m : CodeTerm (extend Γ j b) I) :
    (m.subst (f.lift j b)).subst (Assignment.plug (t.subst h) (fun i => (Q i).wk j _)) =
      (m.subst (Assignment.plug t (fun i => (P i).wk j _))).subst f := by
  cases m with
  | var i => exact wk_plug (t.subst h) Q (f.value i)
  | @refl a x m =>
    exact refl_eq _ _ ((Ty.unit _).trans (congrArg (Ty.subst σ.types) a.unit.symm))
      (Raw.lift_plug _ _ _)

end CodeTerm
end SquareKit.Cubical.SmoothModes.Crisp.Syntax
