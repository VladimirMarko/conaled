import SquareKit.Internal.Cubical.SmoothCodeScope
import SquareKit.Internal.Cubical.SmoothOpenCode

/-! An ordinary Flat match with a Code motive. The new ordinary endpoint
is replaced by the box of the fresh crisp variable in the branch type. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Flat.Source
universe u v
variable {α : Type v} {V : Names.{v}} {Γ : Context α V}
namespace CodeElim
open CodeTerm
def enter (V : Names.{v}) (α : Type v) :
    Sub α α (More V .ordinary) (More V .crisp) where
  types := Ty.var
  terms
    | _, .old y => .var (.old y)
    | _, .fresh => .weaken (.box (.var .fresh))

def enterTyped (Γ : Context α V) (b : Ty α) :
    (enter V α).Typed (extend Γ .ordinary b.flat) (extend Γ .crisp b) := by
  intro i x
  erw [Ty.unit]
  cases x with
  | old y => exact HasType.var (Γ := extend Γ .crisp b) (.old y)
  | fresh => exact .weaken (.box (HasType.var (Γ := extend Γ .crisp b) .fresh))

structure Body {I : Type v} (b : Ty α) (P : I → Boundary (extend Γ .crisp b)) where
  motive : Boundary (extend Γ .ordinary b.flat)
  branch : CodeTerm (extend Γ .crisp b) I
  typed : Boundary.Same (branch.boundary P)
    (motive.subst (enterTyped Γ b))

abbrev Elim {I : Type v} (P : I → Boundary Γ) (b : Ty α) :=
  Body b (fun i => (P i).wk .crisp b)

variable {I : Type v} {P : I → Boundary Γ} {b : Ty α} (T : Elim P b)
variable {β : Type v} {W : Names.{v}} {Δ : Context β W}
    {τ : Sub α β V W} (g : τ.Typed Γ Δ) {M : Type v} {Q : M → Boundary Δ}
    (l : Assignment P Q g)

theorem enter_wk {i : Zone} (x : Raw α V i) :
    (x.subst (wk .ordinary)).subst (enter V α) = x.subst (wk .crisp) := by
  rw [Raw.paste]
  rfl

theorem enter_lift {i : Zone} (x : Raw α (More V .ordinary) i) (τ : Sub α β V W) :
    (x.subst (enter V α)).subst (τ.lift .crisp) =
      (x.subst (τ.lift .ordinary)).subst (enter W β) := by
  rw [Raw.paste, Raw.paste]
  apply congrArg (fun s => x.subst s)
  apply Sub.ext
  · exact funext fun _ => (Ty.unit _).symm
  · intro k z
    cases z with
    | old w => exact (enter_wk _).symm
    | fresh => rfl

theorem branch_type (motive : Boundary (extend Γ .ordinary b.flat)) :
    (motive.subst (enterTyped Γ b)).subst (g.lift .crisp b) =
      (motive.subst (g.lift .ordinary b.flat)).subst (enterTyped Δ (b.subst τ.types)) := by
  apply Boundary.ext
  · exact (congrArg (Ty.subst τ.types) (Ty.unit _)).trans (Ty.unit _).symm
  · exact enter_lift _ _
  · exact enter_lift _ _

variable {U : I → Boundary (extend Γ .crisp b)}
    {Z : M → Boundary (extend Δ .crisp (b.subst τ.types))}
    (B : Body b U) (r : Assignment U Z (g.lift .crisp b))

def Body.replace : Body (b.subst τ.types) Z where
  motive := B.motive.subst (g.lift .ordinary b.flat)
  branch := B.branch.subst r
  typed := by
    erw [← branch_type g B.motive]
    exact (CodeTerm.typed r B.branch).trans (B.typed.subst (g.lift .crisp b))

def Elim.subst : Elim Q (b.subst τ.types) :=
  Body.replace g T (l.lift .crisp b)

end CodeElim
end SquareKit.Cubical.SmoothModes.Crisp.Syntax
