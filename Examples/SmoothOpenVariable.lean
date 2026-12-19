import SquareKit.Internal.Cubical.SmoothCodeValuation
import Examples.SmoothTypedZones

/-! Keep the free variable when the first endpoint is boxed. Plug
code-refl only after substituting the second endpoint as well. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothOpenVariable
open CategoryTheory SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax CodeTerm SmoothOpenCode
  IndexedTree Points StageFilling
abbrev initial : Unit → Boundary start := fun _ => .ofTerms left right
abbrev midway : Unit → Boundary middle := fun _ => (initial ()).subst firstTyped
abbrev final : Empty → Boundary finish := fun i => nomatch i

def keep : Assignment initial midway firstTyped where
  value i := .var i
  typed _ := .refl _

def close : Assignment midway final secondTyped where
  value _ := .refl (boxed diagonal)
  typed _ := .refl _

abbrev free : CodeTerm start Unit := .var ()
theorem same : (free.subst keep).subst close = free.subst (keep.paste close) :=
  CodeTerm.paste keep close free

universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} (R : Reflexivity N)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : Unit → (K ⟶ F.codes)) (η : Env F ρ D finish)
abbrev empty (N : PathCode F) (X : Ordinary.{u+1}) : Maps N X Empty := fun i => nomatch i

theorem whole :
    let z := eval ρ D η R (empty N X) ((free.subst keep).subst close)
    z = eval ρ D η R (empty N X) (free.subst (keep.paste close)) ∧
      z ≫ N.code.outerCode.display = twoSteps F ρ D η ∧
      z ≫ N.code.outerCode.front =
        ρ ≫ StageFilling.delta ((diagonal.eval F ρ D η).val.app here) ≫ N.reflName := by
  intro z
  obtain ⟨o, _, _, t⟩ := term_at_diagonal F ρ D η N R
  exact ⟨congrArg (eval ρ D η R (empty N X)) same, o, t⟩

end Examples.SmoothOpenVariable

namespace Examples.SmoothOpenVariable
open CategoryTheory SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax CodeTerm SmoothOpenCode
  IndexedTree Points StageFilling
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} (R : Reflexivity N)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : Unit → (K ⟶ F.codes)) (η : Env F ρ D finish)

theorem typed_close :
    Valid ρ _ (Sub.act F ρ D η secondTyped) midway (close.act ρ D η R (empty N X)) :=
  close.valid ρ D η R _ (fun i => nomatch i)

theorem action :
    keep.act ρ _ (Sub.act F ρ D η secondTyped) R (close.act ρ D η R (empty N X)) =
      (keep.paste close).act ρ D η R (empty N X) ∧
    Valid ρ _ (Sub.act F ρ D η (firstTyped.paste secondTyped)) initial
      ((keep.paste close).act ρ D η R (empty N X)) :=
  ⟨Assignment.act_paste keep close ρ R D η _, (keep.paste close).valid ρ D η R _ (fun i => nomatch i)⟩

theorem converted :
    ∃ f : Assignment midway final secondTyped,
      f.value () = .refl (pivot.box.counit.box.weaken.subst secondTyped) ∧
      f.act ρ D η R (empty N X) = close.act ρ D η R (empty N X) := by
  have c := ((Conv.beta pivot).box.weaken).subst secondTyped
  refine ⟨⟨fun _ => .refl (pivot.box.counit.box.weaken.subst secondTyped),
    fun _ => .congr c c⟩, rfl, ?_⟩
  funext i
  exact R.term_conv ρ D η _ _ c

open SmoothTypedZones
variable (Γ : Zones.{u+1}) (A : Unit → (Γ.points ⟶ F.codes)) (γ : Env F Γ.base A middle)
abbrev m := left.subst firstTyped
abbrev n := right.subst firstTyped

theorem generic :
    let Δ := withTerm Γ F A N γ m n
    let σ := SmoothTypedZones.forget Γ F A N γ m n
    let ζ := prior Γ F A γ Δ σ
    let w : Maps N Δ.total Unit := fun _ => unpack Γ F A N γ m n
    Valid Δ.base _ ζ midway w ∧
      eval Δ.base _ ζ R w (free.subst keep) ≫ N.code.outerCode.front =
        variableAt Γ F A N γ m n := by
  exact ⟨fun _ => unpack_over Γ F A N γ m n, unpack_front Γ F A N γ m n⟩
end Examples.SmoothOpenVariable
