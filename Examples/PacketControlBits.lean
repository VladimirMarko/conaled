import Examples.PacketControlCost
import Applications.Stack.FlowRelation

/-! Two one-bit representations support both primitives. Only one
determines the guard. -/
namespace SquareKit.FinalPacket.Origin.Plan
open FirstOrderCompiler LanguagePacket StackMachine FirstOrderRelations Relational
open OpenPacket (Env)
variable {Γ : Ctx} {s : List Ty}

def status : RelRep := ⟨Bool,Nat,fun b n => b = nonzero n⟩

def transfer : {a b : Ty} → Op a b → Val Bool a → Val Bool b
  | _, _, .succ, _ => true
  | _, _, .twice, x => x

theorem supports : Compatible status transfer denote := by
  intro a b p x y e
  cases p with
  | succ =>
    change Nat at y
    exact (show true = nonzero (y+1) by simp [nonzero])
  | twice =>
    change Bool at x
    change Nat at y
    change x = nonzero y at e
    change x = nonzero (2*y)
    rw [e]
    simp [nonzero]

theorem selected (p : Plan Source Γ) (ρ : Env Γ) (u : Val Bool (context Γ))
    (z : Stack Nat s) (w : Stack Bool s) (h : Related status (context Γ) u ρ)
    (k : Flow.Tails status s w z) :
    let actual := (p.dispatch s).execute transfer id (u,w)
    Related status (.prod .base .base) actual.1.1 (p.emit.machine s ρ z).1 ∧
      actual.2 = ⟨p.route ρ,[p.ran ρ],p.expense s ρ⟩ := by
  have eq := Flow.preserves status transfer denote id nonzero supports (fun _ _ e => e)
    (p.dispatch s) (x := (u,w)) (y := (ρ,z)) ⟨h,k⟩
  erw [dispatch_correct] at eq
  exact ⟨eq.1.1,eq.2⟩

def parity : RelRep := ⟨Bool,Nat,fun b n => b = decide (n%2 = 1)⟩

def modTwo : {a b : Ty} → Op a b → Val Bool a → Val Bool b
  | _, _, .succ, x => !x
  | _, _, .twice, _ => false

theorem parity_supports : Compatible parity modTwo denote := by
  intro a b p x y e
  cases p
  all_goals
    change Nat at y
    change Bool at x
    change x = decide (y%2 = 1) at e
  · change (!x) = decide ((y+1)%2 = 1)
    rw [e]
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  · change false = decide ((2*y)%2 = 1)
    simp

theorem impossible : ¬ ∃ g, Flow.Guards parity g nonzero := by
  erw [Flow.guard_exists]
  intro k
  exact Bool.false_ne_true (k false (0 : Nat) (2 : Nat) rfl rfl)

end SquareKit.FinalPacket.Origin.Plan
