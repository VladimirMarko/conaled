import Examples.FinalPacketComparison
import Examples.FinalPacketLate

namespace SquareKit.FinalPacket
open FirstOrderCompiler LanguagePacket
open OpenPacket (Index Env)
open PacketInteraction

variable {Γ : Ctx}

/-- Reuse exact target equality for an interpreter added after the freeze. -/
theorem journal_of_quotation {p q : Code Γ} (h : p.run quotation = q.run quotation) :
    p.run Late.journal = q.run Late.journal :=
  congrArg (fun t : Code Γ => t.run Late.journal) (Code.quote_reflects h)

theorem staged_once (p : Code One) :
    Late.staged p = p.subst (Term.Sub.comp OpenPacket.Variant.bump OpenPacket.Binder.doubleInput) :=
  p.subst_comp _ _

example : Late.read ((Late.nested .extra Late.free).subst
    (Term.Sub.comp OpenPacket.Variant.bump OpenPacket.Binder.doubleInput)) 3 =
    ([8,16], (8,9)) := by
  rw [← staged_once]
  exact Late.captures.2.1

def Cancels (x : Index Γ) (A : Algebra) : Prop :=
  A.bind x (A.host (.var .here)) = A.host x

/-- A mathematical inhabitant of the underlying host type. The test
uses classical decidability and has no general evaluation procedure. -/
noncomputable def inspect (x : Index Γ) : Raw Γ := by
  classical
  exact fun A => if Cancels x A then A.host x else A.extra x

theorem inspect_disagrees (x : Index Γ) (ρ : Env Γ) :
    eval denote (inspect x quotation) ρ ≠ fields (inspect x evaluate ρ) := by
  have yes : Cancels x evaluate := rfl
  have no : ¬ Cancels x quotation := by
    intro eq
    change Term.letE x (quotation.host (.var .here)) =
      Term.letE (.prim .succ x) (.pair (.var .here) (.var .here)) at eq
    cases eq
  unfold inspect
  rw [ite_eq_left yes, ite_eq_right no]
  intro bad
  exact Nat.succ_ne_self _ (congrArg Prod.snd bad)

theorem not_uniform (x : Index Γ) (ρ : Env Γ) : ¬ Uniform (inspect x) :=
  fun h => inspect_disagrees x ρ (Code.correct ⟨inspect x, h⟩ ρ)

def flag (b : Bool) : Algebra where
  Carrier _ := Bool
  host _ := false
  extra _ := false
  bind _ _ := b

theorem missing_bind (x : Index Γ) :
    (∀ {Ξ} (y : Index Ξ), (flag true).host y = (flag false).host y) ∧
    (∀ {Ξ} (y : Index Ξ), (flag true).extra y = (flag false).extra y) ∧
    (Code.retained x).run (flag true) ≠ (Code.retained x).run (flag false) :=
  ⟨fun _ => rfl, fun _ => rfl, fun e => Bool.false_ne_true e.symm⟩

def isVar : Index Γ → Bool
  | .var _ => true
  | _ => false

def variableLeaf : Algebra where
  Carrier _ := Bool
  host := isVar
  extra := isVar
  bind _ b := b

def replaceOne : Term.Sub Op Two Two :=
  Term.Sub.pair (Term.Sub.pair Term.Sub.terminal (.var .here)) (.prim .succ (.var .here))

theorem no_result_action :
    ¬ ∃ f : Bool → Bool, ∀ p : Code Two,
      f (p.run variableLeaf) = (p.subst replaceOne).run variableLeaf := by
  rintro ⟨f, h⟩
  have a : f true = false := h (.host (.var .here))
  have b : f true = true := h (.host (.var (.there .here)))
  exact Bool.false_ne_true (a.symm.trans b)

/-- Keep the packet binder. Inline the administrative let of the extra
selection only when its argument is not a variable, as in the earlier trial. -/
def selective : Algebra := {certified with extra := OpenPacket.Variant.inlineNonvar}

def selectiveMeaning : Hom selective evaluate where
  map p := p.meaning
  host _ := rfl
  extra x := OpenPacket.Variant.inline_meaning x
  bind _ _ := rfl

theorem selective_agrees (p : Code Γ) : (p.run selective).meaning = p.run evaluate :=
  p.uniform selectiveMeaning

open OpenPacket.Variant (bump)

/-- Running the interpreter after substitution removes a let.
Substituting in its previous output retains the let. -/
theorem selective_fails :
    let p := Code.extra (.var .here : Index One)
    Term.subst bump (p.run selective).target ≠ ((p.subst bump).run selective).target := by
  dsimp only
  intro h
  exact OpenPacket.Variant.inline_fails (OpenPacket.Program.eq_of_target_eq h)

end SquareKit.FinalPacket
