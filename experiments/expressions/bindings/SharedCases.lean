import Examples.SlotLibrary.Demand
import Changes
import Examples.SlotLibrary.Necessary
import Examples.SlotLibrary.Splice

namespace SharedCases
open SquareKit.Author Schedule AuthorText SquareKit.DependentTheoryMaps

abbrev Term := Expr user_lang Bool
abbrev classifyHere := classify user_lang user_status user_wants (W := Bool)
abbrev traceOf := requirements user_lang user_wants Bool false
abbrev assign (σ : Bool → Term) := statuses user_lang user_status user_wants σ

example : classifyHere user_forbidden = .malformed ∧ classifyHere user_source = .ordinary ∧
    classifyHere (.var true) = .value := by decide

def realize : Status → Term
  | .malformed => user_forbidden
  | .ordinary => user_source
  | .value => .var true

theorem all_classes (s : Bool → Status) : assign (realize ∘ s) = s := by
  funext x
  change classifyHere (realize (s x)) = _
  cases s x <;> rfl

theorem visible_here (l : DemandsOn Bool) (e : Entry Bool Nat) :
    e ∈ schedule l ↔ ∃ σ : Bool → Term, check (schedule l) (assign σ) = some e := by
  rw [visible]
  simp only [shared]
  exact ⟨fun ⟨s, h⟩ => ⟨realize ∘ s, by rw [all_classes]; exact h⟩,
    fun ⟨σ, h⟩ => ⟨_, h⟩⟩

def repeated := user_bind Bool user_body (.var false)
def both := user_diff Bool user_source repeated

example : traceOf both = [(false, false), (true, true), (false, false), (false, true)] := by decide
example : schedule (traceOf both) = [(0, false, false), (1, true, true), (3, false, true)] := by decide

example : check (schedule (traceOf both)) (assign user_accept) = some (3, false, true) ∧
    check (schedule (traceOf both)) (assign user_reject) = some (1, true, true) := by decide

example (σ : Bool → Term) :
    ¬Permits user_lang user_rules Bool false (Expr.subst σ user_forbidden) := by
  intro h
  have src := ((accepted user_lang user_status user_wants σ false user_forbidden).mp h).1
  have p := (reflection user_lang user_status user_wants Bool false user_forbidden).mpr src
  exact Bool.noConfusion (show false = true from user_no.symm.trans p)

abbrev edited (σ : Bool → Term) :=
  splice user_lang user_wants σ (assign user_reject) (schedule (traceOf both))

def sharedValue : Bool → Term :=
  user_select (user_diff Bool user_source (.var false)) (.var true)

def unchanged : Bool → Term := fun x => .var x

theorem valid_start : Permits user_lang user_rules Bool false both :=
  admitted user_lang user_status user_wants Bool false both rfl

theorem before_and_after :
    check (schedule (traceOf both)) (assign sharedValue) = none ∧
    check (schedule (traceOf both)) (assign unchanged) = none ∧
    edited sharedValue = some (0, 1, true, true) ∧
    edited unchanged = some (1, 0, true, true) := by decide

example : Permits user_lang user_rules Bool false (Expr.subst sharedValue both) ∧
    Permits user_lang user_rules Bool false (Expr.subst unchanged both) :=
  ⟨(accepted _ _ _ sharedValue false both).mpr ⟨valid_start, before_and_after.1⟩,
    (accepted _ _ _ unchanged false both).mpr ⟨valid_start, before_and_after.2.1⟩⟩

def left : DemandsOn Bool := [(false, true), (false, false)]
def right : DemandsOn Bool := [(false, true), (false, true)]

example : schedule left = schedule right := by decide
example : first (reject (assign user_reject)) left.tail = none ∧
    first (reject (assign user_reject)) right.tail = some (0, false, true) := by decide

/-- Mark every root as a value and remove value requirements. -/
def unrestricted (t : Term) := classify user_lang (fun _ => true) (fun _ _ => false) t

theorem no_restrictions {V : Type} (t : Expr user_lang V) (b : Bool) :
    fitsTest user_lang (fun _ => true) (fun _ _ => false) V b t = true := by
  induction t generalizing b with
  | var => rfl
  | app s xs ih => simp [fitsTest, ih]

example (σ : Bool → Term) :
    schedule [(false, true)] ≠ schedule [] ∧
    check (schedule [(false, true)]) (unrestricted ∘ σ) =
      check (schedule []) (unrestricted ∘ σ) := by
  refine ⟨by decide, ?_⟩
  rw [shared, shared, head]
  simp only [reject, Function.comp_apply, unrestricted, classify_eq, no_restrictions]
  rfl

theorem exact_tests (l a : DemandsOn Bool) :
    (∀ σ : Bool → Term, check (schedule l) (assign σ) = check (schedule a) (assign σ)) ↔
    ∀ x t, possible user_lang user_status user_wants Bool t →
      first (onlyAt x t) l = first (onlyAt x t) a :=
  probes _ _ _ false _ _

example (l : DemandsOn Bool) (σ : Bool → Term) :
    (demand (schedule l) (assign σ)).map Prod.snd = conflict user_lang user_status user_wants Bool Bool σ l := by
  rw [demand_eq]
  exact matches_conflict _ _ _ _ _

example (σ τ : Bool → Term) :
    Permits user_lang user_rules Bool false (Expr.subst τ (Expr.subst σ both)) ↔
    Permits user_lang user_rules Bool false both ∧
      check (schedule (traceOf both)) (assign σ) = none ∧
      splice user_lang user_wants σ (assign τ) (schedule (traceOf both)) = none :=
  stages_ok user_lang user_wants σ user_status τ false both

example (σ : Bool → Term) (i : Nat) (x b : Bool)
    (h : demand (schedule (traceOf both)) (assign σ) = some (i, x, b)) :
    ∃ a d, traceOf both = a ++ (x, b) :: d ∧ i = a.length ∧
      ∀ p ∈ a, reject (assign σ) p.1 p.2 = false := by
  rw [demand_eq, shared] at h
  simpa using (failed_after h).2

end SharedCases
