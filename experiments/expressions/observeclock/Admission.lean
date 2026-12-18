import Behaviors

set_option autoImplicit false
set_option warningAsError true

namespace Bounded

variable {I S T : Type}

/-- One explicit local proof at the boundary of the authored machine. -/
structure Comparison (I S T : Type) where
  source : Step S I Reply
  target : Step T I Reply
  project : S → T
  law : Square source target project

def Comparison.closable (c : Comparison Unit S T) :
    Comparison Command (Option S) (Option T) :=
  ⟨serve c.source,serve c.target,Option.map c.project,serve_square c.law⟩

/-- Evidence scoped to the response type and the actual command alphabet. -/
def FinalRule (I : Type) : Prop :=
  ∀ {S : Type} (p : Step S I Reply) (f : S → Behavior I Reply),
    Square p inspect f → f = unfoldAt p

theorem installed (I : Type) : FinalRule I := fun p f => unique p f

inductive Request (I : Type) where
  | word (inputs : List I)
  | whole

namespace Comparison

variable (c : Comparison I S T)

def Claim : Request I → Prop
  | .word w => ∀ s, run c.target (c.project s) w =
      Prod.map id c.project (run c.source s w)
  | .whole => unfoldAt c.target ∘ c.project = unfoldAt c.source

/-- The front end admits a finite proof without constructing a behavior.
A universal request needs a rule for this particular shape. -/
def check (rule : Option (PLift (FinalRule I))) :
    (r : Request I) → Except String (PLift (c.Claim r))
  | .word w => .ok ⟨fun s => cuts c.law s w⟩
  | .whole =>
    match rule with
    | none => .error "missing final behavior for this command type. Supply a finite word or install its uniqueness rule"
    | some h => .ok ⟨h.down c.source (unfoldAt c.target ∘ c.project) (composite c.law)⟩

theorem refused : ¬ ∃ x, c.check none .whole = .ok x := by
  rintro ⟨_,h⟩
  cases h

theorem bounded (w : List I) : ∃ x, c.check none (.word w) = .ok x := ⟨_,rfl⟩

def Output (I T : Type) : Request I → Type
  | .word _ => List Reply × T
  | .whole => Behavior I Reply

private def readAt (s : S) : (r : Request I) → Output I T r
  | .word w => run c.target (c.project s) w
  | .whole => unfoldAt c.target (c.project s)

/-- Return an observation of the target only after checking its square. -/
def ask (rule : Option (PLift (FinalRule I))) (s : S) (r : Request I) :
    Except String (Output I T r) := do
  let _ ← c.check rule r
  return c.readAt s r

end Comparison
end Bounded
