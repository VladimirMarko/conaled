import SquareKit.FirstOrderRelative

/-! Choosing syntax uniformly for all indexed equations would decide every proposition. -/
open FirstOrderCompiler FirstOrderCompiler.Representation

namespace RepresentativeSelection

inductive Bit : Ty → Ty → Type where
  | lit (b : Bool) : Bit .unit .base

def eqs (p : Prop) (_ : PLift p) : Equation Bit :=
  Equation.equate (Γ := []) (.prim (.lit false) .unit) (.prim (.lit true) .unit)

abbrev M (p : Prop) := Equation.Model (eqs p)

abbrev Ask (p : Prop) := (m : M p) → m.carrier

def Stable {p : Prop} (r : Ask p) : Prop :=
  ∀ (m n : M p) (f : m.carrier → n.carrier), Preserves m.meaning n.meaning f →
    f (r m) = r n

def bit {p : Prop} (b : Bool) : Ask p := fun m => m.meaning (.lit b) ()

theorem stable_bit {p : Prop} (b : Bool) : Stable (p := p) (bit b) :=
  fun _ _ _ k => k (.lit b) ()

abbrev T := Term Bit [.unit] .base

def raw : Algebra Bit Bool
  | _, _, .lit b, _ => b

def eqBit (p : Prop) : Setoid Bool where
  r i j := i = j ∨ p
  iseqv := ⟨fun _ => .inl rfl, fun h => h.imp Eq.symm id, by
    rintro _ _ _ (rfl | h) h'
    · exact h'
    · exact .inr h⟩

def op (p : Prop) : Algebra Bit (Quotient (eqBit p))
  | _, _, .lit b, _ => Quotient.mk _ b

def model (p : Prop) : M p :=
  ⟨Quotient (eqBit p), op p, fun i _ => Quotient.sound (Or.inr i.down)⟩

theorem follows (p : Prop) (t : T) :
    Quotient.mk (eqBit p) (eval raw t ((), ())) = eval (op p) t ((), ()) := by
  have h : Preserves raw (op p) (Quotient.mk (eqBit p)) := by
    intro _ _ a _
    cases a
    rfl
  exact natural_realize t _ _ _ _ _ h ()

/-- Compare the two outputs on raw Booleans. Correctness is needed only at lawful models. -/
def decides (choose : ∀ (p : Prop) (r : Ask p), Stable r → T)
    (soundness : ∀ p r h (m : M p), eval m.meaning (choose p r h) ((), ()) = r m)
    (p : Prop) : Decidable p := by
  let t (b : Bool) := choose p (bit b) (stable_bit b)
  let x (b : Bool) := eval raw (t b) ((), ())
  have e (b : Bool) : Quotient.mk (eqBit p) (x b) = Quotient.mk (eqBit p) b :=
    (follows p (t b)).trans (soundness p _ _ (model p))
  if h : x false = x true then
    apply isTrue
    have w := (e false).symm.trans ((congrArg (Quotient.mk (eqBit p)) h).trans (e true))
    exact (Quotient.exact w : false = true ∨ p).resolve_left (by decide)
  else
    apply isFalse
    intro hp
    have w : bit (p := p) false = bit true := by
      funext m
      exact m.valid ⟨hp⟩ ()
    apply h
    exact congrArg (fun f : {r : Ask p // Stable r} => eval raw (choose p f.1 f.2) ((), ()))
      (Subtype.ext (a1 := ⟨bit false, stable_bit false⟩) (a2 := ⟨bit true, stable_bit true⟩) w)

/-- Every individual input to the proposed selector has a solution. -/
theorem exists_code (p : Prop) (r : Ask p) (h : Stable r) :
    ∃ t : T, ∀ m : M p, eval m.meaning t ((), ()) = r m := by
  let d : Relative.Demand (eqs p) .unit .base := fun m _ => r m
  have law : Relative.Uniform d := fun m n f k _ => h m n f k
  obtain ⟨t, e⟩ := (Relative.representable d).mp law
  exact ⟨t, fun m => congrFun (congrFun e m) ()⟩

end RepresentativeSelection
