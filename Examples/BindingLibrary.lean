import SquareKit.DependentValueSubstitution
import SquareKit.DependentContextualSemantics

/-! Expose finite binding signatures and their existing substitution and evaluation laws. -/
namespace SquareKit.Author
open DependentTheoryMaps DependentPairJudgments.Contextual

abbrev Index := Fin
def firstSlot (n : Nat) : Index (n+1) := 0
def later (n : Nat) (i : Index n) : Index (n+1) := i.succ
def slotIndex (n : Nat) (i : Index n) := i.val
def atStart (n : Nat) : Bool := n == 0

abbrev Extended (n : Nat) (V : Type) := Index n ⊕ V
def recent (n : Nat) (V : Type) (i : Index n) : Extended n V := .inl i
def earlier (n : Nat) (V : Type) (v : V) : Extended n V := .inr v

abbrev Binding := Signature
def bindingSignature (S : Type) (count : S → Nat) (depth : S → Nat → Nat) : Binding where
  Symbol := S
  arity := count
  binds s i := depth s i.val

abbrev Raw (S : Binding) (V : Type) := Expr S V
def slot (S : Binding) (V : Type) (v : V) : Raw S V := .var v

def operation (S : Binding) (V : Type) (s : S.Symbol)
    (xs : ∀ i : Fin (S.arity s), Raw S (Extended (S.binds s i) V)) : Raw S V := .app s xs

def noCases (P : Fin 0 → Type 1) : ∀ i, P i := fun i => nomatch i

def moreCases (n : Nat) (P : Fin (n+1) → Type 1) (x : P 0)
    (xs : ∀ i : Fin n, P i.succ) : ∀ i, P i := Fin.cases x xs

abbrev Policy (S : Binding) := Discipline S
def policy (S : Binding) (v : S.Symbol → Bool) (r : S.Symbol → Nat → Bool) : Policy S where
  value s := v s = true
  requiresValue s i := r s i.val = true

def Permits (S : Binding) (d : Policy S) (V : Type) (r : Bool) (t : Raw S V) :=
  d.Fits (r = true) t

abbrev Assigns (S : Binding) (d : Policy S) (V W : Type) := fun σ : V → Raw S W => d.Values σ
def replaceAll (S : Binding) (V W : Type) (σ : V → Raw S W) (t : Raw S V) := Expr.subst σ t

theorem replaceable (S : Binding) (d : Policy S) (V W : Type) (r : Bool)
    (t : Raw S V) (σ : V → Raw S W) (h : Permits S d V r t) (k : Assigns S d V W σ) :
    Permits S d W r (replaceAll S V W σ t) := h.subst k

abbrev ActionOn (S : Binding) (D : Type) := (s : S.Symbol) →
  ((i : Fin (S.arity s)) → (Fin (S.binds s i) → D) → D) → D

def interpretOp (S : Binding) (D : Type) (a : ActionOn S D) : Algebra S D where
  op := a
  IsType _ := False
  Has _ _ := False

def meaningOf (S : Binding) (D : Type) (a : ActionOn S D) (V : Type) (ρ : V → D) :
    Raw S V → D := (interpretOp S D a).eval ρ

theorem substitution (S : Binding) (D : Type) (a : ActionOn S D) (V W : Type)
    (ρ : W → D) (σ : V → Raw S W) (t : Raw S V) :
    meaningOf S D a W ρ (replaceAll S V W σ t) =
      meaningOf S D a V (fun x => meaningOf S D a W ρ (σ x)) t :=
  (interpretOp S D a).subst ρ σ t

abbrev Children (S : Binding) (V : Type) (s : S.Symbol) (i : Fin (S.arity s)) :=
  Raw S (Extended (S.binds s i) V)

abbrev Inputs (S : Binding) (D : Type) (s : S.Symbol) :=
  (i : Fin (S.arity s)) → (Fin (S.binds s i) → D) → D

def splitBit (P : Bool → Type _) (r : P false) (b : P true) : ∀ i, P i
  | false => r
  | true => b

/-- Check a finite tree using Boolean operation and position policies. -/
def fitsTest (S : Binding) (v : S.Symbol → Bool) (r : S.Symbol → Nat → Bool) :
    (V : Type) → Bool → Raw S V → Bool
  | _, _, .var _ => true
  | _, b, .app s xs =>
    (!b || v s) && decide (∀ i, fitsTest S v r _ (r s i.val) (xs i) = true)

theorem reflection (S : Binding) (v : S.Symbol → Bool) (r : S.Symbol → Nat → Bool)
    (V : Type) (b : Bool) (t : Raw S V) :
    fitsTest S v r V b t = true ↔ Permits S (policy S v r) V b t := by
  induction t generalizing b with
  | var => exact iff_of_true rfl trivial
  | app s xs ih =>
    simp only [fitsTest,Bool.and_eq_true,decide_eq_true_eq,ih]
    unfold Permits
    rw [Discipline.Fits]
    cases b <;> simp [policy]

theorem admitted (S : Binding) (v : S.Symbol → Bool) (r : S.Symbol → Nat → Bool)
    (V : Type) (b : Bool) (t : Raw S V) (h : fitsTest S v r V b t = true) :
    Permits S (policy S v r) V b t := (reflection S v r V b t).mp h

theorem assigned (S : Binding) (d : Policy S) (V W : Type) (σ : V → Raw S W)
    (h : ∀ x, Permits S d W true (σ x)) : Assigns S d V W σ :=
  fun x => (h x).weaken (fun _ => rfl)

def beneath (S : Binding) (V : Type) (n : Nat) (t : Raw S V) : Raw S (Extended n V) :=
  DependentTheoryMaps.Expr.rename Sum.inr t

end SquareKit.Author
