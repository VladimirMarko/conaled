import Applications.OracleComputation.Observation
import SquareKit.FinitaryTerm
import SquareKit.ExecutableRealization

/-! Pure total product observations, followed by realization into the existing
partial oracle code model. Projection elimination belongs to the pure source;
it is not a rewrite of strict partial-code pairing. -/
namespace OracleComputation.SelectedObservation
open SquareKit
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

inductive Prim where
  | constant (n : Nat)
  | succ
  | query
  deriving DecidableEq, Repr

abbrev Prim.arity : Prim → Nat
  | .constant _ => 0
  | .succ | .query => 1

abbrev Scalar (X : Type) := FinitaryTerm Prim Prim.arity X

namespace Scalar
variable {X Y Z : Type}

def constant (n : Nat) : Scalar X := .node (.constant n) Fin.elim0
def succ (e : Scalar X) : Scalar X := .node .succ (fun _ => e)
def query (e : Scalar X) : Scalar X := .node .query (fun _ => e)

def algebra (oracle : Nat → Nat) (p : Prim) (xs : Fin p.arity → Nat) : Nat :=
  match p with
  | .constant n => n
  | .succ => xs 0 + 1
  | .query => oracle (xs 0)

abbrev denote (oracle : Nat → Nat) (env : X → Nat) : Scalar X → Nat :=
  FinitaryTerm.fold (algebra oracle) env
abbrev bind (f : X → Scalar Y) : Scalar X → Scalar Y := FinitaryTerm.bind f

theorem denote_bind (oracle : Nat → Nat) (f : X → Scalar Y) (env : Y → Nat)
    (e : Scalar X) :
    denote oracle env (bind f e) = denote oracle (fun x => denote oracle env (f x)) e :=
  FinitaryTerm.fold_bind _ f env e

theorem bind_assoc (e : Scalar X) (f : X → Scalar Y) (g : Y → Scalar Z) :
    bind g (bind f e) = bind (fun x => bind g (f x)) e :=
  FinitaryTerm.bind_assoc e f g

/-- Syntactic query demand after product projection has been normalized. -/
def needsQuery : Scalar X → Bool
  | .leaf _ => false
  | .node (.constant _) _ => false
  | .node .succ xs => needsQuery (xs 0)
  | .node .query _ => true

/-- An independent inductive specification of absence of query occurrences. -/
inductive QueryFree : Scalar X → Prop
  | leaf (x : X) : QueryFree (.leaf x)
  | constant (n : Nat) (xs : Fin 0 → Scalar X) : QueryFree (.node (.constant n) xs)
  | succ (xs : Fin 1 → Scalar X) : QueryFree (xs 0) → QueryFree (.node .succ xs)

theorem queryFree_iff (e : Scalar X) : QueryFree e ↔ needsQuery e = false := by
  constructor
  · intro h
    induction h with
    | leaf | constant => rfl
    | succ xs h ih => exact ih
  · induction e with
    | leaf x => exact fun _ => .leaf x
    | node p xs ih =>
      cases p with
      | constant n => exact fun _ => .constant n xs
      | succ => exact fun h => .succ xs (ih 0 h)
      | query => simp [needsQuery]

theorem denote_queryFree (e : Scalar X) (h : needsQuery e = false)
    (a b : Nat → Nat) (env : X → Nat) : denote a env e = denote b env e := by
  induction e with
  | leaf => rfl
  | node p xs ih =>
    cases p with
    | constant => rfl
    | succ => exact congrArg (· + 1) (ih 0 h)
    | query => simp [needsQuery] at h

/-- Sufficient query-free capabilities survive substitution of query-free inputs. -/
theorem queryFree_bind (e : Scalar X) (f : X → Scalar Y)
    (he : QueryFree e) (hf : ∀ x, QueryFree (f x)) : QueryFree (bind f e) := by
  induction he with
  | leaf x => exact hf x
  | constant n xs => exact .constant n _
  | succ xs h ih => exact .succ _ ih

/-- The selected code for each leaf is retained, not chosen from existence. -/
def code (env : X → Code) : Scalar X → Code
  | .leaf x => env x
  | .node (.constant n) _ => Nat.rec .zero (fun _ c => .comp .succ c) n
  | .node .succ xs => .comp .succ (code env (xs 0))
  | .node .query xs => .comp .query (code env (xs 0))

/-- Code generation commutes with substitution of the selected leaf implementations. -/
theorem code_bind (env : Y → Code) (f : X → Scalar Y) (e : Scalar X) :
    code env (bind f e) = code (fun x => code env (f x)) e := by
  induction e with
  | leaf => rfl
  | node p xs ih =>
    cases p with
    | constant => rfl
    | succ | query => exact congrArg _ (ih 0)

theorem eval_constant (oracle : Nat →. Nat) (n m : Nat) :
    eval oracle (Nat.rec Code.zero (fun _ c => .comp .succ c) n) m = Part.some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [eval, ih]

/-- Total primitive and leaf evidence yields a total selected result in the partial model. -/
theorem code_correct (oracle : Nat → Nat) (env : X → Code) (values : X → Nat → Nat)
    (henv : ∀ x n, eval (fun n => Part.some (oracle n)) (env x) n = Part.some (values x n))
    (e : Scalar X) (n : Nat) :
    eval (fun n => Part.some (oracle n)) (code env e) n =
      Part.some (denote oracle (fun x => values x n) e) := by
  induction e with
  | leaf x => exact henv x n
  | node p xs ih =>
    cases p with
    | constant k => exact eval_constant _ k n
    | succ => simpa [code, eval, denote, FinitaryTerm.fold, algebra] using
        congrArg (fun v => v >>= fun m => Part.some (m + 1)) (ih 0)
    | query => simpa [code, eval, denote, FinitaryTerm.fold, algebra] using
        congrArg (fun v => v >>= fun m => Part.some (oracle m)) (ih 0)

/-- Primitive implementation is separate evidence. The exact supplied witness is compiled. -/
structure OrdinaryPrimitive (oracle : Nat → Nat) where
  implementation : Nat.Partrec.Code
  correct : ∀ n, implementation.eval n = Part.some (oracle n)

def ordinary (q : Nat.Partrec.Code) (env : X → Code) (e : Scalar X) : Nat.Partrec.Code :=
  toOrdinary q (code env e)

theorem ordinary_correct (oracle : Nat → Nat) (q : OrdinaryPrimitive oracle)
    (env : X → Code) (values : X → Nat → Nat)
    (henv : ∀ x n, eval (fun n => Part.some (oracle n)) (env x) n = Part.some (values x n))
    (e : Scalar X) (n : Nat) :
    (ordinary q.implementation env e).eval n =
      Part.some (denote oracle (fun x => values x n) e) := by
  rw [ordinary, toOrdinary_correct, show q.implementation.eval =
    (fun n => Part.some (oracle n)) from funext q.correct]
  exact code_correct oracle env values henv e n

/-- Capabilities discharge compositionally into a named target oracle, preserving partiality. -/
theorem change_setting (source target : Nat →. Nat) (q : Code)
    (hq : eval target q = source) (env : X → Code) (e : Scalar X) :
    eval target (substitute q (code env e)) = eval source (code env e) :=
  substitute_realizes hq _

/-- Successive selected primitive realizations agree with their composed substitution. -/
theorem discharge_comp (r q : Code) (env : X → Code) (e : Scalar X) :
    substitute r (substitute q (code env e)) = substitute (substitute r q) (code env e) :=
  substitute_comp r q _

end Scalar

inductive Shape where
  | nat
  | prod (a b : Shape)

abbrev Shape.Value : Shape → Type
  | .nat => Nat
  | .prod a b => a.Value × b.Value

/-- Only pure total constructions are admitted here. There are no effect or recursion rules. -/
inductive Source (X : Type) : Shape → Type where
  | scalar : Scalar X → Source X .nat
  | pair : Source X a → Source X b → Source X (.prod a b)
  | fst : Source X (.prod a b) → Source X a
  | snd : Source X (.prod a b) → Source X b

def Normal (X : Type) : Shape → Type
  | .nat => Scalar X
  | .prod a b => Normal X a × Normal X b

namespace Normal
variable {X Y : Type}
def denote (oracle : Nat → Nat) (env : X → Nat) : {s : Shape} → Normal X s → s.Value
  | .nat, e => Scalar.denote oracle env e
  | .prod _ _, (a,b) => (denote oracle env a, denote oracle env b)

def bind (f : X → Scalar Y) : {s : Shape} → Normal X s → Normal Y s
  | .nat, e => Scalar.bind f e
  | .prod _ _, (a,b) => (bind f a, bind f b)

theorem denote_bind (oracle : Nat → Nat) (f : X → Scalar Y) (env : Y → Nat)
    {s : Shape} (e : Normal X s) :
    denote oracle env (bind f e) = denote oracle (fun x => Scalar.denote oracle env (f x)) e := by
  induction s with
  | nat => exact Scalar.denote_bind oracle f env e
  | prod a b ha hb => exact Prod.ext (ha e.1) (hb e.2)
end Normal

namespace Source
variable {X Y : Type} {s : Shape}
def denote (oracle : Nat → Nat) (env : X → Nat) : {s : Shape} → Source X s → s.Value
  | _, .scalar e => Scalar.denote oracle env e
  | _, .pair a b => (denote oracle env a, denote oracle env b)
  | _, .fst e => (denote oracle env e).1
  | _, .snd e => (denote oracle env e).2

def normalize : {s : Shape} → Source X s → Normal X s
  | _, .scalar e => e
  | _, .pair a b => (normalize a, normalize b)
  | _, .fst e => (normalize e).1
  | _, .snd e => (normalize e).2

theorem normalize_correct (oracle : Nat → Nat) (env : X → Nat) (e : Source X s) :
    Normal.denote oracle env (normalize e) = denote oracle env e := by
  induction e with
  | scalar => rfl
  | pair a b ha hb => exact Prod.ext ha hb
  | fst e ih => exact congrArg Prod.fst ih
  | snd e ih => exact congrArg Prod.snd ih

/-- Substitution acts on scalar inputs; it does not inspect a semantic function body. -/
def bind (f : X → Scalar Y) : {s : Shape} → Source X s → Source Y s
  | _, .scalar e => .scalar (Scalar.bind f e)
  | _, .pair a b => .pair (bind f a) (bind f b)
  | _, .fst e => .fst (bind f e)
  | _, .snd e => .snd (bind f e)

theorem bind_assoc {Z : Type} (e : Source X s) (f : X → Scalar Y) (g : Y → Scalar Z) :
    bind g (bind f e) = bind (fun x => Scalar.bind g (f x)) e := by
  induction e with
  | scalar e => exact congrArg Source.scalar (Scalar.bind_assoc e f g)
  | pair a b ha hb => exact congrArg₂ Source.pair ha hb
  | fst e ih => exact congrArg Source.fst ih
  | snd e ih => exact congrArg Source.snd ih

theorem normalize_bind (f : X → Scalar Y) (e : Source X s) :
    normalize (bind f e) = Normal.bind f (normalize e) := by
  induction e with
  | scalar => rfl
  | pair a b ha hb => exact Prod.ext ha hb
  | fst e ih => exact congrArg Prod.fst ih
  | snd e ih => exact congrArg Prod.snd ih

theorem denote_bind (oracle : Nat → Nat) (f : X → Scalar Y) (env : Y → Nat)
    (e : Source X s) :
    denote oracle env (bind f e) = denote oracle (fun x => Scalar.denote oracle env (f x)) e := by
  rw [← normalize_correct, normalize_bind, Normal.denote_bind, normalize_correct]

/-- This executable check is complete for query absence in the normalized scalar syntax. -/
def needsQuery (e : Source X .nat) : Bool := Scalar.needsQuery (normalize e)

theorem needsQuery_complete (e : Source X .nat) :
    needsQuery e = false ↔ Scalar.QueryFree (normalize e) := (Scalar.queryFree_iff _).symm

theorem independent_of_oracle (e : Source X .nat) (h : needsQuery e = false)
    (a b : Nat → Nat) (env : X → Nat) : denote a env e = denote b env e := by
  rw [← normalize_correct, ← normalize_correct]
  exact Scalar.denote_queryFree _ h a b env

/-- The one ordinary input is represented by the existing pairing projections. -/
def inputCode : Code := .pair .left .right

theorem inputCode_correct (oracle : Nat →. Nat) (n : Nat) :
    eval oracle inputCode n = Part.some n := by
  simp [inputCode, eval, Seq.seq, Part.bind_some]

/-- Lower a normalized scalar using an explicitly selected ordinary primitive when needed.
`none` reports missing primitive code, not a theorem of noncomputability.
Supplying code alone does not certify it: soundness uses `OrdinaryPrimitive.correct`. -/
def lower (primitive : Option Nat.Partrec.Code) (e : Source Unit .nat) :
    Option Nat.Partrec.Code :=
  if needsQuery e then
    primitive.map (fun q => Scalar.ordinary q (fun _ => inputCode) (normalize e))
  else some (Scalar.ordinary .zero (fun _ => inputCode) (normalize e))

theorem lower_missing_iff (e : Source Unit .nat) :
    lower none e = none ↔ needsQuery e = true := by
  simp only [lower]
  cases needsQuery e <;> simp

/-- Checked elimination executes the same observation even for a noncomputable total oracle. -/
theorem lower_without_query (oracle : Nat → Nat) (e : Source Unit .nat)
    (h : needsQuery e = false) :
    ∃ q, lower none e = some q ∧ ∀ n,
      q.eval n = Part.some (denote oracle (fun _ => n) e) := by
  refine ⟨Scalar.ordinary .zero (fun _ => inputCode) (normalize e), ?_, ?_⟩
  · simp [lower, h]
  · intro n
    have hz := Scalar.ordinary_correct (fun _ => 0)
      (⟨.zero, fun _ => rfl⟩ : Scalar.OrdinaryPrimitive (fun _ => 0))
      (fun _ : Unit => inputCode) (fun _ n => n) (fun _ n => inputCode_correct _ n)
      (normalize e) n
    change _ = Part.some (Normal.denote (fun _ => 0) (fun _ => n) (normalize e)) at hz
    rw [normalize_correct] at hz
    rw [independent_of_oracle e h (fun _ => 0) oracle] at hz
    exact hz

/-- A supplied effective oracle discharges either branch and preserves its chosen behavior. -/
theorem lower_with_primitive (oracle : Nat → Nat) (q : Scalar.OrdinaryPrimitive oracle)
    (e : Source Unit .nat) :
    ∃ c, lower (some q.implementation) e = some c ∧ ∀ n,
      c.eval n = Part.some (denote oracle (fun _ => n) e) := by
  cases h : needsQuery e with
  | false =>
    obtain ⟨c, hc, hv⟩ := lower_without_query oracle e h
    exact ⟨c, by simpa [lower, h] using hc, hv⟩
  | true =>
    refine ⟨Scalar.ordinary q.implementation (fun _ => inputCode) (normalize e), ?_, ?_⟩
    · simp [lower, h]
    · intro n
      have hn : Scalar.denote oracle (fun _ : Unit => n) (normalize e) = denote oracle (fun _ => n) e :=
        normalize_correct oracle (fun _ => n) e
      simpa only [hn] using Scalar.ordinary_correct oracle q
        (fun _ : Unit => inputCode) (fun _ n => n) (fun _ n => inputCode_correct _ n)
        (normalize e) n

end Source

/-- Supplied values preserve the selected observation, including a Type-valued witness. -/
@[macro_inline] def retainObservation {M : Type u} {V : Type v} (o : M → V) (m : Erased M) (value : V)
    (correct : value = o m.out) : ExecutableRealization.Realization o := ⟨m, value, correct⟩

@[simp] theorem retainObservation_value {M : Type u} {V : Type v} (o : M → V) (m : Erased M)
    (value : V) (h : value = o m.out) : (retainObservation o m value h).value = value := rfl

end OracleComputation.SelectedObservation
