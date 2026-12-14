import SquareKit.DependentValueSubstitution
import SquareKit.DependentContextualSemantics
import Branches

/-! Embed finite Boolean experiments using an existing binding signature and algebra. -/
namespace ScopedTrial
open Branches SquareKit.DependentTheoryMaps SquareKit.DependentPairJudgments.Contextual

inductive Op where
  | bit (b : Bool)
  | emit (b : Bool)
  | fail
  | alt
  | branch
  | seq

abbrev binding : Op → List Nat
  | .seq => [0,1]
  | .alt => [0,0]
  | .branch => [0,0,0]
  | _ => []

abbrev sig := SquareKit.DependentPairPresentations.fromBindings Op binding

def discipline : Discipline sig where
  value := fun s => ∃ b, s = Op.bit b
  requiresValue := fun s i => s = Op.branch ∧ i.val = 0

abbrev Tree := Expr sig
variable {V W : Type}

def bit (b : Bool) : Tree V := .app (Op.bit b) (fun i => Fin.elim0 i)
def emit (b : Bool) : Tree V := .app (Op.emit b) (fun i => Fin.elim0 i)
def fail : Tree V := .app Op.fail (fun i => Fin.elim0 i)

open SquareKit.DependentPairPresentations (zero)

def alt (p q : Tree V) : Tree V :=
  .app Op.alt (Fin.cases (zero p) (Fin.cases (zero q) (fun i => nomatch i)))

def branch (x p q : Tree V) : Tree V :=
  .app Op.branch (Fin.cases (zero x) (Fin.cases (zero p) (Fin.cases (zero q) (fun i => nomatch i))))

def seq (p : Tree V) (q : Tree (Fin 1 ⊕ V)) : Tree V :=
  .app Op.seq (Fin.cases (zero p) (Fin.cases q (fun i => nomatch i)))

def single (b : Bool) : Runs := [([],b)]

def op (event : Bool → List Bool) : (s : Op) →
    ((i : Fin (sig.arity s)) → (Fin (sig.binds s i) → Runs) → Runs) → Runs
  | .bit b, _ => single b
  | .emit b, _ => [(event b,true)]
  | .fail, _ => []
  | .alt, a => a 0 Fin.elim0 ++ a 1 Fin.elim0
  | .branch, a => switchRuns (a 0 Fin.elim0) (a 1 Fin.elim0) (a 2 Fin.elim0)
  | .seq, a => joinRuns (a 0 Fin.elim0) fun b => a 1 (fun _ => single b)

/-- Only raw evaluation is used. There are no typing judgments in this algebra. -/
def model (event : Bool → List Bool) : Algebra sig Runs where
  op := op event
  IsType := fun _ => False
  Has := fun _ _ => False

def eval (event : Bool → List Bool) (ρ : V → Bool) : Tree V → Runs :=
  (model event).eval (single ∘ ρ)

def push (ρ : V → Bool) (b : Bool) : Fin 1 ⊕ V → Bool := Sum.elim (fun _ => b) ρ

/-- Translate slots by the given map, extending it by identity under bind. -/
def embed : {n : Nat} → {V : Type} → P n → (Fin n → V) → Tree V
  | _, _, .read i, f => .var (f i)
  | _, _, .pure b, _ => bit b
  | _, _, .fail, _ => fail
  | _, _, .emit b, _ => emit b
  | _, _, .alt p q, f => alt (embed p f) (embed q f)
  | _, _, .branch i p q, f => branch (.var (f i)) (embed p f) (embed q f)
  | _, _, .seq p q, f => seq (embed p f) (embed q (Fin.cases (.inl 0) (Sum.inr ∘ f)))

variable (event : Bool → List Bool) (ρ : V → Bool)

theorem eval_alt (p q : Tree V) :
    eval event ρ (alt p q) = eval event ρ p ++ eval event ρ q := by
  change (model event).eval (Sum.elim Fin.elim0 (single ∘ ρ)) (Expr.rename Sum.inr p) ++
    (model event).eval (Sum.elim Fin.elim0 (single ∘ ρ)) (Expr.rename Sum.inr q) = _
  rw [Algebra.rename, Algebra.rename]
  rfl

theorem eval_branch (i : V) (p q : Tree V) :
    eval event ρ (branch (.var i) p q) = if ρ i then eval event ρ q else eval event ρ p := by
  change switchRuns (single (ρ i))
    ((model event).eval (Sum.elim Fin.elim0 (single ∘ ρ)) (Expr.rename Sum.inr p))
    ((model event).eval (Sum.elim Fin.elim0 (single ∘ ρ)) (Expr.rename Sum.inr q)) = _
  rw [Algebra.rename, Algebra.rename]
  simp [switchRuns, single, joinRuns, eval, Function.comp_def]

theorem eval_seq (p : Tree V) (q : Tree (Fin 1 ⊕ V)) :
    eval event ρ (seq p q) = joinRuns (eval event ρ p) (fun b => eval event (push ρ b) q) := by
  change joinRuns ((model event).eval (Sum.elim Fin.elim0 (single ∘ ρ)) (Expr.rename Sum.inr p))
    (fun b => (model event).eval (Sum.elim (fun _ => single b) (single ∘ ρ)) q) = _
  rw [Algebra.rename]
  congr 1
  funext b
  unfold eval
  congr 1
  funext x
  cases x <;> rfl

theorem agrees (p : P n) (f : Fin n → V) :
    eval event ρ (embed p f) = run event p (ρ ∘ f) := by
  induction p generalizing V with
  | read | pure | fail | emit => rfl
  | alt p q ih jh => rw [embed,eval_alt,ih,jh,run]
  | branch i p q ih jh => rw [embed,eval_branch,ih,jh,run]; rfl
  | seq p q ih jh =>
    rw [embed,eval_seq,ih,run]
    congr 1
    funext b
    rw [jh]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
end ScopedTrial
