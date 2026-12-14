import SquareKit.DependentContextualAxioms
import SquareKit.DependentTemplateExtension
import SquareKit.DependentDeclarationSequentialRules
import SquareKit.DependentDeclarationSubstitution

/-! A local signature extension with a typed bit and two choices in a common fiber. -/
namespace SquareKit.NativeBit
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments
open DependentPairDeclarations.Terms (N B)
open Judgment

/-- Bit, false, true, zero at k, keep k, and choose(k, b, high, low). -/
abbrev symbols : Metavariables := ⟨6, ![0, 0, 0, 1, 1, 4]⟩
abbrev Sig (S : Signature) := extend S symbols
abbrev Raw (S : Signature) := Expr (Sig S)

structure Base where
  old : Signature
  rules : Rules.{1,1} (Judgment old)
  decl : OperationMap DependentPairDeclarations.signature (Sig old)

open DependentDeclarationSequentialRules (rawDeclarations)

abbrev source : Base := ⟨projectionSignature, projectionPresentation false, rawDeclarations false _⟩
abbrev target : Base := ⟨eliminationSignature, eliminationPresentation, rawDeclarations true _⟩

variable {S : Signature}

def bitTy : Raw S V := .app (.inr 0) (fun i => nomatch i)

def literal : Bool → Raw S V
  | false => .app (.inr 1) (fun i => nomatch i)
  | true => .app (.inr 2) (fun i => nomatch i)

def leaf (k : Raw S V) : Bool → Raw S V
  | false => .app (.inr 3) (Fin.cases (zero k) fun i => nomatch i)
  | true => .app (.inr 4) (Fin.cases (zero k) fun i => nomatch i)

def branch (k b y n : Raw S V) : Raw S V :=
  .app (.inr 5) (Fin.cases (zero k) (Fin.cases (zero b)
    (Fin.cases (zero y) (Fin.cases (zero n) fun i => nomatch i))))

variable (σ : V → Raw S W)

@[simp] theorem subst_bit : Expr.subst σ bitTy = bitTy := by
  simp only [bitTy, Expr.subst]
  congr 1
  funext i
  nomatch i

@[simp] theorem subst_literal (b : Bool) : Expr.subst σ (literal b) = literal b := by
  cases b <;> simp only [literal, Expr.subst] <;> congr 1 <;> funext i <;> nomatch i

@[simp] theorem subst_leaf (k : Raw S V) (b : Bool) :
    Expr.subst σ (leaf k b) = leaf (Expr.subst σ k) b := by
  cases b <;> simp only [leaf, Expr.subst]
  all_goals
    congr 1
    funext i
    change Fin 1 at i
    fin_cases i
    exact Elimination.subst_zero σ k

@[simp] theorem subst_branch (k b y n : Raw S V) :
    Expr.subst σ (branch k b y n) =
      branch (Expr.subst σ k) (Expr.subst σ b) (Expr.subst σ y) (Expr.subst σ n) := by
  simp only [branch, Expr.subst]
  congr 1
  funext i
  change Fin 4 at i
  fin_cases i <;> exact Elimination.subst_zero σ _

abbrev More (V : Type) := Fin 1 ⊕ V
abbrev K := More Empty
abbrev KY := More K
abbrev KYN := More KY
abbrev KYNB := More KYN

def recent : Raw S (More V) := .var (.inl 0)
def older (x : Raw S V) : Raw S (More V) := Expr.rename Sum.inr x

@[simp] theorem subst_recent (a : More V → Raw S W) :
    Expr.subst a recent = a (.inl 0) := rfl

@[simp] theorem subst_older (a : More V → Raw S W) (x : Raw S V) :
    Expr.subst a (older x) = Expr.subst (a ∘ Sum.inr) x :=
  Expr.subst_rename _ _ _

variable (A : Base)
abbrev indexTy : Raw A.old V := N A.decl
abbrev fiber (k : Raw A.old V) := B A.decl k
abbrev Ext := Sig A.old

def keyCtx : Context (Ext A) K := .extend .empty (indexTy A)
def highCtx : Context (Ext A) KY := .extend (keyCtx A) (fiber A recent)
def pairCtx : Context (Ext A) KYN := .extend (highCtx A) (fiber A (older recent))
def flagCtx : Context (Ext A) KYNB := .extend (pairCtx A) bitTy

inductive Rule where
  | bit
  | value (b : Bool)
  | choose (b : Bool)
  | test
  | compute (b : Bool)

/-- Each declaration and equation is written once in its own telescope.
In the final two rows the high and low variables have the same type. -/
def assertion : Rule → Judgment (Ext A)
  | .bit => type .empty bitTy
  | .value b => term .empty (literal b) bitTy
  | .choose b => term (keyCtx A) (leaf recent b) (fiber A recent)
  | .test =>
    let k := older (older (older recent))
    term (flagCtx A) (branch k recent (older (older recent)) (older recent)) (fiber A k)
  | .compute b =>
    let k := older (older recent)
    termEq (pairCtx A) (branch k (literal b) (older recent) recent)
      (if b then older recent else recent) (fiber A k)

abbrev includeOld := TemplateMap.addSymbols A.old symbols
abbrev Label := Contextual.Entry A.rules ⊕ Rule
def row : Label A → Judgment (Ext A)
  | .inl d => d.1.map (includeOld A)
  | .inr r => assertion A r

abbrev table := Contextual.rules (row A)
abbrev Proof := Contextual.Closed (table A)
abbrev core := Contextual.structural (row A)
abbrev localLaws := Contextual.localLaws (row A)

def retain {j : Judgment A.old} (d : Contextual.Closed A.rules j) :
    Proof A (j.map (includeOld A)) :=
  Contextual.given (row := row A) (.inl ⟨j,d⟩)

variable {A} {Γ : Context (Ext A) V}

abbrev Env (A : Base) (Δ : Context (Ext A) X) (Γ : Context (Ext A) V)
    (a : X → Raw A.old V) :=
  TypedSubstitution.Typed (R := table A) (H := fun _ => Empty) Δ Γ a

def emptyArgs (h : Proof A (ctx Γ)) : Env A .empty Γ Empty.elim :=
  ⟨h, fun v => v.elim⟩

def keyArgs (h : Proof A (ctx Γ)) {k : Raw A.old V} (hk : Proof A (term Γ k (indexTy A))) :
    Env A (keyCtx A) Γ (Sum.elim (fun _ => k) Empty.elim) :=
  TypedSubstitution.extendSource (emptyArgs h) (indexTy A) k
    (by rw [DependentPairDeclarations.Terms.subst_N]; exact hk)

abbrev insert (v : Raw S V) (a : X → Raw S V) : More X → Raw S V :=
  Sum.elim (fun _ => v) a

abbrev triple (k y n : Raw S V) : KYN → Raw S V :=
  insert n (insert y (insert k Empty.elim))

variable {k y n b : Raw A.old V}

def pairArgs (h : Proof A (ctx Γ)) (hk : Proof A (term Γ k (indexTy A)))
    (hy : Proof A (term Γ y (fiber A k))) (hn : Proof A (term Γ n (fiber A k))) :
    Env A (pairCtx A) Γ (triple k y n) :=
  TypedSubstitution.extendSource
    (TypedSubstitution.extendSource (keyArgs h hk) (fiber A recent) y
      (by rw [DependentPairDeclarations.Terms.subst_B]; exact hy))
    (fiber A (older recent)) n (by rw [DependentPairDeclarations.Terms.subst_B]; exact hn)

def bitTyped (h : Proof A (ctx Γ)) : Proof A (type Γ bitTy) := by
  have p := Contextual.applyRow (row := row A) (.inr .bit) (emptyArgs h)
  change Proof A (type Γ (Expr.subst Empty.elim bitTy)) at p
  rw [subst_bit] at p
  exact p

def literalTyped (h : Proof A (ctx Γ)) (v : Bool) : Proof A (term Γ (literal v) bitTy) := by
  have p := Contextual.applyRow (row := row A) (.inr (.value v)) (emptyArgs h)
  change Proof A (term Γ (Expr.subst Empty.elim (literal v)) (Expr.subst Empty.elim bitTy)) at p
  rw [subst_bit, subst_literal] at p
  exact p

def leafTyped (h : Proof A (ctx Γ)) (hk : Proof A (term Γ k (indexTy A))) (v : Bool) :
    Proof A (term Γ (leaf k v) (fiber A k)) := by
  have p := Contextual.applyRow (row := row A) (.inr (.choose v)) (keyArgs h hk)
  simp only [row, assertion, Form.subst, term, fiber, subst_leaf,
    DependentPairDeclarations.Terms.subst_B] at p
  exact p

def branchTyped (h : Proof A (ctx Γ)) (hk : Proof A (term Γ k (indexTy A)))
    (hb : Proof A (term Γ b bitTy)) (hy : Proof A (term Γ y (fiber A k)))
    (hn : Proof A (term Γ n (fiber A k))) :
    Proof A (term Γ (branch k b y n) (fiber A k)) := by
  have env := TypedSubstitution.extendSource (pairArgs h hk hy hn) bitTy b
    (by rw [subst_bit]; exact hb)
  have p := Contextual.applyRow (row := row A) (.inr .test) env
  simp only [row, assertion, Form.subst, term, fiber, subst_branch,
    DependentPairDeclarations.Terms.subst_B] at p
  exact p

def compute (h : Proof A (ctx Γ)) (hk : Proof A (term Γ k (indexTy A)))
    (hy : Proof A (term Γ y (fiber A k))) (hn : Proof A (term Γ n (fiber A k))) (v : Bool) :
    Proof A (termEq Γ (branch k (literal v) y n) (if v then y else n) (fiber A k)) := by
  have p := Contextual.applyRow (row := row A) (.inr (.compute v)) (pairArgs h hk hy hn)
  cases v <;> simp only [row, assertion, Form.subst, termEq, fiber, subst_branch,
    subst_literal, DependentPairDeclarations.Terms.subst_B, Bool.false_eq_true, ↓reduceIte] at p
  all_goals exact p

end SquareKit.NativeBit
