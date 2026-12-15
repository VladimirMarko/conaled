import SquareKit.FirstOrderCompact
import Applications.Stack.PrimitiveCalls
import Applications.Stack.Realization
import Applications.Stack.Uniform

/-! Primitive charges and stack execution for the compact support translation. -/
namespace FirstOrderCompiler.Support
open FirstOrderRelations Representation Resources.FoldCompiler
variable {P : Ty → Ty → Type} {a b c : Ty}
variable (keep : Policy P) (price : {a b : Ty} → P a b → Nat)

theorem empty_cost (a : Ty) (Γ : Ctx) :
    bodyCost price (emptyCode P Γ a) = 0 := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh => exact congrArg₂ Nat.add ih jh

theorem result_cost (e : a = b) (t : Term P Γ a) :
    bodyCost price (changeResult e t) = bodyCost price t := by cases e; rfl

theorem input_cost (e : a = c) (t : Term P [a] b) :
    bodyCost price (changeInput e t) = bodyCost price t := by cases e; rfl

def fee : {a b : Ty} → Allowed keep a b → Nat := fun p => price p.val

theorem adapt_cost (p : P a b) (u : Piece (Allowed keep) Γ a) :
    bodyCost (fee keep price) (adapt keep p u).code ≤
      bodyCost (fee keep price) u.code + price p := by
  let amount (v : Piece (Allowed keep) Γ b) := bodyCost (fee keep price) v.code
  change amount (adapt keep p u) ≤ _
  unfold adapt
  split
  · split
    · dsimp only [amount]; erw [result_cost, bodyCost, result_cost]; exact le_rfl
    · dsimp only [blank,amount]; erw [empty_cost]; exact Nat.zero_le _
  · dsimp only [blank,amount]; erw [empty_cost]; exact Nat.zero_le _

theorem prune_cost (t : Term P Γ a) (d : Mask (context Γ)) :
    bodyCost (fee keep price) (prune keep t d).code ≤ bodyCost price t := by
  induction t with
  | var | unit => exact le_rfl
  | pair _ _ ih jh => exact Nat.add_le_add (ih _) (jh _)
  | fst _ ih | snd _ ih => exact ih _
  | prim p t ih => exact (adapt_cost keep price p _).trans (Nat.add_le_add_right (ih _) _)
  | letE t u ih jh => exact Nat.add_le_add (ih _) (jh _)

theorem compact_cost (t : Term P [a] b) (h : check keep t) :
    bodyCost (fee keep price) (compact keep t h) ≤ bodyCost price t := by
  erw [compact,input_cost, result_cost]
  exact prune_cost keep price _ _
end FirstOrderCompiler.Support

namespace FirstOrderCompiler.Support
open Representation StackMachine
variable {P : Ty → Ty → Type} {a b : Ty} (keep : Policy P)

theorem dispatch_bound (t : Term P [a] b) (h : check keep t) (s : List Ty) :
    Traversal.calls (compileCode (compact keep t h) s) ≤ Traversal.calls (compileCode t s) := by
  unfold compileCode
  rw [Traversal.calls_compile,Traversal.calls_compile]
  exact compact_cost keep (fun _ => 1) t h

theorem runs (t : Term P [a] b) (h : check keep t)
    (g : Algebra P A) (x : Val A a) (s : List Ty) (z : Stack A s) :
    run (restrict keep g) (compileCode (compact keep t h) s) (((),x),z) =
      (eval g t ((),x),z) :=
  (compileCode_correct (restrict keep g) _ _ _ _).trans
    (congrArg (fun v => (v,z)) (compact_sound keep t h A g x))

end FirstOrderCompiler.Support

namespace FirstOrderCompiler.Support
open StackMachine

def slots : Ty → Nat
  | .unit | .base => 1
  | .prod a b => slots a + slots b

theorem narrow_slots (a : Ty) (m : Mask a) : slots (narrow a m) = slots a := by
  induction a with
  | unit => rfl
  | base => unfold narrow; split <;> rfl
  | prod a b ih jh => exact congrArg₂ Nat.add (ih _) (jh _)

variable {P : Ty → Ty → Type} (keep : Policy P)

theorem path (v : Var Γ a) (d : Mask (context Γ)) (s : List Ty) :
    (compileCode (Term.var (Prim := Allowed keep) (shrink v d)) s).instructions =
      (compileCode (Term.var (Prim := P) v) s).instructions := by
  induction v with
  | here => rfl
  | there v ih =>
    have e := ih d.1
    exact congrArg (1 + ·) e
end FirstOrderCompiler.Support

namespace FirstOrderCompiler.Support
open StackMachine Resources.FoldCompiler
variable {P : Ty → Ty → Type} {a b c : Ty}

/-- Replacing one primitive by a tree of units can require an extra
eight instructions for every product node of its output. -/
def reserve : Ty → Nat
  | .unit | .base => 0
  | .prod a b => reserve a + reserve b + 8

theorem reserve_slots (a : Ty) : reserve a + 8 = 8 * slots a := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh => rw [reserve,slots]; omega

def budget (t : Term P Γ a) (s : List Ty) :=
  (compileCode t s).instructions + bodyCost (fun {_ b} _ => reserve b) t

variable (s : List Ty)

theorem budget_pair (t : Term P Γ a) (u : Term P Γ b) :
    budget (.pair t u) s = budget t s + budget u s + 7 := by
  have e : (compileCode (.pair t u) s).instructions =
      (compileCode t s).instructions + (compileCode u s).instructions + 7 :=
    (uniform_compile unitMeaning t).pair_instructions (uniform_compile unitMeaning u) s
  unfold budget
  rw [e,bodyCost]
  omega

theorem budget_let (t : Term P Γ a) (u : Term P (a :: Γ) b) :
    budget (.letE t u) s = budget t s + budget u s + 7 := by
  unfold budget compileCode
  rw [instructions_letE,bodyCost]
  omega

theorem budget_fst (t : Term P Γ (.prod a b)) :
    budget (.fst t) s = budget t s + 1 := by
  have e : (compileCode (.fst t) s).instructions = (compileCode t s).instructions + 1 :=
    Program.instructions_append _ _
  unfold budget
  rw [e,bodyCost]
  omega

theorem budget_snd (t : Term P Γ (.prod a b)) :
    budget (.snd t) s = budget t s + 1 := by
  have e : (compileCode (.snd t) s).instructions = (compileCode t s).instructions + 1 :=
    Program.instructions_append _ _
  unfold budget
  rw [e,bodyCost]
  omega

theorem budget_prim (p : P a b) (t : Term P Γ a) :
    budget (.prim p t) s = budget t s + 1 + reserve b := by
  have e : (compileCode (.prim p t) s).instructions = (compileCode t s).instructions + 1 :=
    Program.instructions_append _ _
  unfold budget
  rw [e,bodyCost]
  omega

theorem budget_empty (a : Ty) :
    budget (emptyCode P Γ a) s = 1 + reserve a := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh => erw [emptyCode,budget_pair,ih,jh,reserve]; omega

theorem budget_result (e : a = b) (t : Term P Γ a) :
    budget (changeResult e t) s = budget t s := by cases e; rfl

theorem budget_input (e : a = c) (t : Term P [a] b) :
    budget (changeInput e t) s = budget t s := by cases e; rfl

variable (keep : Policy P)

theorem budget_adapt (p : P a b) (u : Piece (Allowed keep) Γ a) :
    budget (adapt keep p u).code s ≤ budget u.code s + 1 + reserve b := by
  let amount (v : Piece (Allowed keep) Γ b) := budget v.code s
  change amount (adapt keep p u) ≤ _
  unfold adapt
  split
  · split
    · dsimp only [amount]
      erw [budget_result,budget_prim,budget_result]
    · dsimp only [amount,blank]; erw [budget_empty]; omega
  · dsimp only [amount,blank]; erw [budget_empty]; omega

theorem prune_budget (t : Term P Γ a) (d : Mask (context Γ)) :
    budget (prune keep t d).code s ≤ budget t s := by
  induction t with
  | unit => exact le_rfl
  | var v => exact le_of_eq (congrArg (· + 0) (path keep v d s))
  | prim p t ih =>
    rw [budget_prim]
    exact (budget_adapt s keep p _).trans (Nat.add_le_add_right (Nat.add_le_add_right (ih _) _) _)
  | pair t u ih jh =>
    refine (budget_pair s _ _).le.trans (le_trans ?_ (budget_pair s _ _).ge)
    exact Nat.add_le_add_right (Nat.add_le_add (ih _) (jh _)) _
  | letE t u ih jh =>
    refine (budget_let s _ _).le.trans (le_trans ?_ (budget_let s _ _).ge)
    exact Nat.add_le_add_right (Nat.add_le_add (ih _) (jh _)) _
  | fst _ ih =>
    refine (budget_fst s _).le.trans (le_trans ?_ (budget_fst s _).ge)
    exact Nat.add_le_add_right (ih _) _
  | snd _ ih =>
    refine (budget_snd s _).le.trans (le_trans ?_ (budget_snd s _).ge)
    exact Nat.add_le_add_right (ih _) _

/-- Only removed calls can fund an increase in structural work. -/
theorem compact_budget (t : Term P [a] b) (h : check keep t) :
    budget (compact keep t h) s ≤ budget t s := by
  erw [compact,budget_input,budget_result]
  exact prune_budget s keep _ _
end FirstOrderCompiler.Support
