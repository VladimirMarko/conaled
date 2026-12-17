import Applications.Incremental.MeasuredStack
import Applications.Incremental.Arithmetic
import Applications.Stack.Uniform
import SquareKit.FirstOrderPaired

/-! From ordinary arithmetic syntax to a measured update. A change-only
interface fails for multiplication. A restricted edit allows a local repair. -/
namespace Examples.UpdateStack
open FirstOrderCompiler Incremental StackMachine
open Incremental.MeasuredStack (run_eq run_update)

abbrev Binary := Term Arithmetic.Prim [.prod .base .base] .base

def change (t : Binary) (x y dx dy : ℤ) (s : List Ty) (tail : Stack (ℤ × ℤ) s) :=
  MeasuredStack.run (arithmeticPrimitives ℤ) t s ((),(x,y)) ((),(dx,dy)) tail

def plain (t : Binary) (x y : ℤ) (s : List Ty) (tail : Stack ℤ s) :=
  runMeasured (@Arithmetic.meaning ℤ _) (compileCode t s) (((),(x,y)),tail)

theorem original (t : Binary) (x y : ℤ) (s : List Ty) (tail : Stack ℤ s) :
    plain t x y s tail =
      ((eval Arithmetic.meaning t ((),(x,y)),tail),(compileCode t s).instructions) :=
  compileCode_measured_correct_of _ _ (fun _ _ => rfl) _ _ _ _

/-- Relate two actual executions. The cost unit is one stack instruction,
even when its primitive performs several ring operations. -/
theorem agreement (t : Binary) (x y dx dy : ℤ) (s : List Ty)
    (z : Stack (ℤ × ℤ) s) (w : Stack ℤ s) :
    let m := change t x y dx dy s z
    let r := plain t (x+dx) (y+dy) s w
    m.1.1.1 = (plain t x y s w).1.1 ∧ m.1.1.1 + m.1.1.2 = r.1.1 ∧
    m.1.2 = z ∧ r.1.2 = w ∧ m.2 = r.2 := by
  dsimp only [change]
  rw [original,original]
  refine ⟨?_,run_update (arithmeticPrimitives ℤ) t s ((),(x,y)) ((),(dx,dy)) z,?_⟩
  · rw [run_eq]
    rfl
  · rw [run_eq]
    exact ⟨rfl,rfl,rfl⟩

def productTerm : Binary := .prim .mul (.pair Arithmetic.x Arithmetic.y)

theorem product_change (x y dx dy : ℤ) :
    (change productTerm x y dx dy [] ()).1.1 =
      (x*y, x*dy + dx*y + dx*dy) := rfl

/-- The same old product and the same edit need different changes.
Even knowing that y is fixed does not make the product a sufficient cache. -/
theorem missing :
    ¬∃ f : ℤ → ℤ → ℤ, ∀ x y d : ℤ, x*y + f (x*y) d = (x+d)*y := by
  rintro ⟨f,h⟩
  have a := h 0 0 1
  have b := h 0 1 1
  simp at a b
  exact zero_ne_one (a.symm.trans b)

/-- The argument is already a pair. Avoid projecting and rebuilding it. -/
def packed : Binary := .prim .mul (.var .here)

theorem layout_cost (x y : ℤ) (s : List Ty) (z : Stack ℤ s) :
    (plain packed x y s z).1 = (plain productTerm x y s z).1 ∧
    (plain packed x y s z).2 = 2 ∧ (plain productTerm x y s z).2 = 12 := by
  rw [original,original,uniform_code packed s [],uniform_code productTerm s []]
  exact ⟨rfl,rfl,rfl⟩

/-- With x-only edits, retain y. The packed multiplication code computes
the missing change from the edit and this one extra field. -/
def repair (d y : ℤ) (s : List Ty) (tail : Stack ℤ s) :=
  plain packed d y s tail

theorem repaired (x y d : ℤ) (s : List Ty) (tail : Stack ℤ s) :
    let r := repair d y s tail
    r.1.1 = (change productTerm x y d 0 [] ()).1.1.2 ∧
    x*y + r.1.1 = (x+d)*y ∧ r.1.2 = tail := by
  dsimp only [repair]
  rw [original, product_change]
  change d*y = x*0 + d*y + d*0 ∧ x*y + d*y = (x+d)*y ∧ _
  simp [add_mul]

theorem recover {C : Type} (keep : ℤ → ℤ → C) (step : C → ℤ → ℤ)
    (law : ∀ x y d, x*y + step (keep x y) d = (x+d)*y) (x y : ℤ) :
    step (keep x y) 1 = y := by
  apply add_left_cancel (a := x*y)
  rw [law, add_mul, one_mul]

theorem retained_factor (x y : ℤ) :
    (repair 1 y [] ()).1.1 = y :=
  recover (fun _ b => b) (fun b d => (repair d b [] ()).1.1)
    (fun a b d => (repaired a b d [] ()).2.1) x y

/-- Two independent interpretations cannot even implement the local rule.
The second interpretation sees d and 0, but needs y. -/
theorem independent_fails
    (g : {a b : Ty} → Arithmetic.Prim a b → Val ℤ a → Val ℤ b) :
    ¬∀ x y d : ℤ, FirstOrderRelations.pairedMeaning (@Arithmetic.meaning ℤ _) g
        .mul ((x,d),(y,0)) =
      MeasuredStack.execute (arithmeticPrimitives ℤ) .mul ((x,d),(y,0)) := by
  intro h
  apply missing
  refine ⟨fun _ d => g .mul (d,0), fun x y d => ?_⟩
  have eq : g .mul (d,0) = x*0 + d*y + d*0 := congrArg Prod.snd (h x y d)
  simp [eq,add_mul]

private theorem change_eq (t : Binary) (x y dx dy : ℤ) (s : List Ty)
    (z : Stack (ℤ × ℤ) s) :
    change t x y dx dy s z =
      (((eval Arithmetic.meaning t ((),(x,y)),
        eval Arithmetic.meaning t ((),(x+dx,y+dy)) - eval Arithmetic.meaning t ((),(x,y))),z),
        (compileCode t []).instructions) := by
  have a := run_update (arithmeticPrimitives ℤ) t s ((),(x,y)) ((),(dx,dy)) z
  rw [run_eq] at a
  unfold change
  rw [run_eq, uniform_code t s []]
  congr 3
  exact Prod.ext rfl (eq_sub_of_add_eq' a)

theorem shared (x y dx dy : ℤ) (s : List Ty) (z : Stack (ℤ × ℤ) s) :
    let m := change Arithmetic.shared x y dx dy s z
    m.1.1.1 + m.1.1.2 =
      ((x+dx)*(y+dy))*((x+dx)*(y+dy))+(x+dx) ∧ m.1.2 = z ∧ m.2 = 40 := by
  dsimp only
  rw [change_eq]
  exact ⟨(add_sub_cancel _ _).trans (Arithmetic.eval_shared _ _),rfl,rfl⟩

theorem mixed_edit : change Arithmetic.shared 2 3 1 (-1) [] () = (((38,1),()),40) := by
  rw [change_eq, Arithmetic.eval_shared, Arithmetic.eval_shared]
  rfl

/-- Initialize once, then retain only the previous product and fixed factor.
The host addition installing a returned change is outside the stack bill. -/
def maintain (y : ℤ) (p : ℤ) : List ℤ → ℤ × Nat
  | [] => (p,0)
  | d :: ds =>
    let m := repair d y [] ()
    let later := maintain y (p + m.1.1) ds
    (later.1, m.2 + later.2)

theorem history (x y : ℤ) (ds : List ℤ) :
    maintain y (x*y) ds = ((x+ds.sum)*y,2*ds.length) := by
  induction ds generalizing x with
  | nil => simp [maintain]
  | cons d ds ih =>
    have h := (repaired x y d [] ()).2.1
    have cost : (repair d y [] ()).2 = 2 :=
      (layout_cost d y [] ()).2.1
    simp only [maintain,h,ih,cost,List.sum_cons,List.length_cons]
    rw [add_assoc,Nat.mul_succ,Nat.add_comm 2]

theorem boundary : maintain 1 0 [1] ≠ maintain 0 0 [1] := by
  have a := history 0 1 [1]
  have b := history 0 0 [1]
  simp only [zero_mul] at a b
  rw [a,b]
  decide

end Examples.UpdateStack
