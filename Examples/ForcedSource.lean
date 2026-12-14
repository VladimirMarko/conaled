import SquareKit.FiniteExplanation
import Examples.ForcedLabels

/-! Turn a generated pair into an actual open term and two related inputs. -/

namespace SquareKit.FiniteTheory.Translation.Completion
open FirstOrderCompiler FirstOrderRelations FiniteGeneration
variable {σ : Vocabulary} {n m : Nat} {s : Finset (Cell n m)}

def enumerateLetters (σ : Vocabulary) : Enumeration (Letter σ) :=
  ⟨σ.attach,List.mem_attach _⟩

def enumerateCells (n m : Nat) : Enumeration (Cell n m) :=
  ⟨(List.finRange (n+1)).flatMap fun x => (List.finRange (m+1)).map (Prod.mk x),
    fun ⟨_,_⟩ => by simp⟩

def enumerateExtended (σ : Vocabulary) : Enumeration (Option (Letter σ)) :=
  ⟨none :: σ.attach.map some,fun o => by cases o <;> simp⟩

structure Layout (s : Finset (Cell n m)) (vs : List ↥s) where
  ctx : Ctx
  left : Val (Value n) (context ctx)
  right : Val (Value m) (context ctx)
  related : Related (Link.representation (asLink s)) (context ctx) left right
  slot : (z : ↥s) → z ∈ vs → Var ctx .base
  correct : ∀ z h, (lookup (slot z h) left,lookup (slot z h) right) = z.val

def layout (s : Finset (Cell n m)) : (vs : List ↥s) → Layout s vs
  | [] => ⟨[],(),(),trivial,fun _ h => False.elim (by simp at h),by simp⟩
  | a::vs =>
    let t := layout s vs
    ⟨.base :: t.ctx,(t.left,a.val.1),(t.right,a.val.2),⟨t.related,a.property⟩,
      fun z h => if e : z = a then .here else .there (t.slot z ((List.mem_cons.mp h).resolve_left e)),
      by
        intro z h
        by_cases e : z = a
        · subst z; simp; rfl
        · simp only [dite_eq_right e]
          exact t.correct z _⟩

def slots (s : Finset (Cell n m)) := (enumerateCells n m).restrict s
def inputs (s : Finset (Cell n m)) := layout s (slots s).values

def assemble {Γ : Ctx} : (a : Arity) →
    (Fin a.count → Term (Op σ) Γ .base) → Term (Op σ) Γ a.input
  | .nullary, _ => .unit
  | .unary, v => v 0
  | .binary, v => .pair (v 0) (v 1)

abbrev Reason (σ : Vocabulary) (s : Finset (Cell n m)) :=
  FinitaryTerm (Letter σ) width ↥s

def sourceOf (p : Reason σ s) : Term (Op σ) (inputs s).ctx .base :=
  p.fold (fun o v => .prim (.call o.val o.property) (assemble o.val.arity v))
    (fun z => .var ((inputs s).slot z ((slots s).complete z)))

variable (l : Destination σ n) (r : Destination σ m)

theorem eval_source (p : Reason σ s) :
    (eval l.pulled (sourceOf p) (inputs s).left,eval r.pulled (sourceOf p) (inputs s).right) =
      p.fold (applyBoth l r) Subtype.val := by
  induction p with
  | leaf z => exact (inputs s).correct z _
  | node o v ih =>
    rw [FinitaryTerm.fold_node_apply,← funext ih]
    obtain ⟨⟨_,a⟩,_⟩ := o
    cases a <;> rfl

theorem run_source (p : Reason σ s) (z : Cell n m)
    (h : p.fold (applyBoth l r) Subtype.val = z) (a b : List Ty)
    (u : StackMachine.Stack (Value n) a) (v : StackMachine.Stack (Value m) b) :
    StackMachine.run (meaning l.model)
      ((StackMachine.interpreted l.images (meaning l.model) (sourceOf p)).code a)
        ((inputs s).left,u) = (z.1,u) ∧
    StackMachine.run (meaning r.model)
      ((StackMachine.interpreted r.images (meaning r.model) (sourceOf p)).code b)
        ((inputs s).right,v) = (z.2,v) := by
  rw [StackMachine.interpreted_correct,StackMachine.interpreted_correct,← h,← eval_source]
  exact ⟨rfl,rfl⟩

def recover (s : Finset (Cell n m)) (cache : Bool) (x : Cell n m) :=
  FiniteGeneration.query (enumerateLetters σ) (enumerateCells n m) (applyBoth l r) s cache x

theorem recover_iff (s : Finset (Cell n m)) (cache : Bool) (x : Cell n m) :
    (recover l r s cache x).isSome ↔ Delivers l r s x :=
  (FiniteGeneration.query_iff ..).trans (forced_iff ..)

end SquareKit.FiniteTheory.Translation.Completion
