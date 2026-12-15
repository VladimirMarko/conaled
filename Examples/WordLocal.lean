import Examples.WordCompact

/-! A request names the exact expected source and supplies one edit.
It cannot independently replace any other instruction. -/
namespace StackMachine.Wiring.Incremental.Chain
open Applications.Parallel.PrefixDAG Sparse Slots Rebinding

variable {M : Type} [Monoid M]

def Compact.adjust (s : Compact M) (p : Patch) :=
  delta s.users (s.src.rank p) (s.src.old p) ((s.src.apply p).old p)

theorem Source.checked (d : Source) (p : Patch) :
    checkOne (graph d.network) (graph (d.apply p).network) (d.rank p) :=
  checkOne_iff.mpr (d.change p)

variable [DecidableEq M]

def Compact.edit (s : Compact M) (p : Patch) :=
  let b := s.src.apply p
  let d := s.adjust p
  let i := s.src.rank p
  let u := runAt b.read (seeds s.left s.right) d false (b.middle+2-i) s.table [i]
  ({s with src := b,users := d,table := u.1},u.2)

def Compact.request (s : Compact M) (expected : Source) (p : Patch) :=
  if expected = s.src then some (s.edit p) else none

theorem Compact.accepted (s : Compact M) (expected : Source) (p : Patch) :
    (s.request expected p).isSome ↔ expected = s.src := by
  simp [request]

variable {μ : Bool → M} {s : Compact M}

theorem Correct.edit (h : Correct μ s) (p : Patch) :
    Correct μ (s.edit p).1 ∧
      (s.edit p).2.length ≤ (s.src.apply p).middle+2-s.src.rank p := by
  have hit := (s.src.apply p).old_eq p
  rw [Source.same_rank] at hit
  have dir : Exact (graph (s.src.apply p).network) (s.adjust p) :=
    h.exact.delta (s.src.change p) (s.src.old_eq p) hit
  have ok := (h.fixed.singleton (s.src.change p)).finish
    (ranked (s.src.apply p).network) dir false
  rw [size_graph] at ok
  unfold Compact.edit
  dsimp only
  rw [show (s.src.apply p).read = _ from funext (s.src.apply p).read_eq]
  exact ⟨⟨dir,ok.1,h.l,h.r⟩,ok.2⟩

inductive Action where
  | input (x y : List Bool)
  | patch (expected : Source) (p : Patch)

def step (μ : Bool → M) (s : Compact M) : Action → Compact M
  | .input x y => (rebind μ s x y).1
  | .patch d p => ((s.request d p).map Prod.fst).getD s

theorem Correct.history (h : Correct μ s) (es : List Action) :
    Correct μ (es.foldl (step μ) s) := by
  induction es generalizing s with
  | nil => exact h
  | cons a es ih =>
    rw [List.foldl_cons]
    apply ih
    cases a with
    | input x y => exact (h.rebind x y).1
    | patch d p =>
      simp only [step,Compact.request]
      split
      · exact (h.edit p).1
      · exact h

abbrev Inputs := Source × List Bool × List Bool

def follow (a : Inputs) : Action → Inputs
  | .input x y => (a.1,x,y)
  | .patch d p => if d = a.1 then (d.apply p,a.2) else a

def Compact.inputs (s : Compact M) : Inputs := (s.src,s.x,s.y)

theorem inputs_history (μ : Bool → M) (s : Compact M) (es : List Action) :
    (es.foldl (step μ) s).inputs = es.foldl follow s.inputs := by
  induction es generalizing s with
  | nil => rfl
  | cons a es ih =>
    rw [List.foldl_cons,List.foldl_cons,ih]
    congr 1
    cases a with
    | input => rfl
    | patch d p =>
      by_cases eq : d = s.src
      · subst d
        simp [step,Compact.request,Compact.inputs,follow,Compact.edit]
      · simp [step,Compact.request,Compact.inputs,follow,eq]

open SquareKit.Author

theorem answers (μ : Bool → M) (d : Source) (x y : List Bool) (es : List Action) (i : Nat) :
    let a := es.foldl follow (d,x,y)
    let z := es.foldl (step μ) (loadSource μ d x y)
    let word := binaryValue (List Bool) List.append a.1.code a.2.1 a.2.2
    z.info = measureOf μ word ∧ (z.get i).1 = word[i]? ∧
      z.get i = ((bind a.1.code a.2.1 a.2.2).fresh μ).get i := by
  let z := es.foldl (step μ) (loadSource μ d x y)
  have e : z.inputs = es.foldl follow (d,x,y) := inputs_history μ (loadSource μ d x y) es
  dsimp only
  rw [← e]
  have h := ((correct_loadSource μ d x y).history es).lookup i
  have ref := prepared μ z.x z.y z.src.code [] ()
  exact ⟨h.1.trans ref.info_eq,(congrArg Prod.fst h.2).trans (ref.get_eq i).1,h.2⟩

end StackMachine.Wiring.Incremental.Chain
