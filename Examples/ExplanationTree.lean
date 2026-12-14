import Examples.ForcedSource

/-! Check operation names, arities and seed membership again after erasing
their proofs. Only the label decoder permits the extra ternary operation. -/
namespace SquareKit.FiniteTheory.Translation.Completion
open FirstOrderCompiler

abbrev rawWidth : Option Symbol → Nat
  | none => 3
  | some a => a.arity.count

abbrev Raw := FinitaryTerm (Option Symbol) rawWidth (Nat × Nat)

variable {σ : Vocabulary} {n m : Nat} {s : Finset (Cell n m)}
abbrev LabelReason (σ : Vocabulary) (s : Finset (Cell n m)) :=
  FinitaryTerm (Option (Letter σ)) extendedWidth ↥s

def rawLeaf (z : ↥s) : Raw := .leaf (z.val.1.val,z.val.2.val)

def eraseSource (p : Reason σ s) : Raw :=
  p.fold (fun o v => .node (some o.val) v) rawLeaf

def eraseLabels (p : LabelReason σ s) : Raw :=
  p.fold (fun o v => match o with
    | none => .node none v
    | some a => .node (some a.val) v) rawLeaf

def cell? (n m : Nat) (a : Nat × Nat) : Option (Cell n m) :=
  if h : a.1 < n+1 ∧ a.2 < m+1 then some (⟨_,h.1⟩,⟨_,h.2⟩) else none

def readLeaf (s : Finset (Cell n m)) (a : Nat × Nat) : Option ↥s := do
  let z ← cell? n m a
  if h : z ∈ s then some ⟨z,h⟩ else none

def gather {X : Type} {k : Nat} (f : Fin k → Option X) : Option (Fin k → X) :=
  if h : ∀ i, (f i).isSome then some fun i => (f i).get (h i) else none

theorem gather_some {X : Type} {k : Nat} (f : Fin k → X) :
    gather (fun i => some (f i)) = some f := by simp [gather]

theorem read_leaf (x : ↥s) : readLeaf s (x.val.1.val,x.val.2.val) = some x := by
  simp [readLeaf,cell?,x.val.1.isLt,x.val.2.isLt,x.property]

def decodeSource (σ : Vocabulary) (s : Finset (Cell n m)) (p : Raw) : Option (Reason σ s) :=
  p.fold (fun o v => match o with
    | none => none
    | some a => if h : a ∈ σ then (gather v).map (.node ⟨a,h⟩) else none)
    (fun a => (readLeaf s a).map .leaf)

def decodeLabels (σ : Vocabulary) (s : Finset (Cell n m)) (p : Raw) : Option (LabelReason σ s) :=
  p.fold (fun o v => match o with
    | none => (gather v).map (.node none)
    | some a => if h : a ∈ σ then (gather v).map (.node (some ⟨a,h⟩)) else none)
    (fun a => (readLeaf s a).map .leaf)

theorem decode_source (p : Reason σ s) : decodeSource σ s (eraseSource p) = some p := by
  induction p with
  | leaf x => simp [decodeSource,eraseSource,rawLeaf,read_leaf]
  | node o v ih =>
    simp only [decodeSource,eraseSource] at *
    simp only [FinitaryTerm.fold_node_apply,dite_eq_left o.property,ih,gather_some,Option.map_some]

theorem decode_labels (p : LabelReason σ s) : decodeLabels σ s (eraseLabels p) = some p := by
  induction p with
  | leaf x => simp [decodeLabels,eraseLabels,rawLeaf,read_leaf]
  | node o v ih =>
    simp only [decodeLabels,eraseLabels] at *
    cases o with
    | none => simp only [FinitaryTerm.fold_node_apply,ih,gather_some,Option.map_some]
    | some a =>
      simp only [FinitaryTerm.fold_node_apply,dite_eq_left a.property,ih,gather_some,Option.map_some]

end SquareKit.FiniteTheory.Translation.Completion
