import Applications.FRP.FiniteSumReactive

namespace Surfaces
open FRPSpec.FiniteSum Progress.Feedback

abbrev Input := Sum Bool Bool
abbrev Step := Bool → Input → Bool × Bool

/-- Independent Lean client. -/
def original : Step := fun s x => (s, x.elim (· ^^ s) (!·))

-- Proof irrelevance is a property of this source, never a backend premise.
theorem forget {α : Type} (x : α) (h : x = x) : h = rfl := rfl

abbrev port := Ty.sum .bool .bool

private def cell {Γ : Context} (v : Bool × Bool) : Term Γ (.prod .bool .bool) :=
  .pair (.constant v.1) (.constant v.2)

private def branch (f : Bool → Bool → Bool × Bool) :
    Term [.bool, port, .bool] (.prod .bool .bool) :=
  .caseE (.test (.var (.there (.there .here))))
    (.caseE (.test (.var (.there .here))) (cell (f false false)) (cell (f false true)))
    (.caseE (.test (.var (.there .here))) (cell (f true false)) (cell (f true true)))

def build (f : Step) (seed : Bool) : Source port .bool .bool :=
  ⟨.constant seed, .caseE (.var .here)
    (branch fun s x => f s (.inl x)) (branch fun s x => f s (.inr x))⟩

theorem realizes (f : Step) (seed : Bool) : (build f seed).meaning.mealy = f := by
  funext s x
  cases x with
  | inl b | inr b => cases s <;> cases b <;> rfl

/-- Every accepted encoding, including the empty chunk and its retained seed. -/
theorem transfer (client table : Step) (agree : client = table) (seed : Bool)
    (xs : List Input) (raw : List (Bits port))
    (valid : List.Forall₂ (fun x bits => decode port bits = some x) xs raw) :
    let p := (build table seed).program
    let result := run p.machine.mealy p.initial raw
    List.Forall₂ (fun x bits => decode .bool bits = some x) (run client seed xs).1 result.1 ∧
      decode .bool result.2 = some (run client seed xs).2 := by
  have h := (build table seed).run_correct xs raw valid
  rw [realizes] at h
  rw [agree]
  exact h

def execute (f : Step) (seed : Bool) (xs : List Input) : List Bool :=
  let p := (build f seed).program
  let result := run p.machine.mealy p.initial (xs.map (encode (a := port)))
  result.1 ++ [result.2]

/-- The Agda view appends the final state, even for an empty chunk. -/
theorem flattened (client table : Step) (agree : client = table) (seed : Bool)
    (xs : List Input) :
    execute table seed xs = (run client seed xs).1 ++ [(run client seed xs).2] := by
  have h := transfer client table agree seed xs _ (Source.encoded_inputs (a := port) xs)
  have same : ∀ {ys zs : List Bool},
      List.Forall₂ (fun y z => decode .bool z = some y) ys zs → zs = ys := by
    intro ys zs rel
    symm
    rw [← List.forall₂_eq_eq_eq]
    exact rel.imp fun _ _ e => ((decode_iff .bool _ _).mp e).symm
  exact congrArg₂ List.append (same h.1)
    (congrArg (fun b => [b]) ((decode_iff .bool _ _).mp h.2))

end Surfaces
