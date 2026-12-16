import Resolve

namespace Passage
open SquareKit SquareKit.Internal.DependentJudgments.Contextual
open SquareKit.Internal.DependentJudgments.Contextual.Reference

variable {L P : Type} {c : Chart P L} {scope : List String}

structure Visit (L : Type) where
  label : L
  begins : Option String
  deriving DecidableEq, Repr

def Action.inspect : Action L → List (Visit L)
  | .single a => [⟨a, none⟩]
  | .via f a b => [⟨a, some f⟩, ⟨b, none⟩]

def visits (src : List (Line P L)) := src.flatMap fun l => l.action.inspect

theorem labels_eq (src : List (Line P L)) :
    (visits src).map Visit.label = src.flatMap fun l => l.action.labels := by
  induction src with
  | nil => rfl
  | cons l rest ih =>
    rw [visits, List.flatMap_cons, List.map_append, List.flatMap_cons]
    rw [visits] at ih
    rw [ih]
    cases l.action <;> rfl

structure Request (L : Type) where
  order : List L
  index : Nat
  selected : Visit L

def Checks (goal : Request L) (start stop : P) (c : Chart P L)
    (scope : List String) (src : List (Line P L)) : Prop :=
  c.Reads scope start src stop ∧
  src.flatMap (fun l => l.action.labels) = goal.order ∧
  (visits src)[goal.index]? = some goal.selected

def check [DecidableEq P] [DecidableEq L] (goal : Request L) (start stop : P)
    (c : Chart P L) (scope : List String) (src : List (Line P L)) : Bool :=
  decide (c.resolve scope start src = some stop ∧
    (visits src).map Visit.label = goal.order ∧
    (visits src)[goal.index]? = some goal.selected)

variable {start stop : P} {goal : Request L} {src : List (Line P L)}

theorem check_iff [DecidableEq P] [DecidableEq L] :
    check goal start stop c scope src ↔ Checks goal start stop c scope src := by
  simp only [check, decide_eq_true_eq, Chart.resolve_iff, labels_eq, Checks]

variable {V : Type} {Ξ : List (Declaration V)} {Γ A B u : Expression V}

noncomputable def certify [DecidableEq P] [DecidableEq L]
    (d : Assignment Ξ Γ A B c)
    (h : check goal start stop c scope src)
    (hu : Derives Ξ (.has (.tm Γ (d.fiber start)) u)) :
    Derives Ξ (.has (.tm Γ (d.fiber stop)) (d.expand u goal.order)) :=
  let ok := check_iff.mp h
  d.derive _ (ok.2.1 ▸ ok.1.flatten) hu
end Passage
