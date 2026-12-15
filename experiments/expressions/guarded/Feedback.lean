import SquareKit.GuardedStreamExecution

/-! Pointwise operations and solved references as parameters of finite stream bodies. -/
set_option autoImplicit false
set_option warningAsError true

namespace Feedback
open SquareKit.GuardedStreams SquareKit.GuardedStreamCompiler

variable {A B : Type}

abbrev Code (A : Type) := Body A Empty (Stream A) (A → A) (A → A → A)

def lift (f : A → B) (s : Stream A) : Stream B := f ∘ s

theorem causal (f : A → B) : Causal (lift f) :=
  fun n _ _ h => congrArg f (h n (Nat.le_refl n))

def semantics (A : Type) : Meaning A Empty (Stream A) (A → A) (A → A → A) A where
  constant := id
  parameter := Empty.elim
  reference := id
  operation := lift
  causal := causal
  binary := id

def result (t : Code A) (h : guarded t = true) (seed : A) : Stream A :=
  solution _ (semantics A) (functionSound _) t h seed

theorem solves (t : Code A) (h : guarded t = true) (seed : A) :
    result t h seed = denote (semantics A) t (result t h seed) :=
  solution_fixed _ _ (functionSound _) t h seed

theorem agrees (t : Code A) (h : guarded t = true) (seed : A) (s : Stream A)
    (eq : s = denote (semantics A) t s) : result t h seed = s :=
  solution_meaning _ _ (functionSound _) t h seed s eq

theorem recurrence (x : A) (f : A → A) (s : Stream A) :
    s = denote (semantics A) (.delay x (.app f .recur)) s ↔
      s 0 = x ∧ ∀ n, s (n+1) = f (s n) := by
  constructor
  · intro h
    exact ⟨congrFun h 0, fun n => congrFun h (n + 1)⟩
  · rintro ⟨init, step⟩
    funext n
    cases n with
    | zero => exact init
    | succ n => exact step n

/-- Reuse the same trajectory square as a direct coalgebra that emits its state. -/
theorem from_step (x : A) (f : A → A) (s : Stream A) (start : s 0 = x)
    (step : ∀ i, (s i, f (s i)) = (s i, s (i+1))) :
    s = denote (semantics A) (.delay x (.app f .recur)) s :=
  (recurrence x f s).mpr ⟨start, fun i => (congrArg Prod.snd (step i)).symm⟩

def Cross (x : A × B) (l : B → A) (r : A → B) (u : Stream A) (v : Stream B) : Prop :=
  (u 0 = x.1 ∧ v 0 = x.2) ∧
    (∀ n, u (n+1) = l (v n)) ∧ (∀ n, v (n+1) = r (u n))

theorem projected (x : A × B) (l : B → A) (r : A → B) (s : Stream (A × B)) :
    s = denote (semantics (A × B))
        (.delay x (.app (fun p => (l p.2, r p.1)) .recur)) s ↔
      Cross x l r (lift Prod.fst s) (lift Prod.snd s) := by
  rw [recurrence]
  constructor
  · rintro ⟨start, step⟩
    exact ⟨⟨congrArg Prod.fst start, congrArg Prod.snd start⟩,
      fun n => congrArg Prod.fst (step n), fun n => congrArg Prod.snd (step n)⟩
  · rintro ⟨⟨a,b⟩,left,right⟩
    exact ⟨Prod.ext a b, fun n => Prod.ext (left n) (right n)⟩
end Feedback

namespace Feedback
open SquareKit.GuardedStreams SquareKit.GuardedStreamCompiler

variable {A B : Type}

theorem cross_unique (x : A × B) (l : B → A) (r : A → B) :
    ∃! p : Stream A × Stream B, Cross x l r p.1 p.2 := by
  let t : Code (A × B) := .delay x (.app (fun p => (l p.2, r p.1)) .recur)
  let s := result t rfl x
  refine ⟨(lift Prod.fst s, lift Prod.snd s), (projected x l r s).mp (solves t rfl x), ?_⟩
  intro p hp
  let z := fun n => (p.1 n, p.2 n)
  have eq : s = z := agrees t rfl x z ((projected x l r z).mpr hp)
  exact congrArg (fun u => (lift Prod.fst u, lift Prod.snd u)) eq.symm

/-- Fold the first n coefficients of a previously solved reference. -/
theorem accumulated (s : Stream Nat) (seed : Nat) :
    result (.delay 0 (.zip Nat.add (.ref s) .recur)) rfl seed =
      fun n => ((List.range n).map s).sum := by
  apply agrees
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change ((List.range (n+1)).map s).sum = s n + ((List.range n).map s).sum
    rw [List.range_succ, List.map_append, List.sum_append, Nat.add_comm]
    rfl

def cycle : Code (Nat × Nat) := .app Prod.swap .recur

theorem cycle_rejected : guarded cycle = false := rfl

theorem alternatives :
    ∃ s t, s ≠ t ∧ s = denote (semantics _) cycle s ∧ t = denote (semantics _) cycle t := by
  refine ⟨fun _ => (0,0), fun _ => (1,1), ?_, rfl, rfl⟩
  intro e
  exact Nat.zero_ne_one (congrArg Prod.fst (congrFun e 0))

theorem instantaneous : ¬ Guarded (denote (semantics _) cycle) := by
  intro g
  obtain ⟨s,t,ne,hs,ht⟩ := alternatives
  exact ne ((unique g (0,0) s hs).trans (unique g (0,0) t ht).symm)

def ignore : Code Nat := .app (fun _ => 7) .recur

theorem conservative : guarded ignore = false ∧ Guarded (denote (semantics Nat) ignore) :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

end Feedback
