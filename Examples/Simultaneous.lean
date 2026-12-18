import SquareKit.Simultaneous
import SquareKit.SelectedFeedback
import Applications.Progress.Streams
import Examples.IndexedPartialComputation

/-! A mutual clock and a two-stage certificate loop. -/
namespace Examples.Simultaneous
open SquareKit GuardedStreams Progress

variable {A B : Type}

/-- Both registers read the previous tick. -/
def tick (p : A → A) (z : A × A) : A × A := (z.2, p z.1)

def network (p : A → A) (a : A) (s : Stream (A × A)) :=
  cons (a,a) (tick p ∘ s)

theorem delayed (p : A → A) (a : A) : Guarded (network p a) := by
  intro n s t e
  cases n with
  | zero => rfl
  | succ n => exact congrArg (tick p) (e n (Nat.lt_succ_self _))

def clock (p : A → A) (a : A) := nested (network p a) a a

theorem clock_eq (p : A → A) (a : A) :
    clock p a = network p a (clock p a) := by
  unfold clock
  rw [decompose (delayed p a)]
  exact solve_fixed (delayed p a) _

theorem feedback (p : A → A)
    (w : FunctionFeedback.Witness (fun z : A × Stream (A × A) =>
      (z.2, network p z.1 z.2))) :
    FunctionFeedback.trace _ w = clock p := by
  funext a
  have h := (w a).2.property
  exact (congrArg Prod.fst h).symm.trans
    ((unique (delayed p a) (a,a) _ (congrArg Prod.snd h).symm).trans
      (decompose (delayed p a) a a).symm)

def machine (p : A → A) : Coalgebra (A × A) (A × A) := fun z => (z, tick p z)

theorem delivers (p : A → A) (a : A) (i n : Nat) :
    Delivers (guarded (machine p)) (clock p a i)
      ((List.range n).map fun j => clock p a (i+j)) (clock p a (i+n)) n := by
  induction n generalizing i with
  | zero => exact .nil _
  | succ n ih =>
    have e : clock p a (i+1) = tick p (clock p a i) := congrFun (clock_eq p a) (i+1)
    have first : Evaluates (guarded (machine p)) (clock p a i)
        (clock p a i, clock p a (i+1)) 1 := .done (by rw [e]; rfl)
    simpa [List.range_succ_eq_map, Function.comp_def, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using Delivers.cons first (ih (i+1))

theorem change (p : A → A) (q : B → B) (k : A → B)
    (h : ∀ x, k (p x) = q (k x)) (a : A) :
    Prod.map k k ∘ clock p a = clock q (k a) := by
  apply map_nested (delayed p a) (delayed q (k a))
  intro s
  funext n
  cases n with
  | zero => rfl
  | succ n => exact Prod.ext rfl (h _)

theorem change_twice {C : Type} (p : A → A) (q : B → B) (r : C → C)
    (k : A → B) (l : B → C) (h : ∀ x, k (p x) = q (k x))
    (e : ∀ y, l (q y) = r (l y)) (a : A) :
    Prod.map (l ∘ k) (l ∘ k) ∘ clock p a = clock r (l (k a)) :=
  change p r (l ∘ k) (fun x => (congrArg l (h x)).trans (e _)) a

theorem parity (a i n : Nat) :
    Delivers (guarded (machine Bool.not))
      (Prod.map Nat.bodd Nat.bodd (clock Nat.succ a i))
      ((List.range n).map fun j => Prod.map Nat.bodd Nat.bodd (clock Nat.succ a (i+j)))
      (Prod.map Nat.bodd Nat.bodd (clock Nat.succ a (i+n))) n := by
  have h := congrFun (change Nat.succ Bool.not Nat.bodd Nat.bodd_succ a)
  simp only [Function.comp_apply] at h
  simp only [h]
  exact delivers _ _ _ _

example : unfold (machine Nat.succ) (0,0) 5 = [(0,0),(0,1),(1,1),(1,2),(2,2)] := rfl

theorem instant_impossible (x y : Bool) : (x,y) ≠ tick Bool.not (x,y) := by
  cases x <;> cases y <;> decide

end Examples.Simultaneous

noncomputable section
namespace Examples.CertificateLoop
open OmegaCompletePartialOrder SelectedFixedPoint IndexedPartialComputation

variable {X : Type*} [OmegaCompletePartialOrder X]

def relay : X × X →𝒄 X := .ofFun Prod.fst

def worker (f : X →𝒄 X) : X × X →𝒄 X := f.comp (.ofFun Prod.snd)

variable [OrderBot X]

theorem collapse (f : X →𝒄 X) : outer (worker f) relay = f := by
  ext x
  exact congrArg f (inner_fixed (relay (X := X)) x).symm

/-- One extra relay in the recursive path changes the approximation schedule. -/
theorem stages (f : X →𝒄 X) :
    solution (coupled (worker f) relay) = (solution f, solution f) := by
  rw [decompose, collapse]
  exact Prod.ext rfl (inner_fixed relay (solution f)).symm

variable {P Q R : Type*}

theorem selected (e : P → Bool) (s : P → Nat) :
    solution (coupled (worker (functional e s)) relay) =
      (meaning e s, meaning e s) := by rw [stages, solution_eq_meaning]

/-- Reindex both registers, including the recursive certificate. -/
theorem change_family (s : P → Nat) (u : Q → P) (e : P → Bool) :
    let k := reindex s u
    Prod.map k k (solution (coupled (worker (functional e s)) relay)) =
      solution (coupled (worker (functional (e ∘ u) (s ∘ u))) relay) := by
  let k := reindex s u
  let m : State s × State s →𝒄 State (s ∘ u) × State (s ∘ u) :=
    .ofFun (fun z => (k z.1, k z.2)) (Prod.ωScottContinuous.prodMk
      (k.ωScottContinuous.comp Prod.ωScottContinuous_fst)
      (k.ωScottContinuous.comp Prod.ωScottContinuous_snd))
  dsimp only
  rw [decompose, decompose]
  exact map_decomposition (fun a => worker (functional a s)) (fun _ => relay)
    (fun a => worker (functional a (s ∘ u))) (fun _ => relay)
    (fun a => a ∘ u) m rfl (fun _ _ => rfl) e

theorem successive (e : P → Bool) (s : P → Nat) (u : Q → P) (v : R → Q) :
    let z := solution (coupled (worker (functional e s)) relay)
    reindex (s ∘ u) v (reindex s u z.1) =
      (solution (coupled (worker (functional (e ∘ u ∘ v) (s ∘ u ∘ v))) relay)).1 := by
  dsimp only
  rw [stages, stages]
  exact (reindex_comp s u v _).trans (reindex_solution e s (u ∘ v))

/-- Instantaneous swapping admits every diagonal. Selecting a successful
witness satisfies both equations but disagrees with least feedback. -/
theorem extra (n : Nat) :
    let f := coupled (worker (ContinuousHom.id (α := Part Nat))) relay
    let z := (Part.some n, Part.some n)
    f z = z ∧ solution f ≠ z := by
  refine ⟨rfl, ?_⟩
  rw [stages]
  intro h
  have b : solution (ContinuousHom.id (α := Part Nat)) = ⊥ :=
    bot_unique (solution_le _ le_rfl)
  exact Part.none_ne_some n (b.symm.trans (congrArg Prod.fst h))

end Examples.CertificateLoop
end
