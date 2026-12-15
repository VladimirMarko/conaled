module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.FixedPoints

/-! Ascend from a certified lower bound. A strict rank bounds the
number of changes, with a final round to test stability. -/
@[expose] public section
namespace Incremental.Growth

variable {X L : Type} [DecidableEq X] [CompleteLattice L]

def Seed (g : L →o L) (x : L) := x ≤ g x ∧ x ≤ g.lfp

theorem growth {f g : L →o L} (h : f ≤ g) : Seed g f.lfp :=
  ⟨f.map_lfp.ge.trans (h _), OrderHom.lfp.monotone h⟩

theorem advance {g : L →o L} {x : L} (h : Seed g x) : Seed g (g x) :=
  ⟨g.monotone h.1, g.map_le_lfp h.2⟩

/-- The caller chooses what to count. The convergence proof only inspects
the answer, so it needs no laws on the counters. -/
structure Round (X W : Type) where
  answer : X
  work : W

structure Run (X W : Type) extends Round X W where
  rounds : Nat

variable {W : Type} [Zero W] [Add W]

def iterate (step : X → Round X W) : Nat → X → Run X W
  | 0,x => ⟨⟨x,0⟩,0⟩
  | fuel+1,x =>
    let a := step x
    if a.answer = x then ⟨a,1⟩
    else
      let b := iterate step fuel a.answer
      ⟨⟨b.answer,a.work + b.work⟩,b.rounds+1⟩

theorem iterate_spec {g : L →o L} (read : X → L) (inj : Function.Injective read)
    (step : X → Round X W) (law : ∀ x, read (step x).answer = g (read x))
    (rank : L → Nat) (strict : StrictMono rank) {n : Nat} (limit : ∀ x, rank x ≤ n)
    (fuel : Nat) (x : X) (seed : Seed g (read x)) (enough : n < rank (read x) + fuel) :
    read (iterate step fuel x).answer = g.lfp ∧ (iterate step fuel x).rounds ≤ fuel := by
  induction fuel generalizing x with
  | zero => exact False.elim ((Nat.not_lt_of_le (limit _)) enough)
  | succ k ih =>
    simp only [iterate]
    split
    · rename_i e
      have eq := law x
      rw [e] at eq
      exact ⟨(congrArg read e).trans (seed.2.antisymm (g.lfp_le eq.ge)),
        Nat.succ_le_succ (Nat.zero_le _)⟩
    · rename_i ne
      have rise := strict (lt_of_le_of_ne seed.1 (fun h => ne (inj ((law x).trans h.symm))))
      have next := advance seed
      rw [← law] at next rise
      obtain ⟨e,b⟩ := ih _ next (by omega)
      exact ⟨e,Nat.succ_le_succ b⟩

/-- Finite powersets need no graph-specific rank. -/
theorem iterate_set {ι : Type} [Fintype ι] {g : Set ι →o Set ι}
    (read : X → Set ι) (inj : Function.Injective read)
    (step : X → Round X W) (law : ∀ x, read (step x).answer = g (read x))
    (x : X) (seed : Seed g (read x)) :
    let r := iterate step (Fintype.card ι + 1) x
    read r.answer = g.lfp ∧ r.rounds ≤ Fintype.card ι + 1 :=
  iterate_spec (n := Fintype.card ι) read inj step law Set.ncard Set.ncard_strictMono
    (fun s => by simpa using Set.ncard_le_card s) (Fintype.card ι + 1) x seed (by omega)

end Incremental.Growth
