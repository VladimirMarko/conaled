import Applications.Containers.Composition
import Applications.Parallel.HoleCounting
import Applications.Parallel.ShapeContainer

/-! Ordered shape contexts as injections with a label for each unmarked leaf. -/
namespace Applications.Parallel.HigherChain
open Applications.Containers.Higher ShapeContainer Holes
variable {X : Type}
noncomputable section

def frame (X : Type) : (s : Shape) → (n : ℕ) → Context X s n ≃ Frame (Pos s) X n
  | s, 0 => (dataEquiv s X).trans (zero _ _)
  | s, n+1 =>
    (Equiv.sigmaCongrRight fun p =>
      (frame X (erase s p) n).trans (reindex (complement s p))).trans (step _ _ n)

theorem read_frame (s : Shape) (n : ℕ) (c : Context X s n) (x : Fin n → X) :
    read s (Holes.fill s n c x) = Containers.Higher.fill (frame X s n c) x := by
  induction n generalizing s with
  | zero => exact (fill_zero (dataEquiv s X c) x).symm
  | succ n ih =>
    obtain ⟨p,h⟩ := c
    let y := frame X (erase s p) n h
    let z := reindex (complement s p) y
    funext q
    change read s (put s p (x 0) (Holes.fill _ n h (x ∘ Fin.succ))) q =
      Containers.Higher.fill (step _ _ n ⟨p,z⟩) x q
    by_cases e : q = p
    · subst q
      rw [read_put, fill_step]
    · obtain ⟨u,rfl⟩ := exists_keep s p q e
      rw [read_keep, ih]
      exact ((fill_skip p z x (complement s p u)).trans
        (congrFun (fill_reindex (complement s p) y (x ∘ Fin.succ)) u)).symm

abbrev Parts (X : Type) (s t : Shape) (n : ℕ) :=
  Σ c : OrderedFinpartition n,
    Context (t.Data X) s c.length × ((b : Fin c.length) → Context X t (c.partSize b))

private def pieces (X : Type) (s t : Shape) (n : ℕ) :
    Parts X s t n ≃ Pieces (Pos s) (Pos t) X n :=
  Equiv.sigmaCongrRight fun c =>
    Equiv.prodCongr ((frame (t.Data X) s c.length).trans (changeLabels (dataEquiv t X)))
      (Equiv.piCongrRight fun b => frame X t (c.partSize b))

def chain (X : Type) (s t : Shape) (n : ℕ) :
    Parts X s t n ≃ Context X (s.subst t) n :=
  (pieces X s t n).trans ((compose _ _ _ _).trans
    (((frame X (s.subst t) n).trans (reindex (nested s t))).symm))

/-- The original order of the fillers is recovered through each block's embedding. -/
theorem fill_chain (s t : Shape) (n : ℕ) (z : Parts X s t n) (x : Fin n → X) :
    Holes.fill (s.subst t) n (chain X s t n z) x =
      s.join t (Holes.fill s _ z.2.1 fun b => Holes.fill t _ (z.2.2 b) (x ∘ z.1.emb b)) := by
  let k := (frame X (s.subst t) n).trans (reindex (nested s t))
  have e : reindex (nested s t) (frame X (s.subst t) n (chain X s t n z)) =
      compose (Pos s) (Pos t) X n (pieces X s t n z) := k.apply_symm_apply _
  apply (dataEquiv (s.subst t) X).injective
  funext p
  change read _ _ p = read _ _ p
  rw [read_frame, ← fill_reindex (nested s t), e, fill_compose, read_join, read_frame]
  let y := fun b => Holes.fill t _ (z.2.2 b) (x ∘ z.1.emb b)
  have u : (fun b => Containers.Higher.fill ((pieces X s t n z).2.2 b)
      (x ∘ (pieces X s t n z).1.emb b)) = (dataEquiv t X) ∘ y :=
    funext fun b => (read_frame t _ (z.2.2 b) _).symm
  rw [u]
  exact congrFun (congrFun (fill_changeLabels (dataEquiv t X)
    (frame (t.Data X) s z.1.length z.2.1) y) (nested s t p).1) (nested s t p).2

theorem count_chain (X : Type) [Finite X] (s t : Shape) (n : ℕ) :
    Nat.card (Context X (s.subst t) n) =
      ∑ c : OrderedFinpartition n, Nat.card (Context (t.Data X) s c.length) *
        ∏ b : Fin c.length, Nat.card (Context X t (c.partSize b)) := by
  let : Finite (t.Data X) := Finite.of_equiv _ (dataEquiv t X).symm
  rw [Nat.card_congr (chain X s t n).symm, Parts, Nat.card_sigma]
  simp only [Nat.card_prod, Nat.card_pi]

open Polynomial
/-- Faà di Bruno for powers at finite alphabet sizes, in any commutative semiring. -/
theorem monomial (X : Type) [Finite X] (s t : Shape) (n : ℕ) {R : Type} [CommSemiring R] :
    (derivative^[n] ((Polynomial.X : Polynomial R) ^ (s.size * t.size))).eval (Nat.card X : R) =
      ∑ c : OrderedFinpartition n,
        (derivative^[c.length] ((Polynomial.X : Polynomial R) ^ s.size)).eval ((Nat.card X : R) ^ t.size) *
        ∏ b : Fin c.length,
          (derivative^[c.partSize b] ((Polynomial.X : Polynomial R) ^ t.size)).eval (Nat.card X : R) := by
  let : Finite (t.Data X) := Finite.of_equiv _ (dataEquiv t X).symm
  rw [← Shape.size_subst, ← count_derivative X, count_chain X]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_prod, count_derivative,
    Dissection.count_data, Nat.cast_pow]

end
end Applications.Parallel.HigherChain
