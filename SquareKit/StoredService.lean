import SquareKit.FiniteService

/-! Save a finite service between two batches without requiring every physical record to be canonical. -/
namespace SquareKit.FiniteService
universe u v w z r
variable {S : Type u} {T : Type v} {I : Type w} {O : Type z} {R : Type r}

theorem run_append (p : Step S I O) (s : S) (xs ys : List I) :
    run p s (xs ++ ys) =
      let a := run p s xs
      let b := run p a.2 ys
      (a.1 ++ b.1, b.2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,run,ih]

variable (save : T → R) (restore : R → T) (q : Step T I O)

def stored (r : R) (xs : List I) :=
  Prod.map id save (run q (restore r) xs)

theorem stored_append (roundTrip : Function.LeftInverse restore save)
    (r : R) (xs ys : List I) :
    stored save restore q r (xs ++ ys) =
      let a := stored save restore q r xs
      let b := stored save restore q a.2 ys
      (a.1 ++ b.1, b.2) := by
  unfold stored
  rw [run_append]
  simp only [Prod.map,id_eq,roundTrip _]

theorem stored_cuts {p : Step S I O} {f : S → T} (h : Square p q f)
    {r : R} {s : S} (migrated : restore r = f s) (xs ys : List I)
    (roundTrip : Function.LeftInverse restore save) :
    (let a := stored save restore q r xs
     let b := stored save restore q a.2 ys
     (a.1 ++ b.1, b.2)) =
      Prod.map id (save ∘ f) (run p s (xs ++ ys)) := by
  rw [← stored_append save restore q roundTrip,stored,migrated,cuts h]
  rfl

end SquareKit.FiniteService
