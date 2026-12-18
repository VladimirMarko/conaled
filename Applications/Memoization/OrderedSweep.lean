/-! # Replacing a fresh table by an ordered vector update

The proof concerns the values of pure reads. A runtime can still
copy a shared vector at the first write.
-/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Memoization.OrderedSweep
universe u
variable {α : Type u} {r : Nat}

def sweep (f : Fin r → Vector α r → α) (x : Vector α r) :=
  (List.finRange r).foldl (fun y i => y.set i.val (f i y) i.isLt) x

/-- Earlier entries may have changed arbitrarily before step i. -/
def Safe (f : Fin r → Vector α r → α) (x : Vector α r) (spec : Fin r → α) :=
  ∀ i y, (∀ j, i ≤ j → y.get j = x.get j) → f i y = spec i

private theorem read_write (y : Vector α r) (i j : Fin r) (a : α) :
    (y.set i.val a i.isLt).get j = if i.val = j.val then a else y.get j := by
  change (y.set i.val a i.isLt)[j.val] = _
  rw [Vector.getElem_set]
  rfl

theorem sweep_eq {f : Fin r → Vector α r → α} {x : Vector α r} {spec : Fin r → α}
    (h : Safe f x spec) : sweep f x = Vector.ofFn spec := by
  suffices ∀ (is : List (Fin r)), is.Pairwise (· < ·) → ∀ y : Vector α r,
      (∀ i ∈ is, ∀ j, i ≤ j → y.get j = x.get j) →
      (∀ j, j ∉ is → y.get j = spec j) →
      is.foldl (fun z i => z.set i.val (f i z) i.isLt) y = Vector.ofFn spec from
    this _ (List.pairwise_lt_finRange r) x (fun _ _ _ _ => rfl) (fun j hj => absurd (List.mem_finRange j) hj)
  intro is
  induction is with
  | nil =>
    intro _ y _ hy
    ext i hi
    simpa [Vector.get] using hy ⟨i,hi⟩ (by simp)
  | cons i is ih =>
    intro hp y hy hz
    obtain ⟨hlt,hp⟩ := List.pairwise_cons.mp hp
    have he := h i y (hy i (List.mem_cons_self ..))
    rw [List.foldl_cons]
    apply ih hp
    · intro l hl j hj
      have := hlt l hl
      simpa only [read_write,ite_eq_right (show i.val ≠ j.val by omega)] using
        hy l (List.mem_cons_of_mem _ hl) j hj
    intro j hj
    by_cases e : j = i
    · subst j; rw [read_write,ite_eq_left rfl,he]
    simpa only [read_write,ite_eq_right (show i.val ≠ j.val by omega)] using hz j (by simp [e,hj])

end Applications.Memoization.OrderedSweep
