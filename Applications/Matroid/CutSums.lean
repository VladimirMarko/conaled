import Applications.Matroid.ColumnReduction

/-! # Comparing cut charges on a segment of a label order -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.CutBlocks
open ColumnReduction
variable {E B : Type*} (tag : E → B) (d : Set E → ℕ)

/-- Once a class straddles the cut, changing only that class cannot hurt. -/
def Split : Prop :=
  ∀ (b : B) (S T : Set E), (∃ x ∈ S, tag x = b) → (∃ y ∉ S, tag y = b) →
    (∀ e, tag e ≠ b → (e ∈ T ↔ e ∈ S)) → d T ≤ d S

/-- Charge each cut immediately before (or, with `post`, after) a label
of the first list. The second list stays on the right throughout. -/
def segment (f : Set E → ℕ) (post : Bool) : List E → List E → ℕ
  | [], _ => 0
  | x :: xs, ys =>
    f (labels (if post then xs ++ ys else x :: (xs ++ ys))) + segment f post xs ys

variable (f : Set E → ℕ) (post : Bool)

theorem segment_append (xs ys zs : List E) :
    segment f post (xs ++ ys) zs = segment f post xs (ys ++ zs) + segment f post ys zs := by
  induction xs <;> simp [segment, *,Nat.add_assoc]

theorem shift (xs ys : List E) :
    segment f false xs ys + f (labels ys) =
      f (labels (xs ++ ys)) + segment f true xs ys := by
  induction xs <;> simp [segment,Nat.add_assoc, *]

theorem segment_le {xs ys zs : List E} (hn : xs.Nodup)
    (h : ∀ t : List E, t ⊆ xs → (∃ x ∈ xs, x ∈ t ↔ post = false) →
      f (labels (t ++ ys)) ≤ f (labels (t ++ zs))) :
    segment f post xs ys ≤ segment f post xs zs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp hn
    rw [segment,segment]
    refine Nat.add_le_add ?_ (ih hd ?_)
    · cases post
      · exact h (a :: xs) (by exact fun _ hm => hm) ⟨a,by simp,by simp⟩
      exact h xs (by simp) ⟨a,by simp,by simp [ha]⟩
    · rintro t ht ⟨x,hx,he⟩
      exact h t (fun _ hm => List.mem_cons_of_mem _ (ht hm))
        ⟨x,List.mem_cons_of_mem _ hx,he⟩

theorem segment_perm (xs : List E) {ys zs : List E} (hp : ys.Perm zs) :
    segment f post xs ys = segment f post xs zs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [segment,segment,ih]
    have he (as : List E) : labels (as ++ ys) = labels (as ++ zs) :=
      Set.ext fun _ => (hp.append_left as).mem_iff
    cases post
    · exact congrArg (fun s => f s + _) (he (x :: xs))
    exact congrArg (fun s => f s + _) (he xs)

/-- One permutation works for every monotone charge, including thresholds. -/
structure Improves (xs ys : List E) : Prop where
  perm : xs.Perm ys
  le : ∀ g : ℕ → ℕ, Monotone g → segment (g ∘ d) false xs [] ≤ segment (g ∘ d) false ys []

theorem Improves.trans {xs ys zs : List E} (h : Improves d xs ys) (k : Improves d ys zs) :
    Improves d xs zs :=
  ⟨h.perm.trans k.perm,fun g hg => (h.le g hg).trans (k.le g hg)⟩

end Applications.Matroid.CutBlocks
