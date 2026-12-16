import Applications.Incremental.Ordered.Fold

/-! A skipped product must justify skipping both children.
The input and output represent the same sequence under different weights. -/
namespace Incremental.Ordered.Segment
section
variable {A M : Type} [Monoid M] {f g : A → M} {t : Segment A M} {xs : List A}

def reweight (m : A → M) (skip : M → Bool) : Segment A M → Segment A M
  | .empty => .empty
  | .leaf a v => if skip v then .leaf a v else .leaf a (m a)
  | .node n v l r => if skip v then .node n v l r
    else (reweight m skip l).join (reweight m skip r)

theorem Represents.reweight {skip : M → Bool} (h : Represents f t xs)
    (leaf : ∀ a, skip (f a) → f a = g a)
    (down : ∀ a b, skip (a*b) → skip a ∧ skip b) :
    Represents g (t.reweight g skip) xs ∧ (skip t.effect → t.reweight g skip = t) := by
  induction h with
  | empty => exact ⟨.empty,fun _ => rfl⟩
  | leaf a =>
    simp only [Segment.reweight,effect]
    split
    · rename_i e
      exact ⟨by rw [leaf a e]; exact .leaf a,fun _ => rfl⟩
    · exact ⟨.leaf a,by simp_all⟩
  | @join l r xs ys hl hr il ir =>
    have p := Represents.join il.1 ir.1
    change Represents g (if skip (l.effect*r.effect) then l.join r else _) _ ∧
      (skip (l.effect*r.effect) → _)
    split
    · rename_i e
      obtain ⟨x,y⟩ := down _ _ e
      rw [il.2 x,ir.2 y] at p
      exact ⟨p,fun _ => by simp [Segment.join,Segment.reweight,e]⟩
    · exact ⟨p,by simp_all⟩
end

variable {A M N : Type} [Monoid M] [Monoid N] (φ : M →* N)

def project : Segment A M → Segment A N
  | .empty => .empty
  | .leaf a u => .leaf a (φ u)
  | .node n u l r => .node n (φ u) (project l) (project r)

theorem project_effect (t : Segment A M) :
    (t.project φ).effect = φ t.effect := by
  cases t with
  | empty => exact (map_one φ).symm
  | leaf | node => rfl

theorem project_size (t : Segment A M) :
    (t.project φ).size = t.size := by cases t <;> rfl

theorem Represents.project {f : A → M} {g : A → N} {t : Segment A M} {xs : List A}
    (h : Represents f t xs) (point : ∀ a, φ (f a) = g a) :
    Represents g (t.project φ) xs := by
  induction h with
  | empty => exact .empty
  | leaf a => simp only [Segment.project,point]; exact .leaf _
  | join _ _ l r =>
    simpa only [Segment.join,Segment.project,map_mul,project_size,project_effect] using Represents.join l r
end Incremental.Ordered.Segment
