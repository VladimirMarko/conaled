import Examples.BranchingBound

/-! All small tests can pass while the combined witness is impossible. -/
namespace Branching.Tags
set_option autoImplicit false
set_option warningAsError true

abbrev Tag (k : Nat) := Fin (k+1)
abbrev Atom (k : Nat) := Bool ⊕ Tag k

variable {k : Nat} {V : Type}

def target : Atom k → Atom k
  | .inl _ => .inl false
  | .inr _ => .inl true

def mark (j : Tag k) : Atom k → Atom k
  | .inl _ => .inl false
  | .inr i => .inl (decide (i ≠ j))

def meet (x y : Atom k) : Atom k :=
  .inl (decide (x = .inl true ∧ y = .inl true))

def model (k : Nat) : Model (Tag k) (Atom k) where
  change := mark
  combine := meet
  inspect f := .inl (decide (f = target))

inductive Shape : (Atom k → Atom k) → Prop
  | fixed (v) : Shape (fun _ => v)
  | input : Shape id
  | mask {f : Atom k → Atom k} (bits : ∀ x, ∃ b, f x = .inl b)
      (miss : ∃ i, f (.inr i) ≠ .inl true) : Shape f

theorem Shape.change {f : Atom k → Atom k} (h : Shape f) (i : Tag k) :
    Shape (fun x => mark i (f x)) := by
  cases h with
  | fixed v => exact .fixed _
  | input =>
    refine .mask (fun x => ?_) ⟨i,by simp [mark]⟩
    cases x <;> exact ⟨_,rfl⟩
  | @mask f bits _ =>
    have e : (fun x => mark i (f x)) = (fun _ => .inl false) := by
      funext x
      obtain ⟨b,eq⟩ := bits x
      rw [eq]; rfl
    rw [e]
    exact .fixed _

theorem Shape.all {f : Atom k → Atom k} (h : Shape f)
    (all : ∀ i, f (.inr i) = .inl true) : f = fun _ => .inl true := by
  cases h with
  | fixed v => exact funext fun _ => all 0
  | input => cases all 0
  | mask _ miss =>
    obtain ⟨i,ne⟩ := miss
    exact (ne (all i)).elim

theorem Shape.pair {f g : Atom k → Atom k} (h : Shape f) (j : Shape g) :
    Shape (fun x => meet (f x) (g x)) := by
  by_cases miss : ∃ i, meet (f (.inr i)) (g (.inr i)) ≠ .inl true
  · exact .mask (fun x => ⟨_,rfl⟩) miss
  simp [meet] at miss
  rw [h.all (fun i => (miss i).1), j.all (fun i => (miss i).2)]
  exact .fixed _

theorem Shape.reject {f : Atom k → Atom k} (h : Shape f) :
    (model k).inspect f = .inl false := by
  have ne : f ≠ target := by
    intro e
    subst f
    have bad := congrFun (h.all (fun _ => rfl)) (.inl false)
    cases bad
  simp [model,ne]

theorem shape (t : Term (Tag k) V) (e : Atom k → V → Atom k)
    (he : ∀ v, Shape (fun x => e x v)) :
    Shape (fun x => (model k).eval (e x) t) := by
  induction t with
  | var v => exact he v
  | @app V s xs ih =>
    have lower (i : Fin 0 ⊕ V) : Shape (fun x => Sum.elim Fin.elim0 (e x) i) := by
      cases i with
      | inl j => exact j.elim0
      | inr v => exact he v
    cases s with
    | change j => exact (ih (0 : Fin 1) (fun x => Sum.elim Fin.elim0 (e x)) lower).change j
    | binary =>
      exact (ih (0 : Fin 2) (fun x => Sum.elim Fin.elim0 (e x)) lower).pair
        (ih (1 : Fin 2) (fun x => Sum.elim Fin.elim0 (e x)) lower)
    | inspect =>
      have g (x : Atom k) : Shape (fun y =>
          (model k).eval (Sum.elim (fun _ : Fin 1 => y) (e x)) (xs (0 : Fin 1))) := by
        apply ih (0 : Fin 1) (fun y => Sum.elim (fun _ : Fin 1 => y) (e x))
        intro v
        cases v with
        | inl => exact .input
        | inr => exact .fixed _
      exact (funext fun x => (g x).reject).symm ▸
        (Shape.fixed (.inl false : Atom k))

end Branching.Tags

namespace Branching.Tags
set_option autoImplicit false
set_option warningAsError true

variable {k : Nat} {V : Type}

def unit (k : Nat) : Model (Tag k) Unit where
  change _ := id
  combine _ _ := ()
  inspect _ := ()

def safe (x : Atom k) (_ : Unit) := x = .inl false

theorem zero (t : Term (Tag k) V) (e : V → Atom k) (he : ∀ v, e v = .inl false) :
    (model k).eval e t = .inl false := by
  induction t with
  | var v => exact he v
  | @app V s xs ih =>
    have lower (i : Fin 0 ⊕ V) : Sum.elim Fin.elim0 e i = .inl false := by
      cases i with
      | inl j => exact j.elim0
      | inr v => exact he v
    cases s with
    | change j => exact congrArg (mark j) (ih (0 : Fin 1) _ lower)
    | binary =>
      exact congrArg₂ meet (ih (0 : Fin 2) _ lower) (ih (1 : Fin 2) _ lower)
    | inspect =>
      apply Shape.reject
      apply shape (xs (0 : Fin 1)) (fun y => Sum.elim (fun _ : Fin 1 => y) e)
      intro v
      cases v with
      | inl => exact .input
      | inr => exact .fixed _

theorem transfer : AllDepths safe (model k) (unit k) :=
  fun _ e _ he t => zero t e he

theorem wrong : ¬ safe ((model k).inspect target) ((unit k).inspect id) := by
  simp [safe,model]

theorem small (p : Fin k → Atom k) :
    ∃ j, ∀ i, mark j (p i) = target (p i) := by
  let f : Fin k → Tag k := fun i => Sum.elim (fun _ => 0) id (p i)
  have ne : ¬ Function.Surjective f := by
    intro h
    have := Fintype.card_le_of_surjective f h
    simp [Tag] at this
  unfold Function.Surjective at ne
  push Not at ne
  obtain ⟨j,miss⟩ := ne
  refine ⟨j,fun i => ?_⟩
  cases h : p i with
  | inl => rfl
  | inr z =>
    have nz : z ≠ j := by simpa [f,h] using miss i
    simp [target,mark,nz]

def claim (k : Nat) : Fin k × Atom k × Unit → Atom k × Unit :=
  fun x => (target x.2.1,())

theorem spurious (s : Set (Column k (Atom k) Unit)) :
    Generated (model k) (unit k) k (s,project (model k) (unit k) (claim k)) := by
  apply Generated.bind
  intro p
  obtain ⟨j,h⟩ := small (fun i => (p i).2.1)
  let c : Column k (Atom k) Unit := fun i => (p i).2
  have g : Generated (model k) (unit k) k (expand s p,c) :=
    .var (Set.mem_insert _ _)
  have eq : claim k ∘ p = fun i => (mark j (c i).1,()) :=
    funext fun i => Prod.ext (h i).symm rfl
  rw [eq]
  exact g.change j

theorem violates (i : Fin k) :
    ¬ safe (project (model k) (unit k) (claim k) i).1 (project (model k) (unit k) (claim k) i).2 :=
  wrong

end Branching.Tags
