import Applications.Containers.Linear

/-! Calculus for one-shape containers. The positions of a product are a
sum. The positions of a substitution are pairs of outer and inner positions. -/
namespace Applications.Containers
variable {I J X Y : Type}

def power (I : Type) : Container := ⟨Unit, fun _ => I⟩

abbrev Hole (I X : Type) := Σ i : I, {k : I // k ≠ i} → X

def asDerivative (I X : Type) : Hole I X ≃ (D (power I)).Obj X where
  toFun h := ⟨⟨(),h.1⟩,h.2⟩
  invFun h := ⟨h.1.2,h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable section
open Classical

/-- Execute the universal plug with a distinguished argument. -/
def fill (h : Hole I X) (x : X) : I → X :=
  (run (plug (power I)) (X := X) ⟨(asDerivative I X h).1,fun p =>
    Option.elim p x (asDerivative I X h).2⟩).2

@[simp] theorem at_hole (h : Hole I X) (x : X) : fill h x h.1 = x := by
  change Option.elim ((Equiv.optionSubtypeNe h.1).symm h.1) x h.2 = x
  rw [Equiv.optionSubtypeNe_symm_self]
  rfl

theorem away (h : Hole I X) (x : X) (i : I) (e : i ≠ h.1) :
    fill h x i = h.2 ⟨i,e⟩ := by
  change Option.elim ((Equiv.optionSubtypeNe h.1).symm i) x h.2 = _
  rw [Equiv.optionSubtypeNe_symm_of_ne e]
  rfl

def mapHole (f : X → Y) (h : Hole I X) : Hole I Y := ⟨h.1, f ∘ h.2⟩

theorem fill_map (f : X → Y) (h : Hole I X) (x : X) :
    fill (mapHole f h) (f x) = f ∘ fill h x := by
  funext i
  by_cases e : i = h.1
  · subst i
    rw [Function.comp_apply, at_hole]
    exact at_hole _ _
  · rw [Function.comp_apply, away (mapHole f h) _ i e, away h _ i e]
    rfl

private def left (h : Hole I X) (y : J → X) : Hole (I ⊕ J) X :=
  ⟨.inl h.1,fun
    | ⟨.inl k,e⟩ => h.2 ⟨k,fun a => e (congrArg Sum.inl a)⟩
    | ⟨.inr j,_⟩ => y j⟩

private def right (y : I → X) (h : Hole J X) : Hole (I ⊕ J) X :=
  ⟨.inr h.1,fun
    | ⟨.inl i,_⟩ => y i
    | ⟨.inr k,e⟩ => h.2 ⟨k,fun a => e (congrArg Sum.inr a)⟩⟩

def product (I J X : Type) :
    (Hole I X × (J → X)) ⊕ ((I → X) × Hole J X) ≃ Hole (I ⊕ J) X where
  toFun := Sum.elim (fun p => left p.1 p.2) (fun p => right p.1 p.2)
  invFun
    | ⟨.inl i,f⟩ => .inl (⟨i,fun k => f ⟨.inl k.1,by simp [k.2]⟩⟩,fun j => f ⟨.inr j,by simp⟩)
    | ⟨.inr j,f⟩ => .inr (fun i => f ⟨.inl i,by simp⟩,⟨j,fun k => f ⟨.inr k.1,by simp [k.2]⟩⟩)
  left_inv := by rintro (⟨h,y⟩ | ⟨y,h⟩) <;> rfl
  right_inv := by
    rintro ⟨i,f⟩
    cases i <;> refine Sigma.ext rfl (heq_of_eq ?_) <;> funext z <;> rcases z with ⟨k,e⟩ <;> cases k <;> rfl

theorem fill_left (h : Hole I X) (y : J → X) (x : X) :
    fill (product I J X (.inl (h,y))) x = Sum.elim (fill h x) y := by
  funext k
  cases k with
  | inl i =>
    by_cases e : i = h.1
    · subst i
      simp only [Sum.elim_inl, at_hole]
      exact at_hole _ _
    · rw [Sum.elim_inl, away h x i e, away _ _ _ (show Sum.inl i ≠ Sum.inl (β := J) h.1 by simp [e])]
      rfl
  | inr j => exact away _ _ _ (by simp [product,left])

theorem fill_right (y : I → X) (h : Hole J X) (x : X) :
    fill (product I J X (.inr (y,h))) x = Sum.elim y (fill h x) := by
  funext k
  cases k with
  | inl i => exact away _ _ _ (by simp [product,right])
  | inr j =>
    by_cases e : j = h.1
    · subst j
      simp only [Sum.elim_inr, at_hole]
      exact at_hole _ _
    · rw [Sum.elim_inr, away h x j e, away _ _ _ (show Sum.inr j ≠ Sum.inr (α := I) h.1 by simp [e])]
      rfl

private def assemble (h : Hole I (J → X)) (k : Hole J X) : Hole (I × J) X :=
  ⟨(h.1,k.1), fun z => if e : z.1.1 = h.1 then
    k.2 ⟨z.1.2,fun a => z.2 (Prod.ext e a)⟩ else h.2 ⟨z.1.1,e⟩ z.1.2⟩

def chain (I J X : Type) : Hole I (J → X) × Hole J X ≃ Hole (I × J) X where
  toFun z := assemble z.1 z.2
  invFun
    | ⟨(i,j),f⟩ =>
      (⟨i,fun k b => f ⟨(k.1,b),fun e => k.2 (congrArg Prod.fst e)⟩⟩,
       ⟨j,fun b => f ⟨(i,b.1),fun e => b.2 (congrArg Prod.snd e)⟩⟩)
  left_inv := by
    rintro ⟨⟨i,x⟩,⟨j,y⟩⟩
    apply Prod.ext <;> refine Sigma.ext rfl (heq_of_eq ?_) <;> funext k
    · have e : k.val ≠ i := k.2
      simp [assemble,e]
      rfl
    · simp [assemble]
      rfl
  right_inv := by
    rintro ⟨⟨i,j⟩,f⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext z
    obtain ⟨⟨a,b⟩,h⟩ := z
    by_cases e : a = i
    · subst a; simp [assemble]
    · simp [assemble,e]

theorem fill_chain (h : Hole I (J → X)) (k : Hole J X) (x : X) :
    fill (chain I J X (h,k)) x = Function.uncurry (fill h (fill k x)) := by
  funext z
  obtain ⟨a,b⟩ := z
  change fill (assemble h k) x (a,b) = fill h (fill k x) a b
  by_cases e : a = h.1
  · subst a
    rw [at_hole h]
    by_cases d : b = k.1
    · subst b
      rw [at_hole k]
      exact at_hole _ _
    · rw [away k _ b d, away (assemble h k) _ _ (fun he => d (congrArg Prod.snd he))]
      simp [assemble]
  · rw [away h _ a e, away (assemble h k) _ _ (fun he => e (congrArg Prod.fst he))]
    simp [assemble,e]

end
end Applications.Containers
