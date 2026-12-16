import Examples.BranchingSearch

/-! One plateau at the root can hide an inner observation. -/
namespace Branching.Alarm

set_option autoImplicit false
set_option warningAsError true

abbrev A := Fin 3
abbrev B := Fin 2

def mark (x : A) : B := if x = 2 then 1 else 0
abbrev R (x : A) (y : B) := mark x = y

def left : Model Unit A where
  change _ := id
  combine := min
  inspect f := if f 1 = 1 ∧ f 2 = 0 then 2 else if f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 1 then 1 else 0

def right : Model Unit B where
  change _ := id
  combine := min
  inspect _ := 0

def input (x : A) : Inputs R := ⟨(x,mark x),rfl⟩

def params := [input 0,input 1,input 2]

def result (k : Nat) :=
  (search R left right [()] params k).map fun t =>
    (left.eval (fun v => v.val.1) t, right.eval (fun v => v.val.2) t)

#eval [0,1,2].map result
#eval [0,1,2].map fun k => (table left right [()] k params (start R)).length

theorem full (v : Inputs R) : v ∈ params := by
  rcases v with ⟨⟨x,y⟩,h⟩
  change mark x = y at h
  subst y
  have cases3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases cases3 x with rfl | rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem depth_one : Preserves R left right 1 := by
  apply (pass_iff R left right [()] params 1 (by simp) full).mp
  rfl

def nested (V : Type) : Term Unit V :=
  bindOne (bindOne (branch (.var (.inr (.inl 0))) (.var (.inl 0))))

theorem nested_fits (V : Type) : Fits 2 (nested V) :=
  fits_bind (fits_bind (fits_branch (by simp [Fits]) (by simp [Fits])))

theorem depth_two_fails : ¬ Preserves R left right 2 := by
  intro h
  have bad := h Empty Empty.elim Empty.elim (fun x => x.elim)
    (nested Empty) (nested_fits Empty)
  exact (by decide : ¬ R 2 0) bad

/-- The unchanged root table masks a gap in the one-variable table. -/
private theorem uncovered : ¬ ∀ (f : A → A) (g : B → B),
    (∀ x y, R x y → R (f x) (g y)) →
    (f ∘ Prod.fst, g ∘ Prod.fst) ∈ SquareKit.FiniteGeneration.Frontier.keys
      (table left right [()] 0 (.inl (0 : Fin 1) :: params.map Sum.inr) (lift (start R))) := by
  intro h
  have covers := (realizes_iff R left right [()] params (by simp) full 0).mpr h
  have all := (cutoff R left right covers).mp depth_one
  exact depth_two_fails fun V ρ τ e t _ => all V ρ τ e t

/-- The counterexample actually selected by search needs the second binder level. -/
private theorem selected :
    ∃ t, search R left right [()] params 2 = some t ∧
      Fails R left right 2 t ∧ ¬ Fits 1 t := by
  cases h : search R left right [()] params 2 with
  | none => exact (depth_two_fails ((pass_iff R left right [()] params 2 (by simp) full).mp h)).elim
  | some t =>
    have bad := failure R left right [()] params 2 h
    exact ⟨t, rfl, bad, fun ht => bad.2 ((test_iff R left right 1).mpr depth_one t ht)⟩

def probe : Model Unit A :=
  {left with inspect := fun f => if f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 1 then 2 else 0}

def parameter (v : Inputs R) : Term Unit (Inputs R) :=
  bindOne (branch (.var (.inl 0)) (.var (.inr v)))

theorem needs_input : Fails R probe right 1 (parameter (input 1)) :=
  ⟨fits_bind (fits_branch (by simp [Fits]) (by simp [Fits])),by
    exact (by decide : ¬ R 2 0)⟩

theorem without_input (t : Term Unit Empty) (h : Fits 1 t) :
    R (probe.eval Empty.elim t) (right.eval Empty.elim t) := by
  let e : Env A B Unit Unit Empty := Empty.elim
  have good : ∀ r ∈ SquareKit.FiniteGeneration.Frontier.keys (table probe right [()] 1 [] e),
      R (r.1 ()) (r.2 ()) := by
    have ok : (SquareKit.FiniteGeneration.Frontier.keys (table probe right [()] 1 [] e)).all
        (fun r => decide (R (r.1 ()) (r.2 ()))) = true := rfl
    exact fun r hr => of_decide_eq_true (List.all_eq_true.mp ok r hr)
  have g := good _ (contains probe right [()] (by simp) 1 [] (fun x => x.elim) e t h)
  change R (probe.eval (fun v => (e v).1 ()) t) (right.eval (fun v => (e v).2 ()) t) at g
  have l : (fun v => (e v).1 ()) = Empty.elim := by funext v; cases v
  have r : (fun v => (e v).2 ()) = Empty.elim := by funext v; cases v
  rw [l,r] at g
  exact g

end Branching.Alarm
