import Applications.Containers.Calculus
import Mathlib.Data.Fin.Tuple.Basic

/-! Higher contexts of a power, indexed by injections of the marked positions. -/
namespace Applications.Containers.Higher
variable {I J X Y : Type} {n : ℕ}
abbrev Rest (e : Fin n ↪ I) := {i : I // i ∉ Set.range e}
abbrev Frame (I X : Type) (n : ℕ) := Σ e : Fin n ↪ I, Rest e → X

noncomputable section
open Classical

def fill (c : Frame I X n) (x : Fin n → X) (i : I) : X :=
  if h : ∃ a, c.1 a = i then x h.choose else c.2 ⟨i,h⟩

theorem selected (c : Frame I X n) (x : Fin n → X) (a : Fin n) :
    fill c x (c.1 a) = x a := by
  have h : ∃ b, c.1 b = c.1 a := ⟨a,rfl⟩
  rw [fill, dite_eq_left h, c.1.injective h.choose_spec]

theorem retained (c : Frame I X n) (x : Fin n → X) (p : Rest c.1) :
    fill c x p.1 = c.2 p := dite_eq_right p.2

def changeLabels (e : X ≃ Y) : Frame I X n ≃ Frame I Y n :=
  Equiv.sigmaCongrRight fun _ => (Equiv.refl _).arrowCongr e

theorem fill_changeLabels (e : X ≃ Y) (c : Frame I X n) (x : Fin n → X) :
    fill (changeLabels e c) (e ∘ x) = e ∘ fill c x := by
  funext i
  by_cases h : i ∈ Set.range c.1
  · obtain ⟨a,rfl⟩ := h
    rw [Function.comp_apply, selected]
    exact selected (changeLabels e c) _ _
  · exact (retained (changeLabels e c) _ ⟨i,h⟩).trans
      (congrArg e (retained c x ⟨i,h⟩).symm)

private def act (e : I ≃ J) : (Fin n ↪ I) ≃ (Fin n ↪ J) :=
  Equiv.embeddingCongr (Equiv.refl (Fin n)) e

def reindex (e : I ≃ J) : Frame I X n ≃ Frame J X n :=
  Equiv.sigmaCongr (act e) fun t =>
    (e.subtypeEquiv (p := fun i => i ∉ Set.range t)
      (q := fun j => j ∉ Set.range (act e t)) (by
        intro i
        simp [act,Equiv.embeddingCongr,Set.mem_range])).arrowCongr (Equiv.refl X)

theorem fill_reindex (e : I ≃ J) (c : Frame I X n) (x : Fin n → X) :
    fill (reindex e c) x ∘ e = fill c x := by
  funext i
  by_cases h : i ∈ Set.range c.1
  · obtain ⟨a,rfl⟩ := h
    rw [selected]
    exact selected (reindex e c) x a
  · have h' : e i ∉ Set.range (reindex e c).1 := by
      rintro ⟨a,ha⟩
      exact h ⟨a,e.injective ha⟩
    rw [Function.comp_apply]
    refine (retained (reindex e c) x ⟨e i,h'⟩).trans (Eq.trans ?_ (retained c x ⟨i,h⟩).symm)
    apply congrArg c.2
    exact Subtype.ext (e.symm_apply_apply i)

abbrev Others (i : I) := {j : I // j ≠ i}

private def cons (i : I) (e : Fin n ↪ Others i) : Fin (n+1) ↪ I :=
  ⟨Fin.cons i (fun a => (e a).1),Fin.cons_injective_of_injective
    (by rintro ⟨a,ha⟩; exact (e a).2 ha) (fun _ _ h => e.injective (Subtype.ext h))⟩

private def uncons (f : Fin (n+1) ↪ I) : Fin n ↪ Others (f 0) :=
  ⟨fun a => ⟨f a.succ, fun h => Fin.succ_ne_zero a (f.injective h)⟩,
    fun _ _ h => Fin.succ_injective _ (f.injective (congrArg Subtype.val h))⟩

private def prepend (I : Type) (n : ℕ) :
    (Σ i : I, Fin n ↪ Others i) ≃ (Fin (n+1) ↪ I) where
  toFun z := cons z.1 z.2
  invFun f := ⟨f 0,uncons f⟩
  left_inv := by
    rintro ⟨i,e⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext a
    simp [uncons,cons]
    rfl
  right_inv := by
    intro f
    ext a
    cases a using Fin.cases <;> simp [cons,uncons]
    rfl

private def skip (i : I) (e : Fin n ↪ Others i) : Rest e ≃ Rest (cons i e) :=
  Equiv.ofBijective (fun p => ⟨p.1.1, by
    rintro ⟨a,h⟩
    cases a using Fin.cases with
    | zero => exact p.1.2 h.symm
    | succ a => exact p.2 ⟨a,Subtype.ext (by simpa [cons] using h)⟩⟩) (by
    constructor
    · exact fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : Rest (cons i e) => z.val) h))
    · rintro ⟨j,h⟩
      have hj : j ≠ i := fun a => h ⟨0,a.symm⟩
      refine ⟨⟨⟨j,hj⟩,?_⟩,rfl⟩
      rintro ⟨a,ha⟩
      exact h ⟨a.succ,by simp [cons,ha]⟩)

def step (I X : Type) (n : ℕ) :
    (Σ i : I, Frame (Others i) X n) ≃ Frame I X (n+1) :=
  (Equiv.sigmaAssoc (fun (i : I) (e : Fin n ↪ Others i) => Rest e → X)).symm.trans
    (Equiv.sigmaCongr (prepend I n) fun z =>
      (skip z.1 z.2).arrowCongr (Equiv.refl X))

theorem fill_step (i : I) (h : Frame (Others i) X n) (x : Fin (n+1) → X) :
    fill (step I X n ⟨i,h⟩) x i = x 0 :=
  selected (step I X n ⟨i,h⟩) x 0

theorem fill_skip (i : I) (h : Frame (Others i) X n) (x : Fin (n+1) → X) (p : Others i) :
    fill (step I X n ⟨i,h⟩) x p.1 = fill h (x ∘ Fin.succ) p := by
  by_cases e : p ∈ Set.range h.1
  · obtain ⟨a,rfl⟩ := e
    rw [selected]
    have t := selected (step I X n ⟨i,h⟩) x a.succ
    change fill _ _ (cons i h.1 a.succ) = _ at t
    simpa [cons] using t
  · refine (retained (step I X n ⟨i,h⟩) x (skip i h.1 ⟨p,e⟩)).trans ?_
    change h.2 ((skip i h.1).symm (skip i h.1 ⟨p,e⟩)) = _
    rw [Equiv.symm_apply_apply]
    exact (retained h _ ⟨p,e⟩).symm

def zero (I X : Type) : (I → X) ≃ Frame I X 0 where
  toFun y := ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩,fun p => y p.1⟩
  invFun h := fun i => h.2 ⟨i,by rintro ⟨j,_⟩; exact Fin.elim0 j⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e,y⟩
    have h : e = (⟨Fin.elim0,fun i => Fin.elim0 i⟩ : Fin 0 ↪ I) := by ext i; exact Fin.elim0 i
    subst e
    rfl

theorem fill_zero (y : I → X) (x : Fin 0 → X) : fill (zero I X y) x = y := by
  funext i
  exact retained (zero I X y) x ⟨i,by rintro ⟨j,_⟩; exact Fin.elim0 j⟩

end
end Applications.Containers.Higher
