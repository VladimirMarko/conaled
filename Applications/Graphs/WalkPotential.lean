module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Integrating group labels by descent on vertex levels

A horizontal edge can be bypassed by a lower neighbour. Two descents
from one vertex can be joined below it by at most two edges. Under these
hypotheses a potential exists exactly when the local transports agree.
-/
@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Graphs.WalkPotential
variable {V G : Type*} {Γ : SimpleGraph V} [Group G] {w : V → V → G}
  {p : V → G} {a b c d : V}

/-- Labels are observed only at adjacent vertices, in traversal order. -/
def Realizes (Γ : SimpleGraph V) (w : V → V → G) (p : V → G) : Prop :=
  ∀ ⦃a b⦄, Γ.Adj a b → p a * w a b = p b

structure Local (Γ : SimpleGraph V) (w : V → V → G) : Prop where
  reverse : ∀ ⦃a b⦄, Γ.Adj a b → w a b * w b a = 1
  triangle : ∀ ⦃a b c⦄, Γ.Adj a b → Γ.Adj b c → Γ.Adj a c → w a b * w b c = w a c
  square : ∀ ⦃a b c d⦄, Γ.Adj a b → Γ.Adj b c → Γ.Adj a d → Γ.Adj d c →
    a ≠ c → b ≠ d → ¬Γ.Adj a c → ¬Γ.Adj b d → w a b * w b c = w a d * w d c

theorem Realizes.label (h : Realizes Γ w p) (hab : Γ.Adj a b) :
    w a b = (p a)⁻¹ * p b := by rw [← h hab, inv_mul_cancel_left]

theorem Realizes.local_laws (h : Realizes Γ w p) : Local Γ w where
  reverse _ _ hab := by rw [h.label hab, h.label hab.symm, mul_assoc,
    mul_inv_cancel_left, inv_mul_cancel]
  triangle _ _ _ hab hbc hac := by rw [h.label hab, h.label hbc, h.label hac,
    mul_assoc, mul_inv_cancel_left]
  square _ _ _ _ hab hbc had hdc _ _ _ _ := by
    rw [h.label hab, h.label hbc, h.label had, h.label hdc,
      mul_assoc, mul_inv_cancel_left, mul_assoc, mul_inv_cancel_left]

theorem Local.diamond (h : Local Γ w) (hab : Γ.Adj a b) (hbc : Γ.Adj b c)
    (had : Γ.Adj a d) (hdc : Γ.Adj d c) : w a b * w b c = w a d * w d c := by
  by_cases hac : a = c
  · subst c; rw [h.reverse hab, h.reverse had]
  by_cases hbd : b = d
  · subst d; rfl
  by_cases e : Γ.Adj a c
  · rw [h.triangle hab hbc e, h.triangle had hdc e]
  by_cases f : Γ.Adj b d
  · rw [← h.triangle f hdc hbc, ← mul_assoc, h.triangle hab f had]
  exact h.square hab hbc had hdc hac hbd e f

/-- No connectedness, finiteness or uniqueness of the bottom vertex is required. -/
structure Descent (Γ : SimpleGraph V) (level : V → ℕ) : Prop where
  horizontal : ∀ ⦃a b⦄, Γ.Adj a b → level a = level b →
    ∃ c, Γ.Adj a c ∧ Γ.Adj b c ∧ level c < level a
  peak : ∀ ⦃a b c⦄, Γ.Adj a b → Γ.Adj a c → level b < level a → level c < level a →
    b = c ∨ Γ.Adj b c ∨ ∃ d, Γ.Adj b d ∧ Γ.Adj c d ∧ level d < level a

open Classical in
private def integrate (Γ : SimpleGraph V) (level : V → ℕ) (w : V → V → G) (a : V) : G :=
  if h : ∃ b, Γ.Adj a b ∧ level b < level a then
    integrate Γ level w h.choose * w h.choose a
  else 1
termination_by level a
decreasing_by exact h.choose_spec.2

variable {level : V → ℕ}

private theorem down (L : Descent Γ level) (h : Local Γ w)
    (ih : ∀ ⦃x y⦄, Γ.Adj x y → level x < level a → level y < level a →
      integrate Γ level w x * w x y = integrate Γ level w y)
    (hab : Γ.Adj a b) (hb : level b < level a) :
    integrate Γ level w b * w b a = integrate Γ level w a := by
  have he : ∃ c, Γ.Adj a c ∧ level c < level a := ⟨b,hab,hb⟩
  conv => rhs; rw [integrate, dite_eq_left he]
  obtain ⟨hac,hc⟩ := he.choose_spec
  rcases L.peak hab hac hb hc with eq | e | ⟨d,hbd,hcd,hd⟩
  · rw [eq]
  · rw [← ih e hb hc, mul_assoc, h.triangle e hac.symm hab.symm]
  · rw [← ih hbd.symm hd hb, ← ih hcd.symm hd hc, mul_assoc,
      h.diamond hbd.symm hab.symm hcd.symm hac.symm, mul_assoc]

theorem Descent.exists_potential_iff (L : Descent Γ level) (w : V → V → G) :
    (∃ p, Realizes Γ w p) ↔ Local Γ w := by
  refine ⟨fun ⟨_,hp⟩ => hp.local_laws, fun h => ?_⟩
  let p := integrate Γ level w
  have aux (n : ℕ) : ∀ ⦃a b⦄, Γ.Adj a b → level a < n → level b < n →
      p a * w a b = p b := by
    induction n with
    | zero => intro _ _ _ ha; exact (Nat.not_lt_zero _ ha).elim
    | succ n ih =>
      have lower {a b} (e : Γ.Adj a b) (ha : level a ≤ n) (hb : level b < level a) :
          p b * w b a = p a :=
        down L h (fun _ _ g hx hy => ih g (lt_of_lt_of_le hx ha) (lt_of_lt_of_le hy ha)) e hb
      intro a b e ha hb
      rcases lt_trichotomy (level a) (level b) with lt | eq | gt
      · exact lower e.symm (Nat.le_of_lt_succ hb) lt
      · obtain ⟨c,hac,hbc,hc⟩ := L.horizontal e eq
        rw [← lower hac (Nat.le_of_lt_succ ha) hc, mul_assoc, h.triangle hac.symm e hbc.symm]
        exact lower hbc (Nat.le_of_lt_succ hb) (eq ▸ hc)
      · rw [← lower e (Nat.le_of_lt_succ ha) gt, mul_assoc, h.reverse e.symm, mul_one]
  exact ⟨p, fun a b e => aux (max (level a) (level b) + 1) e (by omega) (by omega)⟩

/-- Ordered product along the actual directed edges of a mathlib walk. -/
def transport (w : V → V → G) (path : Γ.Walk a b) : G :=
  (path.darts.map fun e => w e.fst e.snd).prod

theorem Realizes.walk (h : Realizes Γ w p) (path : Γ.Walk a b) :
    p a * transport w path = p b := by
  induction path with
  | nil => simp [transport]
  | cons e path ih =>
    simp only [transport, SimpleGraph.Walk.darts_cons, List.map_cons, List.prod_cons]
    rw [← mul_assoc, h e]
    exact ih

theorem Descent.closed (L : Descent Γ level) (h : Local Γ w) (path : Γ.Walk a a) :
    transport w path = 1 := by
  obtain ⟨p,hp⟩ := (L.exists_potential_iff w).mpr h
  exact mul_left_cancel ((hp.walk path).trans (mul_one _).symm)

end Applications.Graphs.WalkPotential
