import SquareKit.DependentTheoryMaps.Positions
import Mathlib.Data.List.Dedup

/-! Project ordered free uses onto a finite support and reuse a passive subtree. -/
namespace SquareKit.DependentTheoryMaps.Positions
variable {S : Signature} {V W R : Type}

theorem subst_congr (a : Labels S R) (r : R) (t : Expr S V) (σ τ : V → Expr S W)
    (h : ∀ p ∈ uses a r t, σ p.1 = τ p.1) : Expr.subst σ t = Expr.subst τ t := by
  induction t generalizing W r with
  | var v => exact h (v,r) (by simp [uses, collect])
  | app s xs ih =>
    simp only [Expr.subst]
    congr 1
    funext i
    apply ih i (a s i)
    rintro (⟨k|v,b⟩) hm
    · rfl
    · have hx : (v,b) ∈ uses a r (.app s xs) := by
        simp only [uses, collect]
        refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
        rw [collect_eq]
        exact List.mem_flatMap.mpr ⟨_,hm,by simp [under]⟩
      exact congrArg (Expr.rename Sum.inr) (h _ hx)

def support [DecidableEq V] (a : Labels S R) (r : R) (t : Expr S V) : List V :=
  ((uses a r t).map Prod.fst).dedup

theorem mem_support [DecidableEq V] (a : Labels S R) (r : R) (t : Expr S V) (x : V) :
    x ∈ support a r t ↔ ∃ b, (x,b) ∈ uses a r t := by
  simp [support]

/-- A test for a single variable witnesses the necessity of every retained entry. -/
theorem necessary [DecidableEq V] (a : Labels S R) (r : R) (t : Expr S V) (x : V)
    (hx : x ∈ support a r t) :
    Expr.rename (fun v => decide (v = x)) t ≠ Expr.rename (fun _ => false) t := by
  intro e
  obtain ⟨b,hb⟩ := (mem_support a r t x).mp hx
  have h := congrArg (collect a (fun y _ => if y then [()] else []) r) e
  rw [rename, rename, collect_eq, collect_eq] at h
  have mem : () ∈ (uses a r t).flatMap (fun p => if decide (p.1 = x) then [()] else []) :=
    List.mem_flatMap.mpr ⟨(x,b),hb,by simp⟩
  simp only [Function.comp_apply] at h
  rw [h] at mem
  simp at mem

structure Prepared (a : Labels S R) (r : R) (t : Expr S V) where
  vars : List V
  exactVars : ∀ x, x ∈ vars ↔ ∃ b, (x,b) ∈ uses a r t

def prepare [DecidableEq V] (a : Labels S R) (r : R) (t : Expr S V) : Prepared a r t :=
  ⟨support a r t, mem_support a r t⟩

namespace Prepared
variable {a : Labels S R} {r : R} {t : Expr S V}

def update (c : Prepared a r t) (active : V → Bool) (σ : V → Expr S V) : Expr S V :=
  if c.vars.any active then Expr.subst σ t else t

theorem update_eq (c : Prepared a r t) (active : V → Bool) (σ : V → Expr S V)
    (passive : ∀ x, active x = false → σ x = .var x) :
    c.update active σ = Expr.subst σ t := by
  unfold update
  split
  · rfl
  · rename_i miss
    refine (Expr.subst_id t).symm.trans (subst_congr a r t _ _ ?_)
    rintro ⟨x,b⟩ hx
    exact (passive x (by
      by_contra! h
      exact miss (List.any_eq_true.mpr ⟨x,(c.exactVars x).mpr ⟨b,hx⟩,by simpa using h⟩))).symm

end Prepared
end SquareKit.DependentTheoryMaps.Positions
