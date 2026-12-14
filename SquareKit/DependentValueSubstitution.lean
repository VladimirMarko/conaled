import SquareKit.DependentTheoryMaps

/-! Restrict substitution to values at a finite binding signature.
Every new or free slot denotes a value. An operation declares both
the status of its result and which arguments must be values. -/
namespace SquareKit.DependentTheoryMaps

structure Discipline (S : Signature) where
  value : S.Symbol → Prop
  requiresValue : (s : S.Symbol) → Fin (S.arity s) → Prop

namespace Discipline

variable {S : Signature} (D : Discipline S) {V W X : Type}

/-- The flag is a proposition requiring a value at this position.
A false flag permits computations as well. -/
def Fits : {V : Type} → Prop → Expr S V → Prop
  | _, _, .var _ => True
  | _, r, .app s a => (r → D.value s) ∧ ∀ i, Fits (D.requiresValue s i) (a i)

variable {D} {r : Prop} {e : Expr S V}

theorem Fits.weaken {s : Prop} (h : D.Fits s e) (a : r → s) : D.Fits r e := by
  cases e with
  | var => trivial
  | app op args => exact ⟨fun w => h.1 (a w),h.2⟩

theorem Fits.relax (h : D.Fits True e) : D.Fits r e := h.weaken (fun _ => trivial)

theorem Fits.rename (h : D.Fits r e) (f : V → W) : D.Fits r (Expr.rename f e) := by
  induction e generalizing W r with
  | var => trivial
  | app s a ih => exact ⟨h.1, fun i => ih i (h.2 i) _⟩

/-- All argument positions admit a simultaneous substitution by values. -/
def Values (D : Discipline S) (σ : V → Expr S W) : Prop :=
  ∀ x, D.Fits True (σ x)

theorem Values.lift {σ : V → Expr S W} (h : D.Values σ) (n : Nat) :
    D.Values (Expr.lift (n := n) σ) := by
  intro x
  cases x with
  | inl => trivial
  | inr v => exact (h v).rename Sum.inr

theorem Fits.subst (h : D.Fits r e) {σ : V → Expr S W} (hσ : D.Values σ) :
    D.Fits r (Expr.subst σ e) := by
  induction e generalizing r W with
  | var v => exact (hσ v).relax
  | app s a ih => exact ⟨h.1, fun i => ih i (h.2 i) (hσ.lift _)⟩

theorem Values.comp {σ : V → Expr S W} {τ : W → Expr S X}
    (hσ : D.Values σ) (hτ : D.Values τ) :
    D.Values (fun v => Expr.subst τ (σ v)) := fun v => (hσ v).subst hτ

theorem Fits.reflect {t : Expr S V} {f : V → W} (h : D.Fits r (Expr.rename f t)) :
    D.Fits r t := by
  induction t generalizing W r with
  | var => trivial
  | app s args ih => exact ⟨h.1,fun i => ih i (h.2 i)⟩

/-- Some argument in this signature requires a value. -/
def Demands (D : Discipline S) := ∃ s i, D.requiresValue s i

private theorem conditional {t : Expr S V} (needs : r → D.Demands)
    (h : D.Demands → D.Fits r t) : D.Fits r t := by
  induction t generalizing r with
  | var => trivial
  | app s args ih =>
    exact ⟨fun a => (h (needs a)).1 a,fun i =>
      ih i (fun b => ⟨s,i,b⟩) (fun k => (h k).2 i)⟩

/-- Any required argument can test an arbitrary free variable, even below binders. -/
theorem preserves_iff (σ : V → Expr S W) :
    (∀ t, D.Fits False t → D.Fits False (Expr.subst σ t)) ↔
      (D.Demands → D.Values σ) := by
  refine ⟨?_,fun h _ ht => conditional False.elim (fun k => ht.subst (h k))⟩
  rintro h ⟨s,i,r⟩ v
  have test := h (.app s (fun _ => .var (.inr v))) ⟨False.elim,fun _ => trivial⟩
  have step : D.Fits (D.requiresValue s i)
      (Expr.rename (Sum.inr : W → Fin (S.binds s i) ⊕ W) (σ v)) := test.2 i
  exact step.reflect.weaken (fun _ => r)

theorem values_iff (h : D.Demands) (σ : V → Expr S W) :
    D.Values σ ↔ ∀ t, D.Fits False t → D.Fits False (Expr.subst σ t) :=
  ⟨fun v _ ht => ht.subst v,fun k => (preserves_iff σ).mp k h⟩

end Discipline
end SquareKit.DependentTheoryMaps
