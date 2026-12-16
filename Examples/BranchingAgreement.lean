import SquareKit.LocalAgreement
import Examples.BranchingBody

/-! Simultaneous tests on k rows, including repetitions. -/
namespace Branching
open SquareKit.Author SquareKit.DependentTheoryMaps
open SquareKit.DependentPairJudgments.Contextual SquareKit.LocalAgreement

set_option autoImplicit false
set_option warningAsError true

variable {V W A B I X : Type} {n k q : Nat}

theorem weaken {r : Nat} {t : Term I V} (ht : Fits n t) (le : n ≤ r) : Fits r t := by
  induction t generalizing n r with
  | var => simp [Fits]
  | app s xs ih =>
    rw [Fits.eq_def] at ht ⊢
    exact fun i => ⟨(ht i).1.trans le,ih i (ht i).2 (Nat.sub_le_sub_right le _)⟩

theorem insert {t : Term I V} (ht : Fits q t) (f : V → Term I W) (hf : ∀ v, Fits n (f v)) :
    Fits (n+q) (Expr.subst f t) := by
  induction t generalizing W q with
  | var v => exact weaken (hf v) (by omega)
  | app s xs ih =>
    rw [Fits.eq_def] at ht
    rw [Expr.subst,Fits.eq_def]
    intro i
    have h := (ht i).1
    refine ⟨by omega,?_⟩
    rw [Nat.add_sub_assoc h]
    apply ih i (ht i).2
    intro v
    cases v with
    | inl => simp [Expr.lift,Fits]
    | inr w => exact (rename _ _ _).mpr (hf w)

def sample (a : Model I A) (b : Model I B) (e : X → V → A × B)
    (t : Term I V) (x : X) :=
  (a.eval (Prod.fst ∘ e x) t,b.eval (Prod.snd ∘ e x) t)

variable (a : Model I A) (b : Model I B) (m : Term I (Fin (k+1)))

theorem samples (e : X → V → A × B) (ts : Fin (k+1) → Term I V) (x : X) :
    sample a b e (Expr.subst ts m) x = sample a b (fun _ i => sample a b e (ts i) x) m x := by
  unfold sample Model.eval meaningOf
  rw [Algebra.subst,Algebra.subst]
  rfl

def Joint := Near (fun v : Fin (k+1) → A × B =>
  (a.eval (Prod.fst ∘ v) m,b.eval (Prod.snd ∘ v) m))

theorem paste [Fintype X] [Nonempty X] (hk : 1 ≤ k) (hm : Joint a b m)
    (depth : Fits q m) (e : X → V → A × B) (v : X → A × B)
    (localize : ∀ p : Fin k → X, ∃ t : Term I V, Fits n t ∧ sample a b (e ∘ p) t = v ∘ p) :
    ∃ t : Term I V, Fits (n + q * (Fintype.card X - k)) t ∧ sample a b e t = v := by
  classical
  have small (r : Finset X) (_ : r ⊆ Finset.univ) (pos : r.Nonempty) (le : r.card ≤ k) :
      ∃ t : Term I V, Fits n t ∧ ∀ x ∈ r, sample a b e t x = v x := by
    have : Nonempty ↥r := pos.to_subtype
    obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥r ≤ Fintype.card (Fin k) by simpa)
    obtain ⟨t,ht,eq⟩ := localize (Subtype.val ∘ Function.invFun i)
    refine ⟨t,ht,fun x hx => ?_⟩
    have g := congrFun eq (i ⟨x,hx⟩)
    simpa only [sample,Function.comp_apply,Function.leftInverse_invFun i.injective _] using g
  obtain ⟨t,ht,eq⟩ := glue hk _ hm (sample a b e) Fits (fun ts => Expr.subst ts m)
    (samples a b m e) (fun _ ts h => insert depth ts h) v _ Finset.univ_nonempty small
  exact ⟨t,ht,funext fun x => eq x (Finset.mem_univ _)⟩

end Branching

namespace Branching
open SquareKit.Author SquareKit.DependentTheoryMaps

set_option autoImplicit false
set_option warningAsError true

variable {V A B I : Type} {k n d : Nat}
variable (a : Model I A) (b : Model I B)

abbrev Fact (A B : Type) (k : Nat) := Set (Fin k → A × B) × (Fin k → A × B)

def facts (k n : Nat) : Set (Fact A B k) := fun z =>
  ∃ t : Term I z.1, Fits n t ∧ sample a b (fun i v => v.val i) t = z.2

theorem mem_facts (e : Fin k → V → A × B) (v : Fin k → A × B) :
    (Set.range fun x i => e i x, v) ∈ facts a b k n ↔
      ∃ t : Term I V, Fits n t ∧ sample a b e t = v := by
  classical
  let col := fun x i => e i x
  constructor
  · rintro ⟨t,ht,eq⟩
    let f : Set.range col → V := fun u => u.property.choose
    have hf (u : Set.range col) (i : Fin k) : e i (f u) = u.val i :=
      congrFun u.property.choose_spec i
    refine ⟨Expr.rename f t,(rename ..).mpr ht,?_⟩
    change sample a b (fun i (u : Set.range col) => u.val i) t = v at eq
    rw [← eq]
    funext i
    unfold sample Model.eval meaningOf
    simp only [SquareKit.DependentPairJudgments.Contextual.Algebra.rename,
      Function.comp_def,hf]
  · rintro ⟨t,ht,eq⟩
    let f : V → Set.range col := fun x => ⟨col x,x,rfl⟩
    refine ⟨Expr.rename f t,(rename ..).mpr ht,?_⟩
    rw [← eq]
    funext i
    unfold sample Model.eval meaningOf
    rw [SquareKit.DependentPairJudgments.Contextual.Algebra.rename,
      SquareKit.DependentPairJudgments.Contextual.Algebra.rename]
    rfl

end Branching

namespace Branching

set_option autoImplicit false
set_option warningAsError true

variable {A B I : Type} {k n d : Nat}

theorem plateau {Z : Type} [Fintype Z] (f : Nat → Set Z) (mono : Monotone f) (d : Nat) :
    ∃ n ≤ Fintype.card Z * d, f (n+d) ⊆ f n := by
  classical
  by_contra! bad
  have strict (i : Nat) (h : i ≤ Fintype.card Z) :
      (f (i*d)).toFinset.card < (f ((i+1)*d)).toFinset.card := by
    rw [Nat.succ_mul]
    apply Finset.card_lt_card
    refine ⟨?_,?_⟩
    · intro x hx
      exact Set.mem_toFinset.mpr (mono (Nat.le_add_right (i*d) d) (Set.mem_toFinset.mp hx))
    · intro sub
      exact bad (i*d) (Nat.mul_le_mul_right d h) fun x hx =>
        Set.mem_toFinset.mp (sub (Set.mem_toFinset.mpr hx))
  have lower (i : Nat) (h : i ≤ Fintype.card Z + 1) :
      i ≤ (f (i*d)).toFinset.card := by
    induction i with
    | zero => omega
    | succ i ih => exact (ih (by omega)).trans_lt (strict i (by omega))
  exact Nat.not_succ_le_self _ ((lower _ le_rfl).trans (Finset.card_le_univ _))

end Branching
