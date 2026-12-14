import LKTermModel
import Sentences
import Foundation.FirstOrder.Tarski.Eq

/-! Use the first-order equality quotient for numbers and direct images for sets.
Read the deep axiom schemes in the raw structure before using any arithmetic
structure that presupposes equality is identity. -/

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
open FirstOrder.Tarski.Structure.Eq

/-- The same fibers that identify numbers determine the direct image of each set.
Only the target is required to satisfy the first-order arithmetic axioms. -/
structure Cover (s u : Raw) where
  π : s.Dom → u.Dom
  onto : Function.Surjective π
  image : u.sets = Set.image π '' s.sets
  term : ∀ {n : ℕ} (t : Semiterm ℒₒᵣ Empty n) (e : Fin n → s.Dom),
    t.val (π ∘ e) (Empty.elim : Empty → u.Dom) = π (t.val e Empty.elim)
  rel : ∀ {k} (r : (ℒₒᵣ).Rel k) (v : Fin k → s.Dom),
    FirstOrder.Tarski.Structure.rel r (π ∘ v) ↔ FirstOrder.Tarski.Structure.rel r v
  basic : u.Dom↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻

theorem base {s : Raw} (h : s ⊧* Deduction.rca₀) : s.Dom↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := by
  rw [Semantics.modelsSet_iff]
  intro p hp
  have a := Semantics.modelsSet_iff.mp h (φ := p.toSecondOrder Empty 0)
    (.inl (.inl ⟨p, hp, rfl⟩))
  rw [SecondOrder.models_def, eval_toSecondOrder] at a
  exact a

theorem normalize (s : Raw) (h : s ⊧* Deduction.rca₀) :
    ∃ B : Model.{0}, Nonempty (Cover s B.toStruc) := by
  let eq : s.Dom↓[ℒₒᵣ] ⊧* 𝗘𝗤 ℒₒᵣ := Semantics.modelsSet_iff.mpr
    fun {p} hp => Semantics.modelsSet_iff.mp (base h) (IsPeanoMinusAxiom.equal p hp)
  let π : s.Dom → QuotEq ℒₒᵣ s.Dom := fun a => ⟦a⟧
  let u : Raw := ⟨(QuotEq ℒₒᵣ s.Dom)↓[ℒₒᵣ], Set.image π '' s.sets⟩
  have hc : Nonempty (Cover s u) := by
    refine ⟨⟨π, ?_, rfl, ?_, ?_, ?_⟩⟩
    · exact fun y => Quotient.exists_rep y
    · intro n t e
      have a := QuotEq.val_mk (L := ℒₒᵣ) (bv := e) (fv := Empty.elim) t
      have b : (fun x : Empty => π (Empty.elim x)) = Empty.elim := by funext x; cases x
      exact (congrArg (fun f => t.val (π ∘ e) f) b.symm).trans a
    · exact fun r v => QuotEq.rel_mk r v
    · exact Semantics.modelsSet_iff.mpr fun {p} hp =>
        QuotEq.models_iff.mpr (Semantics.modelsSet_iff.mp (base h) hp)
  obtain ⟨B, e⟩ := Sentences.represent u (by exact QuotEq.structureEq)
  exact ⟨B, e.symm ▸ hc⟩

end ReverseMath.Monitor.Restricted

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic Deduction
open scoped FirstOrder
open Sentences (Form)
variable {m n : ℕ} {s : Raw}

def At (s : Raw) (E : Fin m → Set s.Dom) (e : Fin n → s.Dom) (p : Form m n) :=
  p.Eval s.sets Empty.elim Empty.elim E e

lemma close_out {p : Form m n} (h : s ⊧ closure m n p) (E : Fin m → Set s.Dom)
    (hE : ∀ i, E i ∈ s.sets) (e : Fin n → s.Dom) : At s E e p := by
  rw [SecondOrder.models_def] at h
  have sets {k} {q : Form k 0} (a : At s ![] ![] (allSet k q)) (W : Fin k → Set s.Dom)
      (hw : ∀ i, W i ∈ s.sets) : At s W ![] q := by
    induction k with
    | zero => rwa [Subsingleton.elim W ![]]
    | succ k ih =>
      have t := ih (q := ∀² q) a (Fin.tail W) (fun i => hw i.succ)
      have v : At s (W 0 :> Fin.tail W) ![] q := t (W 0) (hw 0)
      rwa [show W 0 :> Fin.tail W = W from Fin.cons_self_tail W] at v
  have d := sets (q := allNum n p) h E hE
  clear h
  induction n with
  | zero => rwa [Subsingleton.elim e ![]]
  | succ n ih =>
    have t := ih (p := ∀¹ p) (Fin.tail e) d
    have v : At s E (e 0 :> Fin.tail e) p := t (e 0)
    rwa [show e 0 :> Fin.tail e = e from Fin.cons_self_tail e] at v

lemma delta_out (h : s ⊧* rca₀) {p q : Form m (n+1)} (hp : (𝚺⁰ 1).Mem p)
    (hq : (𝚷⁰ 1).Mem q) (E : Fin m → Set s.Dom)
    (hE : ∀ i, E i ∈ s.sets) (e : Fin n → s.Dom)
    (eq : ∀ x, At s E (x :> e) p ↔ At s E (x :> e) q) :
    ∃ X ∈ s.sets, ∀ x, x ∈ X ↔ At s E (x :> e) p := by
  have h' := close_out (p := deltaBody p q)
    (Semantics.modelsSet_iff.mp h (.inr ⟨m, n, p, q, hp, hq, rfl⟩)) E hE e
  simp only [At, deltaBody, compBody] at h'
  simp [eval_bmap, Function.comp_def] at h'
  exact h' eq

lemma induction_arith {p : Form m (n+1)} (hp : IsArith p) : IsArith (indBody p) := by
  have imp {k} {a b : Form m k} (ha : IsArith a) (hb : IsArith b) : IsArith (a 🡒 b) :=
    .or _ _ (IsArith.neg ha) hb
  exact imp (.and _ _ (IsArith.rew hp _)
    (.all₁ _ (imp hp (IsArith.rew hp _)))) (.all₁ _ hp)

/-- Select a representative y of x in X with the explicit bound y < x + 1. -/
def saturate : Form 1 1 :=
  ∃¹[ltFormula #0 (succTerm #1)] (eqFormula #0 #1 ⋏ SecondOrder.Semiformula.bvar 0 #0)

theorem bounded_sat : IsBounded saturate := by
  refine .bexs ?_ (.and (.rel _ _) (.bvar _ _))
  simp [succTerm, Semiterm.Operator.operator, Semiterm.Positive.bvar,
    Fin.forall_fin_succ]

end ReverseMath.Monitor.Restricted
