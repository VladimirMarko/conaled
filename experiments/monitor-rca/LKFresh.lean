import LKContexts

/-! Only finitely many names matter in a finite context. Sending a fresh name to
zero and shifting the other names turns an instance into exactly the premise
of the corresponding universal rule. -/

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
open Filter
variable {N n : ℕ}

def SameOff (i : ℕ) (s f : ℕ → ℕ) : Prop := ∀ j, j ≠ i → s j = f j

theorem finite_terms {k : ℕ} (ts : Fin k → Semiterm ℒₒᵣ ℕ n) :
    ∀ᶠ i in atTop, ∀ f g : ℕ → ℕ, SameOff i f g →
      (fun j => FirstOrder.Rew.rewriteMap f (ts j)) =
        (fun j => FirstOrder.Rew.rewriteMap g (ts j)) := by
  suffices h : ∀ t : Semiterm ℒₒᵣ ℕ n, ∀ᶠ i in atTop, ∀ f g : ℕ → ℕ, SameOff i f g →
      FirstOrder.Rew.rewriteMap f t = FirstOrder.Rew.rewriteMap g t by
    filter_upwards [eventually_all.mpr (fun j => h (ts j))] with i hi f g e
    exact funext fun j => hi j f g e
  intro t
  induction t with
  | bvar => exact Eventually.of_forall fun _ _ _ _ => rfl
  | fvar j =>
    filter_upwards [eventually_gt_atTop j] with i hi f g e
    simp [e j hi.ne]
  | func r v ih =>
    filter_upwards [eventually_all.mpr ih] with i hi f g e
    simp only [FirstOrder.Rew.func, Semiterm.func.injEq, heq_eq_eq, true_and]
    exact funext fun j => hi j f g e

theorem finite_term (t : Semiterm ℒₒᵣ ℕ n) :
    ∀ᶠ i in atTop, ∀ f g : ℕ → ℕ, SameOff i f g →
      FirstOrder.Rew.rewriteMap f t = FirstOrder.Rew.rewriteMap g t := by
  filter_upwards [finite_terms (fun _ : Fin 1 => t)] with i hi f g e
  exact congrFun (hi f g e) 0

theorem finite_names (p : F N n) :
    ∀ᶠ i in atTop, ∀ s f u g : ℕ → ℕ, SameOff i s u → SameOff i f g →
      liftNames s f p = liftNames u g p := by
  induction p using SecondOrder.Semiformula.rec'
  case hRel r v =>
    filter_upwards [finite_terms v] with i hi s f u g a b
    simp [liftNames, SecondOrder.Semiformula.rew_rel, hi f g b]
  case hNrel r v =>
    filter_upwards [finite_terms v] with i hi s f u g a b
    simp [liftNames, SecondOrder.Semiformula.rew_nrel, hi f g b]
  case hBvar x t | hNbvar x t =>
    filter_upwards [finite_term t] with i hi s f u g a b
    simp [liftNames, hi f g b]
  case hFvar x t | hNfvar x t =>
    filter_upwards [finite_term t, eventually_gt_atTop x] with i hi hx s f u g a b
    simp [liftNames, hi f g b, a x hx.ne]
  case hAnd p q ih jh | hOr p q ih jh =>
    filter_upwards [ih, jh] with i hi hj s f u g a b
    simp [liftNames] at *
    exact ⟨hi s f u g a b, hj s f u g a b⟩
  all_goals
    first
    | exact Eventually.of_forall fun _ _ _ _ _ _ _ => rfl
    | rename_i p ih
      filter_upwards [ih] with i hi s f u g a b
      simp [liftNames] at *
      rw [hi s f u g a b]

theorem finite_context (Γ : Q) :
    ∀ᶠ i in atTop, ∀ s f u g : ℕ → ℕ, SameOff i s u → SameOff i f g →
      Γ.map (liftNames s f) = Γ.map (liftNames u g) := by
  induction Γ using Multiset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ _ _ _ _ _ => rfl
  | cons p Γ ih =>
    filter_upwards [finite_names p, ih] with i hp h s f u g a b
    simp only [Multiset.map_cons, hp s f u g a b, h s f u g a b]

end ReverseMath.Monitor.Restricted

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
variable {n N K : ℕ} (s f : ℕ → ℕ)

abbrev T := Semiterm ℒₒᵣ ℕ 0
abbrev atom (i : ℕ) : F 0 1 := SecondOrder.Semiformula.fvar i #0

lemma lift_sub_num (p : F 0 1) (t : T) :
    liftNames s f (p/[t]) = (liftNames s f p)/[FirstOrder.Rew.rewriteMap f t] := by
  unfold liftNames FirstOrder.Rewriting.subst
  rw [←SecondOrder.Rew.app_comm_subst, ←FirstOrder.TransitiveRewriting.comp_app,
    ←FirstOrder.TransitiveRewriting.comp_app]
  congr 3
  ext i
  · cases i using Fin.cases
    · simp [FirstOrder.Rew.comp_app]
    · exact Fin.elim0 ‹Fin 0›
  · simp [FirstOrder.Rew.comp_app]

lemma lift_free_num (p : F 0 1) :
    (liftNames s f p).free₀ = (liftNames s (Nat.succ ∘ f) p)/[&0] := by
  unfold liftNames SecondOrder.Semiproposition.free₀ FirstOrder.Rewriting.free FirstOrder.Rewriting.subst
  rw [commute, ←SecondOrder.Rew.app_comm_subst, ←FirstOrder.TransitiveRewriting.comp_app,
    ←FirstOrder.TransitiveRewriting.comp_app]
  congr 3
  ext i
  · cases i using Fin.lastCases
    · simp [FirstOrder.Rew.comp_app]
    · exact Fin.elim0 ‹Fin 0›
  · simp [FirstOrder.Rew.comp_app]

lemma lift_free_set (p : F 1 0) :
    (liftNames s f p).free₁ = (liftNames (Nat.succ ∘ s) f p)/⟦atom 0⟧ := by
  unfold liftNames SecondOrder.Semiproposition.free₁ SecondOrder.Semiproposition.subst₁
  rw [← SecondOrder.Rew.app_comp, ← SecondOrder.Rew.app_comp]
  congr 2
  ext i
  · cases i using Fin.lastCases
    · simp [atom, SecondOrder.Rew.free]
    · exact Fin.elim0 ‹Fin 0›
  · simp

def SimpleMap (w : SecondOrder.Rew ℒₒᵣ ℕ N ℕ K ℕ) : Prop :=
  ∀ x, (∃ y, w.bv x = SecondOrder.Semiformula.bvar y #0) ∨
    (∃ y, w.bv x = SecondOrder.Semiformula.fvar y #0)

lemma simple_q {w : SecondOrder.Rew ℒₒᵣ ℕ N ℕ K ℕ} (h : SimpleMap w) : SimpleMap w.q := by
  intro x
  cases x using Fin.cases with
  | zero => exact .inl ⟨0, rfl⟩
  | succ x =>
    rcases h x with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact .inl ⟨y.succ, by simp [hy]⟩
    · exact .inr ⟨y, by simp [hy]⟩

lemma commute_simple (p : F N n) (w : SecondOrder.Rew ℒₒᵣ ℕ N ℕ K ℕ)
    (h : SimpleMap w) (j : ∀ i, w.fv i = SecondOrder.Semiformula.fvar i #0) :
    FirstOrder.Rew.rewriteMap f ▹ w.app p = w.app (FirstOrder.Rew.rewriteMap f ▹ p) := by
  induction p using SecondOrder.Semiformula.rec' generalizing K
  case hBvar x t | hNbvar x t => rcases h x with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp [hy]
  all_goals simp [*, SecondOrder.Semiformula.rew_rel, SecondOrder.Semiformula.rew_nrel, simple_q h]

lemma lift_sub_set (p : F 1 0) (i : ℕ) :
    liftNames s f (p/⟦atom i⟧) = (liftNames s f p)/⟦atom (s i)⟧ := by
  have a : SimpleMap (SecondOrder.Rew.subst ![atom i]) := by
    intro x
    exact .inr ⟨i, by rw [Subsingleton.elim x (0 : Fin 1)]; rfl⟩
  unfold liftNames SecondOrder.Semiproposition.subst₁
  rw [commute_simple f p _ a (fun _ => rfl), ← SecondOrder.Rew.app_comp, ← SecondOrder.Rew.app_comp]
  congr 2
  ext x
  · rw [Subsingleton.elim x (0 : Fin 1)]
    simp [atom]
  · simp

end ReverseMath.Monitor.Restricted

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
open Filter
variable {Γ : Q}

def newName (i : ℕ) (v : ℕ → ℕ) := Function.update (Nat.succ ∘ v) i 0

lemma same (i : ℕ) (f : ℕ → ℕ) : SameOff i (newName i f) (Nat.succ ∘ f) :=
  fun _ h => Function.update_of_ne h _ _

lemma fresh_num (p : F 0 1) (h : ¬ Refuted (Γ + ⦃∀¹ p⦄)) :
    ∃ i : ℕ, ¬ Refuted (Γ + ⦃p/[&i]⦄) := by
  obtain ⟨i, c, b⟩ := ((finite_context Γ).and (finite_names p)).exists
  refine ⟨i, fun no => h ?_⟩
  intro s f
  obtain ⟨a, ha, ⟨d⟩⟩ := no s (newName i f)
  refine ⟨a, ha, ?_⟩
  have l : ((Γ.map (liftNames s f) + (∼a).map emb : Q).map SecondOrder.Semiproposition.shift₀) =
      Γ.map (liftNames s (Nat.succ ∘ f)) + (∼a).map emb := by
    simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, lift_num, fixed_num]
  have m : liftNames s f (∀¹ p) = ∀¹ liftNames s f p := by simp [liftNames]
  rw [Multiset.map_add, Multiset.map_atom, m, add_right_comm]
  rw [Multiset.map_add, Multiset.map_atom, lift_sub_num,
    c s _ s _ (fun _ _ => rfl) (same i f), b s _ s _ (fun _ _ => rfl) (same i f),
    FirstOrder.Rew.rewriteMap_fvar, add_right_comm, ← l] at d
  have z : newName i f i = 0 := Function.update_self _ _ _
  rw [z, ← lift_free_num] at d
  exact ⟨⟨.all₁ d.val, .all₁ d.property⟩⟩

lemma fresh_set (p : F 1 0) (h : ¬ Refuted (Γ + ⦃∀² p⦄)) :
    ∃ i : ℕ, ¬ Refuted (Γ + ⦃p/⟦atom i⟧⦄) := by
  obtain ⟨i, c, b⟩ := ((finite_context Γ).and (finite_names p)).exists
  refine ⟨i, fun no => h ?_⟩
  intro s f
  obtain ⟨a, ha, ⟨d⟩⟩ := no (newName i s) f
  refine ⟨a, ha, ?_⟩
  have l : ((Γ.map (liftNames s f) + (∼a).map emb : Q).map SecondOrder.Semiproposition.shift₁) =
      Γ.map (liftNames (Nat.succ ∘ s) f) + (∼a).map emb := by
    simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, lift_set, fixed_set]
  have m : liftNames s f (∀² p) = ∀² liftNames s f p := by simp [liftNames]
  rw [Multiset.map_add, Multiset.map_atom, m, add_right_comm]
  rw [Multiset.map_add, Multiset.map_atom, lift_sub_set,
    c _ f _ f (same i s) (fun _ _ => rfl), b _ f _ f (same i s) (fun _ _ => rfl),
    add_right_comm, ← l] at d
  have z : newName i s i = 0 := Function.update_self _ _ _
  rw [z, ← lift_free_set] at d
  exact ⟨⟨.all₂ d.val, .all₂ d.property⟩⟩

end ReverseMath.Monitor.Restricted
