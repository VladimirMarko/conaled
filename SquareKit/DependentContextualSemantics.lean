import SquareKit.DependentContextualAxioms

/-! Interpret raw binding syntax on an ambient carrier. Each argument is
a function of exactly its bound variables. Interpret judgments only at
assignments respecting all telescope lookups. -/
namespace SquareKit.DependentPairJudgments.Contextual
open DependentTheoryMaps DependentPairPresentations

structure Algebra (S : Signature) (D : Type) where
  op : (s : S.Symbol) → ((i : Fin (S.arity s)) → (Fin (S.binds s i) → D) → D) → D
  IsType : D → Prop
  Has : D → D → Prop

namespace Algebra
variable {S : Signature} {D V W : Type} (M : Algebra S D)

def eval : {V : Type} → (V → D) → Expr S V → D
  | _, ρ, .var x => ρ x
  | _, ρ, .app s a => M.op s fun i xs => eval (Sum.elim xs ρ) (a i)

theorem rename (ρ : W → D) (f : V → W) (t : Expr S V) :
    M.eval ρ (Expr.rename f t) = M.eval (ρ ∘ f) t := by
  induction t generalizing W with
  | var => rfl
  | app s a ih =>
    simp only [Expr.rename, eval]
    congr 1
    funext i xs
    rw [ih]
    congr 1
    funext v
    cases v <;> rfl

theorem subst (ρ : W → D) (σ : V → Expr S W) (t : Expr S V) :
    M.eval ρ (Expr.subst σ t) = M.eval (M.eval ρ ∘ σ) t := by
  induction t generalizing W with
  | var => rfl
  | app s a ih =>
    simp only [Expr.subst, eval]
    congr 1
    funext i xs
    rw [ih]
    congr 1
    funext v
    cases v with
    | inl => rfl
    | inr v => exact M.rename _ _ (σ v)

abbrev push (ρ : V → D) (x : D) : Fin 1 ⊕ V → D := Sum.elim (fun _ => x) ρ

theorem inst (ρ : V → D) (B : Expr S (Fin 1 ⊕ V)) (t : Expr S V) :
    M.eval ρ (Elimination.instantiate B t) = M.eval (push ρ (M.eval ρ t)) B := by
  rw [Elimination.instantiate, subst]
  congr 1
  funext v
  cases v <;> rfl

/-- The lookup expressions include weakening to the full telescope. -/
def Fits (Γ : Context S V) (ρ : V → D) : Prop :=
  ∀ v, M.Has (ρ v) (M.eval ρ (Γ.lookup v))

theorem extend {Γ : Context S V} {ρ : V → D} (h : M.Fits Γ ρ)
    {x : D} {A : Expr S V} (hx : M.Has x (M.eval ρ A)) :
    M.Fits (.extend Γ A) (push ρ x) := by
  intro v
  cases v with
  | inl => rw [Context.lookup, rename]; exact hx
  | inr v => rw [Context.lookup, rename]; exact h v

/-- Contexts restrict assignments separately. An equation checks the left
endpoint and requires equality of meanings in the ambient carrier. -/
def Holds (ρ : V → D) : Form S V → Prop
  | .ctx => True
  | .type A => M.IsType (M.eval ρ A)
  | .term a A => M.Has (M.eval ρ a) (M.eval ρ A)
  | .typeEq A B => M.IsType (M.eval ρ A) ∧ M.eval ρ A = M.eval ρ B
  | .termEq a b A => M.Has (M.eval ρ a) (M.eval ρ A) ∧ M.eval ρ a = M.eval ρ b

def Valid (j : Judgment S) : Prop :=
  ∀ ρ, M.Fits j.context ρ → M.Holds ρ j.form

theorem valid_instance {j : Judgment S} (h : M.Valid j) {ρ : V → D}
    {σ : j.Scope → Expr S V}
    (hs : ∀ v, M.Has (M.eval ρ (σ v)) (M.eval ρ (Expr.subst σ (j.context.lookup v)))) :
    M.Holds ρ (j.form.subst σ) := by
  simp only [subst] at hs
  have p := h (M.eval ρ ∘ σ) hs
  cases e : j.form <;> simp only [e, Form.subst, Holds, subst] at p ⊢ <;> exact p

def Sound (s : Schema S) : Prop :=
  (∀ i, M.Valid (s.premises.get i)) → M.Valid s.conclusion

theorem structural (r : StructuralRule S) : M.Sound r.schema := by
  intro h
  cases r <;> simp only [StructuralRule.schema, Valid, Judgment.ctx, Judgment.term, Judgment.type,
    Judgment.typeEq, Judgment.termEq] at h ⊢ <;> intro ρ g
  case empty => trivial
  case extend => trivial
  case «variable» Γ v => exact g v
  case weaken Γ A φ =>
    change M.Fits (.extend Γ A) ρ at g
    have p := h ⟨2, by simp⟩ (ρ ∘ Sum.inr) (fun v => by
      have hv : M.Has (ρ (.inr v)) (M.eval ρ ((Context.extend Γ A).lookup (.inr v))) := g (.inr v)
      simp only [Context.lookup, rename] at hv
      exact hv)
    change M.Holds _ φ at p
    change M.Holds _ (φ.rename _)
    cases φ <;> simp only [Form.rename, Holds, rename] <;> exact p
  case typeRefl | termRefl => exact ⟨h ⟨0, by simp⟩ ρ g, rfl⟩
  case typeSymm | termSymm =>
    obtain ⟨p, e⟩ := h ⟨0, by simp⟩ ρ g
    exact ⟨e ▸ p, e.symm⟩
  case typeTrans | termTrans =>
    obtain ⟨p, e⟩ := h ⟨0, by simp⟩ ρ g
    exact ⟨p, e.trans (h ⟨1, by simp⟩ ρ g).2⟩
  case convert Γ a A B =>
    change M.Has (M.eval ρ a) (M.eval ρ B)
    have e := (h ⟨1, by simp⟩ ρ g).2
    exact e ▸ h ⟨0, by simp⟩ ρ g
  case convertEq =>
    obtain ⟨p, e⟩ := h ⟨0, by simp⟩ ρ g
    exact ⟨(h ⟨1, by simp⟩ ρ g).2 ▸ p, e⟩
  case familyCong Γ A B a b =>
    obtain ⟨p, e⟩ := h ⟨3, by simp⟩ ρ g
    change M.IsType _ ∧ M.eval ρ (Elimination.instantiate B a) = M.eval ρ (Elimination.instantiate B b)
    rw [inst, inst]
    exact ⟨h ⟨2, by simp⟩ _ (M.extend g p), congrArg (fun x => M.eval (push ρ x) B) e⟩

/-- Interpret any tree using just the rows and semantic validity of the holes. -/
theorem sound {L : Type 1} {row : L → Judgment S} (rows : ∀ l, M.Valid (row l))
    {H : Judgment S → Type} (holes : ∀ j, H j → M.Valid j)
    {j : Judgment S} (d : Derivation (rules row) H j) : M.Valid j := by
  induction d with
  | hyp h => exact holes _ h
  | rule r ds ih =>
    cases r with
    | core r => exact M.structural r ih
    | given l => exact rows l
    | use l Δ σ e =>
      intro ρ g
      apply M.valid_instance (rows l) (σ := σ)
      intro v
      have h := ih (Fin.succ (e.symm v))
      simp only [Fin.cases_succ, Equiv.apply_symm_apply] at h
      exact h ρ g


/-- A typed assignment induces a function on environments, even with
open derivations of its components, provided the holes are valid. -/
theorem assignment {L : Type 1} {row : L → Judgment S} (rows : ∀ l, M.Valid (row l))
    {H : Judgment S → Type} (holes : ∀ j, H j → M.Valid j)
    {Γ : Context S V} {Δ : Context S W} {σ : V → Expr S W}
    (ts : TypedSubstitution.Typed (R := rules row) (H := H) Γ Δ σ)
    {ρ : W → D} (h : M.Fits Δ ρ) : M.Fits Γ (M.eval ρ ∘ σ) := by
  intro v
  have p := M.sound rows holes (ts.component v) ρ h
  change M.Has (M.eval ρ (σ v)) (M.eval ρ (Expr.subst σ (Γ.lookup v))) at p
  rw [subst] at p
  exact p

end Algebra
end SquareKit.DependentPairJudgments.Contextual
