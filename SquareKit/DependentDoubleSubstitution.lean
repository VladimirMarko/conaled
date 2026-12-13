import SquareKit.DependentAdministrativeProofs

/-! A conservative extension by two successive typed substitutions.
Expansion is unconditional. Elimination into the object theory additionally
requires admissibility for the chosen open assumptions. -/
namespace SquareKit.DependentPairJudgments.DoubleSubstitution
open DependentTheoryMaps DependentPairPresentations TypedSubstitution

variable {S : Signature}

inductive Label (R : Rules.{1,1} (Judgment S)) where
  | ordinary (r : R.Label)
  | twice (j : Judgment S) {V W : Type} (Δ : Context S V) (σ : j.Scope → Expr S V)
      (Ω : Context S W) (τ : V → Expr S W)

/-- Keep the full first application. The second obtains its source internally
and has external premises only for the context and components. -/
abbrev rules (R : Rules.{1,1} (Judgment S)) :
    DependentBranchTheoryMaps.Rules.{1,1} (Judgment S) where
  Label := Label R
  Arity := fun r => match r with
    | .ordinary r => Fin (R.count r)
    | @Label.twice _ _ j V _ Δ σ _ _ => (Administrative.rules R).Arity (.substitute j Δ σ) ⊕
        (Unit ⊕ V)
  premise := fun r => match r with
    | .ordinary r => R.premise r
    | .twice j Δ σ Ω τ => Sum.elim
        ((Administrative.rules R).premise (.substitute j Δ σ))
        (fun i => (Administrative.rules R).premise
          (.substitute ⟨_, Δ, j.form.subst σ⟩ Ω τ) (.inr i))
  conclusion := fun r => match r with
    | .ordinary r => R.conclusion r
    | .twice j _Δ σ Ω τ => ⟨_, Ω, (j.form.subst σ).subst τ⟩

variable {R : Rules.{1,1} (Judgment S)} {H K : Judgment S → Type} {j : Judgment S}

abbrev Proof (R : Rules.{1,1} (Judgment S)) (H : Judgment S → Type) (j : Judgment S) :=
  DependentBranchTheoryMaps.Derivation (rules R) H j

def expansion (R : Rules.{1,1} (Judgment S)) :
    DependentBranchTheoryMaps.TheoryMap (rules R) (Administrative.rules R) id where
  certificate r := match r with
    | .ordinary r => .rule (R := Administrative.rules R) (.ordinary r) (fun i => .hyp ⟨i, rfl⟩)
    | .twice j Δ σ Ω τ =>
      .rule (R := Administrative.rules R) (.substitute ⟨_, Δ, j.form.subst σ⟩ Ω τ)
        (fun i => match i with
          | .inl _ => .rule (R := Administrative.rules R) (.substitute j Δ σ) (fun k => .hyp ⟨.inl k, rfl⟩)
          | .inr k => .hyp ⟨.inr k, rfl⟩)

def expand (d : Proof R H j) : Administrative.Proof R H j :=
  (expansion R).transport (fun _ => id) d

theorem expand_graft (d : Proof R H j) (k : ∀ i, H i → Proof R K i) :
    expand (d.graft k) = (expand d).graft (fun i h => expand (k i h)) :=
  (expansion R).transport_graft (fun _ => id) (fun _ => id) k
    (fun i h => expand (k i h)) (fun _ _ => rfl) d

def embed : {i : Judgment S} → Derivation R H i → Proof R H i
  | _, .hyp h => .hyp h
  | _, .rule r ds => .rule (R := rules R) (.ordinary r) (fun i => embed (ds i))

@[simp] theorem expand_embed (d : Derivation R H j) :
    expand (embed d) = Administrative.embed d := by
  induction d with
  | hyp => rfl
  | rule r ds ih =>
    simp only [expand, embed, DependentBranchTheoryMaps.TheoryMap.transport, expansion,
      DependentBranchTheoryMaps.Derivation.graft, Administrative.embed]
    congr 1
    funext i
    exact ih i

variable (laws : Local (R := R) (H := H))
    (stable : ∀ i, H i → Reindexed (R := R) (H := H) i)

def eliminate (localRules : Local (R := R) (H := H))
    (closedUnder : ∀ i, H i → Reindexed (R := R) (H := H) i)
    (d : Proof R H j) : Derivation R H j :=
  Administrative.erase localRules closedUnder (expand d)

include laws stable in
theorem conservative : Nonempty (Proof R H j) ↔ Nonempty (Derivation R H j) :=
  ⟨Nonempty.map (eliminate laws stable), Nonempty.map embed⟩

theorem eliminate_embed (d : Derivation R H j) : eliminate laws stable (embed d) = d := by
  rw [eliminate, expand_embed, Administrative.erase_embed]

/-- Only the assumptions remaining after filling the holes need stability. -/
theorem eliminate_graft (d : Proof R K j) (k : ∀ i, K i → Proof R H i) :
    eliminate laws stable (d.graft k) =
      Administrative.erase laws stable ((expand d).graft (fun i h => expand (k i h))) := by
  rw [eliminate, expand_graft]

/-- A single use can leave the source open while providing the two typed
environments by ordinary derivations. -/
def twice (d : Proof R H j) {V W : Type} (Δ : Context S V) (σ : j.Scope → Expr S V)
    (hs : Typed (R := R) (H := H) j.context Δ σ)
    (Ω : Context S W) (τ : V → Expr S W) (ht : Typed (R := R) (H := H) Δ Ω τ) :
    Proof R H ⟨_, Ω, (j.form.subst σ).subst τ⟩ :=
  .rule (R := rules R) (.twice j Δ σ Ω τ)
    (fun i => match i with
      | .inl (.inl _) => d
      | .inl (.inr (.inl _)) => embed hs.context
      | .inl (.inr (.inr v)) => embed (hs.component v)
      | .inr (.inl _) => embed ht.context
      | .inr (.inr v) => embed (ht.component v))

theorem eliminate_twice (d : Proof R H j) {V W : Type} (Δ : Context S V) (σ : j.Scope → Expr S V)
    (hs : Typed (R := R) (H := H) j.context Δ σ)
    (Ω : Context S W) (τ : V → Expr S W) (ht : Typed (R := R) (H := H) Δ Ω τ) :
    eliminate laws stable (twice d Δ σ hs Ω τ ht) =
      substitute laws stable (substitute laws stable (eliminate laws stable d) Δ σ hs) Ω τ ht := by
  change substitute laws stable (substitute laws stable (eliminate laws stable d) Δ σ
    ⟨eliminate laws stable (embed hs.context), fun v => eliminate laws stable (embed (hs.component v))⟩) Ω τ
    ⟨eliminate laws stable (embed ht.context), fun v => eliminate laws stable (embed (ht.component v))⟩ = _
  simp only [eliminate_embed]

end SquareKit.DependentPairJudgments.DoubleSubstitution
