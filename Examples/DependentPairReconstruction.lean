import Examples.DependentPairTheoryModels

/-! The exact obstruction to full dependent splitting in set families. -/
namespace SquareKit.DependentPairTheoryModels.ProjectionModel
universe w u v z
variable {Γ : Type w} {A : Γ → Type u} {B : (γ : Γ) → A γ → Type v}
  (M : ProjectionModel A B)

def fields (γ : Γ) (p : M.Pair γ) : Sigma (B γ) := ⟨M.first γ p, M.second γ p⟩

def build (γ : Γ) (t : Sigma (B γ)) := M.pair γ t.1 t.2

theorem fields_build (γ : Γ) (t : Sigma (B γ)) : M.fields γ (M.build γ t) = t := by
  rcases t with ⟨x,y⟩
  have same {i j : A γ} {a : B γ i} {b : B γ j} (h : i = j)
      (e : castFiber (B γ) h a = b) : HEq a b := by
    subst j
    exact heq_of_eq e
  exact Sigma.ext (M.first_beta γ x y) (same _ (M.second_beta γ x y))

def eliminate (h : M.Eta) (γ : Γ) (C : M.Pair γ → Type z)
    (branch : ∀ a b, C (M.pair γ a b)) (p : M.Pair γ) : C p :=
  castFiber C (h γ p) (branch (M.first γ p) (M.second γ p))

theorem eliminate_beta (h : M.Eta) (γ : Γ) (C : M.Pair γ → Type z)
    (branch : ∀ a b, C (M.pair γ a b)) (a : A γ) (b : B γ a) :
    M.eliminate h γ C branch (M.pair γ a b) = branch a b := by
  have step (s t : Sigma (B γ)) (e : s = t) :
      castFiber C (congrArg (M.build γ) e) (branch s.1 s.2) = branch t.1 t.2 := by
    subst t
    rfl
  exact step _ _ (M.fields_build γ ⟨a,b⟩)

theorem eliminate_reindex (h : M.Eta) {Δ : Type*} (σ : Δ → Γ) (δ : Δ)
    (C : M.Pair (σ δ) → Type z) (branch : ∀ a b, C (M.pair (σ δ) a b))
    (p : M.Pair (σ δ)) :
    (M.reindex σ).eliminate (fun x => h (σ x)) δ C branch p =
      M.eliminate h (σ δ) C branch p := rfl

/-- Even without a demanded computation rule, the motive asking for
reconstruction forces eta. Small motives suffice. -/
theorem eta_iff :
    M.Eta ↔ Nonempty ((γ : Γ) → (C : M.Pair γ → Type) →
      (∀ a b, C (M.pair γ a b)) → ∀ p, C p) := by
  constructor
  · exact fun h => ⟨M.eliminate h⟩
  · rintro ⟨f⟩ γ p
    exact (f γ (fun q => PLift (M.build γ (M.fields γ q) = q))
      (fun a b => ⟨congrArg (M.build γ) (M.fields_build γ ⟨a,b⟩)⟩) p).down

theorem invisible (γ : Γ) (a : A γ) (b : B γ a) :
    ¬ Nonempty ((δ : Γ) → (C : (flagged A B).Pair δ → Type) →
      (∀ x y, C ((flagged A B).pair δ x y)) → ∀ p, C p) :=
  fun h => flagged_eta_failure A B γ a b (((flagged A B).eta_iff).mpr h)

end SquareKit.DependentPairTheoryModels.ProjectionModel
