import Examples.UnaryTable

namespace UnaryBody
open VariantCheck
open SquareKit.Author SquareKit.DependentTheoryMaps

private def liftVariant : OperationMap sig (signature Unit) where
  operation s xs := match s with
    | .inspectBoth => .app (none : Option Unit) xs
    | .change => .app (some ()) xs
  natural := by intro V W f s a; cases s <;> rfl

private def lowerVariant : OperationMap (signature Unit) sig where
  operation s xs := match s with
    | none => .app Symbol.inspectBoth xs
    | some _ => .app Symbol.change xs
  natural := by intro V W f s a; cases s <;> rfl

/-- Reindex syntax by giving each operation a meaning-preserving implementation. -/
theorem meaning_map {S T : Binding} (m : OperationMap S T) {A : Type}
    (a : ActionOn S A) (b : ActionOn T A)
    (h : ∀ {V : Type} (ρ : V → A) (s : S.Symbol)
      (xs : ∀ i, Raw T (Extended (S.binds s i) V)),
      meaningOf T A b V ρ (m.operation s xs) =
        a s (fun i ys => meaningOf T A b _ (Sum.elim ys ρ) (xs i)))
    (V : Type) (ρ : V → A) (t : Raw S V) :
    meaningOf T A b V ρ (m.act t) = meaningOf S A a V ρ t := by
  induction t with
  | var x => rfl
  | app s xs ih =>
    rw [OperationMap.act,h]
    exact congrArg (a s) (funext fun i => funext fun ys => ih i (Sum.elim ys ρ))

def one {A : Type} (u : A → A) (test : (A → A) → A) : Model Unit A :=
  ⟨fun _ => u, test⟩

private theorem lift_eval {A V : Type} (u : A → A) (test : (A → A) → A)
    (ρ : V → A) (t : Raw sig V) :
    (one u test).eval ρ (liftVariant.act t) = meaningOf sig A (actions test u) V ρ t :=
  meaning_map liftVariant _ (one u test).actions (by intro W env s xs; cases s <;> rfl) V ρ t

private theorem lower_eval {A V : Type} (u : A → A) (test : (A → A) → A)
    (ρ : V → A) (t : Raw (signature Unit) V) :
    meaningOf sig A (actions test u) V ρ (lowerVariant.act t) = (one u test).eval ρ t :=
  meaning_map lowerVariant (one u test).actions _ (by intro W env s xs; cases s <;> rfl) V ρ t

def transfer (u : Fin 4 → Fin 4) :=
  check (fun x y => report x = y) (one u inspectBoth) (one id sample)

#eval [transfer id, transfer swap, transfer alter]
theorem transfer_iff (u : Fin 4 → Fin 4) : transfer u = true ↔ Agrees u id := by
  rw [transfer,check_iff]
  constructor
  · intro h V ρ t
    rw [← lift_eval, ← lift_eval id]
    exact h V ρ (report ∘ ρ) (fun _ => rfl) (liftVariant.act t)
  · intro h V ρ τ e t
    have eq : report ∘ ρ = τ := funext e
    subst τ
    rw [← lower_eval, ← lower_eval id]
    exact h V ρ (lowerVariant.act t)

private theorem initial : transfer id = true := (transfer_iff id).mpr all_terms
private theorem positive : transfer swap = true := (transfer_iff swap).mpr swap_agrees
private theorem negative : transfer alter = false :=
  Bool.eq_false_iff.mpr (mt (transfer_iff alter).mp alter_fails)

end UnaryBody
