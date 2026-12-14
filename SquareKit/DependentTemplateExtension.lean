import SquareKit.DependentTemplateComposition

/-! Include old syntax into an extension by nonbinding operations.
The lifted translation fixes the extra symbols and agrees on old trees. -/
namespace SquareKit.DependentTheoryMaps.TemplateMap
variable {S T : Signature} {M N : Metavariables}

def addSymbols (S : Signature) (M : Metavariables) : SyntaxMap S (extend S M) :=
  .ofOperations { operation := fun s es => Expr.app (.inl s) es
                  natural := fun _ _ _ => rfl }

theorem add_instantiate (ρ : X → Expr S V) (a : Assignment S M V)
    (e : Expr (extend S M) X) :
    instantiate (fun x => (addSymbols S N).act (ρ x))
      (fun m => (addSymbols S N).act (a m)) (includeBody N e) =
      (addSymbols S N).act (instantiate ρ a e) := by
  induction e generalizing V with
  | var => rfl
  | @app X s es ih =>
    cases s with
    | inl t =>
      change Expr.app (S := extend S N) (.inl t) _ = Expr.app (S := extend S N) (.inl t) _
      congr 1
      funext i
      have h := ih i (Expr.lift ρ) (a.weaken (S.binds t i))
      rw [SyntaxMap.act_lift, SyntaxMap.act_weaken] at h
      exact h
    | inr m =>
      change Expr.subst _ ((addSymbols S N).act (a m)) =
        (addSymbols S N).act (Expr.subst _ (a m))
      erw [(addSymbols S N).substitution]
      congr 1
      funext x
      cases x with
      | inl i =>
        have hz : (fun x : Fin 0 ⊕ X => (addSymbols S N).act (Sum.elim Fin.elim0 ρ x)) =
            Sum.elim Fin.elim0 (fun x => (addSymbols S N).act (ρ x)) := by
          funext x
          cases x with
          | inl z => exact Fin.elim0 z
          | inr => rfl
        have h := ih i (Sum.elim Fin.elim0 ρ) a
        rw [hz] at h
        exact h
      | inr v => rfl

theorem lifted_add (G : TemplateMap S T) (e : Expr S V) :
    (liftedSyntax G M).act ((addSymbols S M).act e) =
      (addSymbols T M).act ((toSyntax G).act e) := by
  induction e with
  | var => rfl
  | @app V s es ih =>
    change instantiate Empty.elim
      (fun i => (liftedSyntax G M).act ((addSymbols S M).act (es i)))
      (includeBody M (G s)) =
      (addSymbols T M).act (instantiate Empty.elim (fun i => (toSyntax G).act (es i)) (G s))
    rw [← add_instantiate]
    congr 1
    · funext x; exact x.elim
    · funext i; exact ih i

end SquareKit.DependentTheoryMaps.TemplateMap
