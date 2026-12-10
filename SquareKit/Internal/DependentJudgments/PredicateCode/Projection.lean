import SquareKit.Internal.DependentJudgments.PredicateCode.Reindexing
import SquareKit.Internal.DependentJudgments.Truncation.Projection

/-! Decoded predicate-family introduction preserves its variable-index context. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace PredicateCode.Projection
variable {V : Type}
abbrev introMap (A : Expression V) : Expression V := .app (.inl (.inr .intro)) ![A]
abbrev decoded (C F : Expression V) : Expression V := holds C (collect C F)

/-- The introduced witness lies over the original variable-index context. -/
abbrev decodedProjectionRule := familySchema (.eq
  (Reindexing.comp (Reindexing.weaken (extend (.var 0) (.var 1)) (decoded (.var 1) (.var 2)))
    (introMap (.var 2)))
  (Reindexing.weaken (extend (.var 0) (.var 1)) (.var 2)))

def decodedProjectionDerivation : Derivation theory
    (List.ofFn decodedProjectionRule.premise) decodedProjectionRule.conclusion := by
  let Ω := List.ofFn decodedProjectionRule.premise
  have hf : Derivation theory Ω (family (extend (.var 0) (.var 1)) (.var 2)) :=
    .hypothesis (List.mem_ofFn.mpr ⟨1, rfl⟩)
  have hp := Derivation.rule (T := theory) (Γ := Ω) (.inl (.inr .introOver))
    ![extend (.var 0) (.var 1), .var 2]
    (Fin.cases (by
      convert hf using 1
      simp [theory, Theory.extend, Truncation.theory, Truncation.rule,
        Truncation.introOverRule, Truncation.familySchema, Rule.inl, Atom.inl,
        Atom.subst, Term.inl, Term.subst, Truncation.family, family]
      funext i; fin_cases i <;> rfl) (fun i => nomatch i))
  have over : Derivation theory Ω (.eq
      (Reindexing.comp (Reindexing.weaken (extend (.var 0) (.var 1)) (trunc (.var 2)))
        (introMap (.var 2)))
      (Reindexing.weaken (extend (.var 0) (.var 1)) (.var 2))) := by
    convert hp using 1
    simp [theory, Theory.extend, Truncation.theory, Truncation.rule,
      Truncation.introOverRule, Truncation.familySchema, Rule.inl, Atom.inl,
      Atom.subst, Term.inl, Term.subst, FinitaryTerm.bind,
      Truncation.comp, Truncation.weaken, Truncation.trunc, Truncation.introMap,
      Reindexing.comp, Reindexing.weaken, trunc, introMap]
    all_goals repeat' first | rfl | constructor | (funext i; fin_cases i) |
      apply congrArg (Term.app (S := signature) _)
  have beta : Derivation theory Ω (.eq (decoded (.var 1) (.var 2)) (trunc (.var 2))) :=
    collectBetaDerivation
  have wp : Derivation theory Ω (.eq
      (Reindexing.weaken (extend (.var 0) (.var 1)) (decoded (.var 1) (.var 2)))
      (Reindexing.weaken (extend (.var 0) (.var 1)) (trunc (.var 2)))) :=
    Derivation.congruence (T := theory) (.inl (.inl (.inl (.inl (.inl .weaken)))))
      (Fin.cases (.reflexive _) (Fin.cases beta (fun i => nomatch i)))
  exact (Derivation.congruence (T := theory) (.inl (.inl (.inl (.inl (.inl .comp)))))
    (Fin.cases wp (Fin.cases (.reflexive _) (fun i => nomatch i)))).transitive over

end PredicateCode.Projection
end SquareKit.Internal.DependentJudgments
