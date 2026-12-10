import SquareKit.Internal.DependentJudgments.Proposition.Pairwise

/-! Predicate-code encoding and permitted recovery of proposition families. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Proposition.Normalization
open GuardedTheory Syntax
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ A B C F c t e i n d σ : Expression V}
abbrev family := @Syntax.family
abbrev term := @Syntax.term
abbrev proposition := @Syntax.proposition
abbrev extend := @Syntax.extend
abbrev weaken := @Syntax.weaken
abbrev subTy := @Syntax.subTy
abbrev subTm := @Syntax.subTm
abbrev generic := @Syntax.generic
abbrev identity := @Syntax.identity
abbrev pi := @Syntax.pi
abbrev isPropType := @Syntax.isPropType
abbrev trunc := @Syntax.trunc
abbrev eliminate := @Syntax.eliminate
abbrev Ty (Γ A : Expression V) := Derivation theory Ω (family Γ A)
abbrev Tm (Γ A t : Expression V) := Derivation theory Ω (term Γ A t)
abbrev substitution (Δ Γ σ : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl .substitution)))))) ![Δ,Γ,σ]
abbrev Sub (Δ Γ σ : Expression V) := Derivation theory Ω (substitution Δ Γ σ)
abbrev Equal (a b : Expression V) := Derivation theory Ω (.eq a b)
abbrev PropTy (Γ A : Expression V) := Derivation theory Ω (proposition Γ A)
abbrev codes (C : Expression V) : Expression V := .app (.inl (.inr .codes)) ![C]
abbrev holds (C c : Expression V) : Expression V := .app (.inl (.inr .holds)) ![C,c]
abbrev collect (C F : Expression V) : Expression V := .app (.inl (.inr .collect)) ![C,F]
abbrev introMap (F : Expression V) : Expression V := .app (.inl (.inl (.inr .intro))) ![F]
abbrev normalCode (C F : Expression V) := collect C F
abbrev decoded (C F : Expression V) := holds C (normalCode C F)
private def liftPredicate {W : Type} (e : PredicateCode.Expression W) : Expression W := e.inl Proposition.extraSignature
private def liftPredicateJudgment {W : Type} (e : PredicateCode.Judgment W) : Judgment W := e.inl Proposition.extraSignature
private def liftTruncation {W : Type} (e : Truncation.Expression W) : Expression W := (e.inl PredicateCode.extraSignature).inl Proposition.extraSignature
private def liftTruncationJudgment {W : Type} (e : Truncation.Judgment W) : Judgment W := (e.inl PredicateCode.extraSignature).inl Proposition.extraSignature
private def recognize (hF : Ty (Ω := Ω) Δ F) (ht : Tm (Ω := Ω) Δ (isPropType Δ F) t) : PropTy (Ω := Ω) Δ F := Authoring.recognize Δ F t hF ht
private def recover (hF : Ty (Ω := Ω) Δ F) (ht : Tm (Ω := Ω) Δ (isPropType Δ F) t) := Authoring.recover Δ F t hF ht
private def Tm.convert (ht : Tm (Ω := Ω) Γ A t) (h : Equal (Ω := Ω) A B) : Tm (Ω := Ω) Γ B t :=
  Derivation.conversion (T := theory) (.inl (.inl (.inl (.inl (.inl (.inl .term))))))
    (Fin.cases (.reflexive Γ) (Fin.cases h (Fin.cases (.reflexive t) (fun j => nomatch j)))) ht
@[local simp] private theorem liftPredicate_family_normal (a0 a1 : PredicateCode.Expression V) :
    liftPredicateJudgment (PredicateCode.family a0 a1) = family (liftPredicate a0) (liftPredicate a1) := by
  simp only [liftPredicateJudgment, liftPredicate, family, Atom.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftPredicate_term_normal (a0 a1 a2 : PredicateCode.Expression V) :
    liftPredicateJudgment (PredicateCode.term a0 a1 a2) = term (liftPredicate a0) (liftPredicate a1) (liftPredicate a2) := by
  simp only [liftPredicateJudgment, liftPredicate, term, Atom.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftPredicate_extend_normal (a0 a1 : PredicateCode.Expression V) :
    liftPredicate (PredicateCode.extend a0 a1) = extend (liftPredicate a0) (liftPredicate a1) := by
  simp only [liftPredicate, liftPredicate, extend, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftPredicate_codes_normal (a0 : PredicateCode.Expression V) :
    liftPredicate (PredicateCode.codes a0) = codes (liftPredicate a0) := by
  simp only [liftPredicate, liftPredicate, codes, Term.inl]
  congr 1
  funext j
  fin_cases j ; rfl
@[local simp] private theorem liftPredicate_holds_normal (a0 a1 : PredicateCode.Expression V) :
    liftPredicate (PredicateCode.holds a0 a1) = holds (liftPredicate a0) (liftPredicate a1) := by
  simp only [liftPredicate, liftPredicate, holds, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftPredicate_collect_normal (a0 a1 : PredicateCode.Expression V) :
    liftPredicate (PredicateCode.collect a0 a1) = collect (liftPredicate a0) (liftPredicate a1) := by
  simp only [liftPredicate, liftPredicate, collect, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftPredicate_trunc_normal (a0 : PredicateCode.Expression V) :
    liftPredicate (PredicateCode.trunc a0) = trunc (liftPredicate a0) := by
  simp only [liftPredicate, liftPredicate, trunc, Term.inl]
  congr 1
  funext j
  fin_cases j ; rfl
@[local simp] private theorem liftPredicate_var {W : Type} (v : W) : liftPredicate (Term.var v) = Term.var v := rfl
@[local simp] private theorem liftTruncation_family_normal (a0 a1 : Truncation.Expression V) :
    liftTruncationJudgment (Truncation.family a0 a1) = family (liftTruncation a0) (liftTruncation a1) := by
  simp only [liftTruncationJudgment, liftTruncation, family, Atom.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftTruncation_term_normal (a0 a1 a2 : Truncation.Expression V) :
    liftTruncationJudgment (Truncation.term a0 a1 a2) = term (liftTruncation a0) (liftTruncation a1) (liftTruncation a2) := by
  simp only [liftTruncationJudgment, liftTruncation, term, Atom.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftTruncation_substitution_normal (a0 a1 a2 : Truncation.Expression V) :
    liftTruncationJudgment (Truncation.substitution a0 a1 a2) = substitution (liftTruncation a0) (liftTruncation a1) (liftTruncation a2) := by
  simp only [liftTruncationJudgment, liftTruncation, substitution, Atom.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftTruncation_extend_normal (a0 a1 : Truncation.Expression V) :
    liftTruncation (Truncation.extend a0 a1) = extend (liftTruncation a0) (liftTruncation a1) := by
  simp only [liftTruncation, liftTruncation, extend, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftTruncation_weaken_normal (a0 a1 : Truncation.Expression V) :
    liftTruncation (Truncation.weaken a0 a1) = weaken (liftTruncation a0) (liftTruncation a1) := by
  simp only [liftTruncation, liftTruncation, weaken, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftTruncation_subTy_normal (a0 a1 : Truncation.Expression V) :
    liftTruncation (Truncation.subTy a0 a1) = subTy (liftTruncation a0) (liftTruncation a1) := by
  simp only [liftTruncation, liftTruncation, subTy, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftTruncation_subTm_normal (a0 a1 : Truncation.Expression V) :
    liftTruncation (Truncation.subTm a0 a1) = subTm (liftTruncation a0) (liftTruncation a1) := by
  simp only [liftTruncation, liftTruncation, subTm, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftTruncation_trunc_normal (a0 : Truncation.Expression V) :
    liftTruncation (Truncation.trunc a0) = trunc (liftTruncation a0) := by
  simp only [liftTruncation, liftTruncation, trunc, Term.inl]
  congr 1
  funext j
  fin_cases j ; rfl
@[local simp] private theorem liftTruncation_introMap_normal (a0 : Truncation.Expression V) :
    liftTruncation (Truncation.introMap a0) = introMap (liftTruncation a0) := by
  simp only [liftTruncation, liftTruncation, introMap, Term.inl]
  congr 1
  funext j
  fin_cases j ; rfl
@[local simp] private theorem liftTruncation_eliminate_normal (a0 a1 a2 : Truncation.Expression V) :
    liftTruncation (Truncation.eliminate a0 a1 a2) = eliminate (liftTruncation a0) (liftTruncation a1) (liftTruncation a2) := by
  simp only [liftTruncation, liftTruncation, eliminate, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem subst_codes {W : Type} (C : Expression V) (ρ : V → Expression W) :
    (codes C).subst ρ = codes (C.subst ρ) := by
  simp only [codes, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j ; rfl
@[local simp] private theorem subst_holds {W : Type} (C c : Expression V) (ρ : V → Expression W) :
    (holds C c).subst ρ = holds (C.subst ρ) (c.subst ρ) := by
  simp only [holds, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem subst_collect {W : Type} (C F : Expression V) (ρ : V → Expression W) :
    (collect C F).subst ρ = collect (C.subst ρ) (F.subst ρ) := by
  simp only [collect, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem subst_intro {W : Type} (F : Expression V) (ρ : V → Expression W) :
    (introMap F).subst ρ = introMap (F.subst ρ) := by
  simp only [introMap, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j ; rfl
@[local simp] private theorem liftPredicate_eq (a b : PredicateCode.Expression V) :
    liftPredicateJudgment (.eq a b) = .eq (liftPredicate a) (liftPredicate b) := rfl
@[local simp] private theorem liftTruncation_eq (a b : Truncation.Expression V) :
    liftTruncationJudgment (.eq a b) = .eq (liftTruncation a) (liftTruncation b) := rfl
@[local simp] private theorem liftTruncation_var {W : Type} (v : W) : liftTruncation (Term.var v) = Term.var v := rfl
@[local simp] private theorem liftTruncation_prop (g a : Truncation.Expression V) : liftTruncationJudgment (Truncation.proposition g a) = proposition (liftTruncation g) (liftTruncation a) := by
  simp only [liftTruncationJudgment, liftTruncation, proposition, Syntax.proposition, Atom.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem subst_eq {W : Type} (a b : Expression V) (ρ : V → Expression W) : (Atom.eq a b).subst ρ = Atom.eq (a.subst ρ) (b.subst ρ) := rfl
@[local simp] private theorem subst_trunc_normal {W : Type} (a : Expression V) (ρ : V → Expression W) :
    (trunc a).subst ρ = trunc (a.subst ρ) := by
  simp only [trunc, Syntax.trunc, Term.subst, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j ; rfl
@[local simp] private theorem subst_eliminate_normal {W : Type} (a b c : Expression V) (ρ : V → Expression W) :
    (eliminate a b c).subst ρ = eliminate (a.subst ρ) (b.subst ρ) (c.subst ρ) := by
  simp only [eliminate, Syntax.eliminate, Term.subst, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem subst_substitution_normal {W : Type} (g a t : Expression V) (ρ : V → Expression W) :
    (substitution g a t).subst ρ = substitution (g.subst ρ) (a.subst ρ) (t.subst ρ) := by
  simp only [substitution, Atom.subst, Term.subst]
  congr 1
  funext j
  fin_cases j <;> rfl
private def predicateRule (ax : PredicateCode.Axiom) (ρ : Fin (PredicateCode.rule ax).parameterCount → Expression V)
    (h : ∀ j, Derivation theory Ω ((liftPredicateJudgment ((PredicateCode.rule ax).premise j)).subst ρ)) :
    Derivation theory Ω ((liftPredicateJudgment (PredicateCode.rule ax).conclusion).subst ρ) :=
  Derivation.rule (T := theory) (.inl (.inr ax)) ρ h
private def truncationRule (ax : Truncation.Axiom) (ρ : Fin (Truncation.rule ax).parameterCount → Expression V)
    (h : ∀ j, Derivation theory Ω ((liftTruncationJudgment ((Truncation.rule ax).premise j)).subst ρ)) :
    Derivation theory Ω ((liftTruncationJudgment (Truncation.rule ax).conclusion).subst ρ) :=
  Derivation.rule (T := theory) (.inl (.inl (.inr ax))) ρ h

def collectTerm (hC : Ty (Ω := Ω) Γ C) (hF : Ty (Ω := Ω) (extend Γ C) F) :
    Tm (Ω := Ω) Γ (codes C) (normalCode C F) := by
  have out := predicateRule (Ω := Ω) .collect ![Γ,C,F]
    (Fin.cases (by simpa [PredicateCode.rule] using hC) (Fin.cases (by simpa [PredicateCode.rule] using hF) (fun j => nomatch j)))
  simpa [PredicateCode.rule, normalCode] using out

def holdsType (hC : Ty (Ω := Ω) Γ C) (hc : Tm (Ω := Ω) Γ (codes C) c) :
    Ty (Ω := Ω) (extend Γ C) (holds C c) := by
  have out := predicateRule (Ω := Ω) .holds ![Γ,C,c]
    (Fin.cases (by simpa [PredicateCode.rule] using hC) (Fin.cases (by simpa [PredicateCode.rule] using hc) (fun j => nomatch j)))
  simpa [PredicateCode.rule] using out

def collectBeta (hC : Ty (Ω := Ω) Γ C) (hF : Ty (Ω := Ω) (extend Γ C) F) :
    Equal (Ω := Ω) (decoded C F) (trunc F) := by
  have out := predicateRule (Ω := Ω) .collectBeta ![Γ,C,F]
    (Fin.cases (by simpa [PredicateCode.rule] using hC) (Fin.cases (by simpa [PredicateCode.rule] using hF) (fun j => nomatch j)))
  simpa [PredicateCode.rule, decoded, normalCode] using out

private def truncType (hF : Ty (Ω := Ω) Δ F) : Ty (Ω := Ω) Δ (trunc F) := by
  have out := truncationRule (Ω := Ω) .formation ![Δ,F] (Fin.cases (by simpa [Truncation.rule] using hF) (fun j => nomatch j))
  simpa [Truncation.rule] using out

private def introSub (hF : Ty (Ω := Ω) Δ F) : Sub (Ω := Ω) (extend Δ F) (extend Δ (trunc F)) (introMap F) := by
  have out := truncationRule (Ω := Ω) .intro ![Δ,F] (Fin.cases (by simpa [Truncation.rule] using hF) (fun j => nomatch j))
  simpa [Truncation.rule] using out

private def recoveryBeta (hF : Ty (Ω := Ω) Δ F) (hprop : PropTy (Ω := Ω) Δ F)
    (hg : Tm (Ω := Ω) (extend Δ F) (subTy F (weaken Δ F)) (generic Δ F)) :
    Equal (Ω := Ω) (subTm (eliminate F F (generic Δ F)) (introMap F)) (generic Δ F) := by
  have out := truncationRule (Ω := Ω) .beta ![Δ,F,F,generic Δ F]
    (Fin.cases (by simpa [Truncation.rule] using hF) (Fin.cases (by simpa [Truncation.rule] using hF)
      (Fin.cases (by simpa [Truncation.rule] using hprop) (Fin.cases (by simpa [Truncation.rule] using hg) (fun j => nomatch j)))))
  simpa [Truncation.rule] using out


private def genericTerm (hF : Ty (Ω := Ω) Δ F) :
    Tm (Ω := Ω) (extend Δ F) (subTy F (weaken Δ F)) (generic Δ F) :=
  Authoring.generic Δ F hF

private def extendEqual (h : Equal (Ω := Ω) A B) : Equal (Ω := Ω) (extend Δ A) (extend Δ B) :=
  Derivation.congruence (T := theory) (.inl (.inl (.inl (.inl (.inl (.inl .extend))))))
    (Fin.cases (.reflexive Δ) (Fin.cases h (fun j => nomatch j)))

private def weakenEqual (h : Equal (Ω := Ω) A B) : Equal (Ω := Ω) (weaken Δ A) (weaken Δ B) :=
  Derivation.congruence (T := theory) (.inl (.inl (.inl (.inl (.inl (.inl .weaken))))))
    (Fin.cases (.reflexive Δ) (Fin.cases h (fun j => nomatch j)))

private def typeSubEqual (h : Equal (Ω := Ω) σ t) : Equal (Ω := Ω) (subTy F σ) (subTy F t) :=
  Derivation.congruence (T := theory) (.inl (.inl (.inl (.inl (.inl (.inl .subTy))))))
    (Fin.cases (.reflexive F) (Fin.cases h (fun j => nomatch j)))

private def termContext (ht : Tm (Ω := Ω) Δ F t) (h : Equal (Ω := Ω) Δ Γ) : Tm (Ω := Ω) Γ F t :=
  Derivation.conversion (T := theory) (.inl (.inl (.inl (.inl (.inl (.inl .term))))))
    (Fin.cases h (Fin.cases (.reflexive F) (Fin.cases (.reflexive t) (fun j => nomatch j)))) ht

private def subTarget (hs : Sub (Ω := Ω) Δ A σ) (h : Equal (Ω := Ω) A B) : Sub (Ω := Ω) Δ B σ :=
  Derivation.conversion (T := theory) (.inl (.inl (.inl (.inl (.inl (.inl .substitution))))))
    (Fin.cases (.reflexive Δ) (Fin.cases h (Fin.cases (.reflexive σ) (fun j => nomatch j)))) hs

def encode (hC : Ty (Ω := Ω) Γ C) (hF : Ty (Ω := Ω) (extend Γ C) F) :
    Sub (Ω := Ω) (extend (extend Γ C) F) (extend (extend Γ C) (decoded C F)) (introMap F) :=
  subTarget (introSub hF) (extendEqual (collectBeta hC hF).symmetric)

def decodedRecovery (hC : Ty (Ω := Ω) Γ C) (hF : Ty (Ω := Ω) (extend Γ C) F)
    (ht : Tm (Ω := Ω) (extend Γ C) (isPropType (extend Γ C) F) t) :
    Tm (Ω := Ω) (extend (extend Γ C) (decoded C F))
      (subTy F (weaken (extend Γ C) (decoded C F)))
      (eliminate F F (generic (extend Γ C) F)) :=
  (termContext (recover hF ht) (extendEqual (collectBeta hC hF).symmetric)).convert
    (typeSubEqual (weakenEqual (collectBeta hC hF).symmetric))

def decodedRecoveryBeta (_hC : Ty (Ω := Ω) Γ C) (hF : Ty (Ω := Ω) (extend Γ C) F)
    (ht : Tm (Ω := Ω) (extend Γ C) (isPropType (extend Γ C) F) t) :
    Equal (Ω := Ω) (subTm (eliminate F F (generic (extend Γ C) F)) (introMap F))
      (generic (extend Γ C) F) :=
  recoveryBeta hF (recognize hF ht) (genericTerm hF)



abbrev comp (σ τ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl .comp)))))) ![σ,τ]
@[local simp] private theorem liftTruncation_comp (a b : Truncation.Expression V) : liftTruncation (Truncation.comp a b) = comp (liftTruncation a) (liftTruncation b) := by
  simp only [liftTruncation, comp, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem subst_comp {W : Type} (a b : Expression V) (ρ : V → Expression W) :
    (comp a b).subst ρ = comp (a.subst ρ) (b.subst ρ) := by
  simp only [comp, Term.subst, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j <;> rfl

private def introOver (hF : Ty (Ω := Ω) Δ F) :
    Equal (Ω := Ω) (comp (weaken Δ (trunc F)) (introMap F)) (weaken Δ F) := by
  have out := truncationRule (Ω := Ω) .introOver ![Δ,F]
    (Fin.cases (n := 0) (by simpa [Truncation.rule, Truncation.introOverRule, Truncation.familySchema] using hF) (fun j => Fin.elim0 j))
  simpa [Truncation.rule, Truncation.introOverRule, Truncation.familySchema] using out

def encodeOver (hC : Ty (Ω := Ω) Γ C) (hF : Ty (Ω := Ω) (extend Γ C) F) :
    Equal (Ω := Ω) (comp (weaken (extend Γ C) (decoded C F)) (introMap F))
      (weaken (extend Γ C) F) := by
  have h := weakenEqual (Δ := extend Γ C) (collectBeta hC hF)
  have lifted : Equal (Ω := Ω)
      (comp (weaken (extend Γ C) (decoded C F)) (introMap F))
      (comp (weaken (extend Γ C) (trunc F)) (introMap F)) :=
    Derivation.congruence (T := theory) (.inl (.inl (.inl (.inl (.inl (.inl .comp))))))
      (Fin.cases h (Fin.cases (.reflexive _) (fun j => nomatch j)))
  exact lifted.transitive (introOver hF)



private def truncProposition (hF : Ty (Ω := Ω) Δ F) : PropTy (Ω := Ω) Δ (trunc F) := by
  have out := truncationRule (Ω := Ω) .proposition ![Δ,F]
    (Fin.cases (n := 0) (by simpa [Truncation.rule] using hF) (fun j => Fin.elim0 j))
  simpa [Truncation.rule] using out

def decodedProposition (hC : Ty (Ω := Ω) Γ C) (hF : Ty (Ω := Ω) (extend Γ C) F) :
    PropTy (Ω := Ω) (extend Γ C) (decoded C F) :=
  Derivation.conversion (T := theory) (.inl (.inl (.inr .proposition)))
    (Fin.cases (.reflexive _) (Fin.cases (collectBeta hC hF).symmetric (fun j => Fin.elim0 j)))
    (truncProposition hF)

def decodedWitness (hC : Ty (Ω := Ω) Γ C) (hF : Ty (Ω := Ω) (extend Γ C) F) :
    Tm (Ω := Ω) (extend Γ C) (isPropType (extend Γ C) (decoded C F)) (Syntax.witness (decoded C F)) :=
  Authoring.witness _ _ (decodedProposition hC hF)



abbrev pairSub (A σ t : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl .pair)))))) ![A,σ,t]

local macro "normalize_comprehension" : tactic => `(tactic|
  simp [Proposition.theory, PredicateCode.theory, Truncation.theory, Pi.theory,
    Sigma.theory, Contextual.theory, Theory.extend, comprehensionTheory,
    Contextual.rule, Contextual.subTmRule, Contextual.termSubSchema,
    Contextual.subTyCompRule, Contextual.familyCompSchema, Contextual.comp, Contextual.family,
    Contextual.term, Contextual.substitution, Contextual.subTy, Contextual.subTm,
    DependentJudgments.subTm, subTm, Syntax.subTm,
    Rule.inl, Atom.inl, Atom.subst, Term.inl, Term.subst, FinitaryTerm.bind,
    DependentJudgments.familySchema, DependentJudgments.family,
    DependentJudgments.term, DependentJudgments.substitution,
    DependentJudgments.extend, DependentJudgments.weaken,
    DependentJudgments.subTy, DependentJudgments.pair, apply2, apply3,
    family, term, substitution, extend, weaken, subTy, pairSub, comp, DependentJudgments.comp, pairingRule, variablePairRule, weakenPairRule,
    Syntax.family, Syntax.term, Syntax.extend, Syntax.weaken, Syntax.subTy])

private def Ty.weaken (hA : Ty (Ω := Ω) Γ A) :
    Sub (Ω := Ω) (extend Γ A) Γ (weaken Γ A) := by
  have out := Derivation.rule (T := theory) (Γ := Ω)
    (.inl (.inl (.inl (.inl (.inl (.inl .weakening)))))) ![Γ,A]
    (Fin.cases (n := 0) (by
      convert hA using 1
      normalize_comprehension
      funext j; fin_cases j <;> simp [Term.inl]) (fun j => Fin.elim0 j))
  convert out using 1
  normalize_comprehension
  funext j; fin_cases j <;> simp [Term.inl, FinitaryTerm.bind, Term.app]
  all_goals repeat' first | rfl | (funext k; fin_cases k)


private def Sub.pair (hA : Ty (Ω := Ω) Γ A) (hs : Sub (Ω := Ω) Δ Γ σ)
    (ht : Tm (Ω := Ω) Δ (subTy A σ) t) :
    Sub (Ω := Ω) Δ (extend Γ A) (pairSub A σ t) := by
  have out := Derivation.rule (T := theory) (Γ := Ω)
    (.inl (.inl (.inl (.inl (.inl (.inl .pairing)))))) ![Γ,Δ,A,σ,t]
    (Fin.cases (n := 2) (by
      convert hA using 1
      normalize_comprehension
      funext j; fin_cases j <;> simp [Term.inl])
    (Fin.cases (n := 1) (by
      convert hs using 1
      normalize_comprehension
      funext j; fin_cases j <;> simp [Term.inl])
    (Fin.cases (n := 0) (by
      convert ht using 1
      normalize_comprehension
      funext j; fin_cases j <;> simp [Term.inl, FinitaryTerm.bind, Term.app]
      all_goals repeat' first | rfl | (funext k; fin_cases k)) (fun j => Fin.elim0 j))))
  convert out using 1
  normalize_comprehension
  funext j; fin_cases j <;> simp [Term.inl, FinitaryTerm.bind, Term.app]
  all_goals repeat' first | rfl | (funext k; fin_cases k)

abbrev recoverySub (Γ C F : Expression V) :=
  pairSub F (weaken (extend Γ C) (decoded C F)) (eliminate F F (generic (extend Γ C) F))

def decodedRecoverySub (hC : Ty (Ω := Ω) Γ C) (hF : Ty (Ω := Ω) (extend Γ C) F)
    (ht : Tm (Ω := Ω) (extend Γ C) (isPropType (extend Γ C) F) t) :
    Sub (Ω := Ω) (extend (extend Γ C) (decoded C F)) (extend (extend Γ C) F) (recoverySub Γ C F) :=
  Sub.pair hF (Ty.weaken (holdsType hC (collectTerm hC hF))) (decodedRecovery hC hF ht)

private def Ty.weakenPair (hA : Ty (Ω := Ω) Γ A) (hs : Sub (Ω := Ω) Δ Γ σ)
    (ht : Tm (Ω := Ω) Δ (subTy A σ) t) :
    Equal (Ω := Ω) (comp (Normalization.weaken Γ A) (pairSub A σ t)) σ := by
  have out := Derivation.rule (T := theory) (Γ := Ω)
    (.inl (.inl (.inl (.inl (.inl (.inl .weakenPair)))))) ![Γ,Δ,A,σ,t]
    (Fin.cases (n := 2) (by
      convert hA using 1
      normalize_comprehension
      funext j; fin_cases j <;> simp [Term.inl])
    (Fin.cases (n := 1) (by
      convert hs using 1
      normalize_comprehension
      funext j; fin_cases j <;> simp [Term.inl])
    (Fin.cases (n := 0) (by
      convert ht using 1
      normalize_comprehension
      funext j; fin_cases j <;> simp [Term.inl, FinitaryTerm.bind, Term.app]
      all_goals repeat' first | rfl | (funext k; fin_cases k)) (fun j => Fin.elim0 j))))
  convert out using 1
  normalize_comprehension
  all_goals repeat' first | (funext j; fin_cases j; all_goals simp [Term.inl, FinitaryTerm.bind, Term.app])


def decodedRecoveryProjection (hC : Ty (Ω := Ω) Γ C) (hF : Ty (Ω := Ω) (extend Γ C) F)
    (ht : Tm (Ω := Ω) (extend Γ C) (isPropType (extend Γ C) F) t) :
    Equal (Ω := Ω) (comp (weaken (extend Γ C) F) (recoverySub Γ C F))
      (weaken (extend Γ C) (decoded C F)) :=
  Ty.weakenPair hF (Ty.weaken (holdsType hC (collectTerm hC hF))) (decodedRecovery hC hF ht)


private def Tm.substitute (ht : Tm (Ω := Ω) Γ A t) (hs : Sub (Ω := Ω) Δ Γ σ) :
    Tm (Ω := Ω) Δ (subTy A σ) (subTm t σ) := by
  have out := Derivation.rule (T := theory) (Γ := Ω)
    (.inl (.inl (.inl (.inl (.inl (.inr .subTm)))))) ![Γ,Δ,A,t,σ]
    (Fin.cases (n := 1) (by
      convert ht using 1
      normalize_comprehension
      funext j; fin_cases j <;> simp [Term.inl]
      )
    (Fin.cases (n := 0) (by
      convert hs using 1
      normalize_comprehension
      funext j; fin_cases j <;> simp [Term.inl]
      ) (fun j => Fin.elim0 j)))
  convert out using 1
  normalize_comprehension
  funext j; fin_cases j <;> simp [Term.inl, FinitaryTerm.bind, Term.app]
  all_goals repeat' first | rfl | (funext k; fin_cases k)


private def Ty.subComp {Θ τ : Expression V} (hA : Ty (Ω := Ω) Γ A)
    (hs : Sub (Ω := Ω) Δ Γ σ) (ht : Sub (Ω := Ω) Θ Δ τ) :
    Equal (Ω := Ω) (subTy (subTy A σ) τ) (subTy A (comp σ τ)) := by
  have out := Derivation.rule (T := theory) (Γ := Ω)
    (.inl (.inl (.inl (.inl (.inl (.inr .subTyComp)))))) ![Γ,Δ,Θ,A,σ,τ]
    (Fin.cases (n := 2) (by
      convert hA using 1
      normalize_comprehension
      funext j; fin_cases j <;> simp [Term.inl]
      )
    (Fin.cases (n := 1) (by
      convert hs using 1
      normalize_comprehension
      funext j; fin_cases j <;> simp [Term.inl]
      )
    (Fin.cases (n := 0) (by
      convert ht using 1
      normalize_comprehension
      funext j; fin_cases j <;> simp [Term.inl]
      ) (fun j => Fin.elim0 j))))
  convert out using 1
  normalize_comprehension
  all_goals repeat' first | constructor |
    (funext j; fin_cases j; all_goals simp [Term.inl, FinitaryTerm.bind, Term.app])

abbrev encodedGeneric (Γ C F : Expression V) :=
  subTm (generic (extend Γ C) (decoded C F)) (introMap F)

private def encodedGenericTerm (hC : Ty (Ω := Ω) Γ C) (hF : Ty (Ω := Ω) (extend Γ C) F) :
    Tm (Ω := Ω) (extend (extend Γ C) F)
      (subTy (decoded C F) (weaken (extend Γ C) F)) (encodedGeneric Γ C F) := by
  have hH := holdsType hC (collectTerm hC hF)
  exact ((genericTerm hH).substitute (encode hC hF)).convert
    ((Ty.subComp hH (Ty.weaken hH) (encode hC hF)).transitive
      (typeSubEqual (encodeOver hC hF)))

abbrev encodeRecover (Γ C F : Expression V) :=
  subTm (encodedGeneric Γ C F) (recoverySub Γ C F)

private def encodeRecoverTerm (hC : Ty (Ω := Ω) Γ C) (hF : Ty (Ω := Ω) (extend Γ C) F)
    (ht : Tm (Ω := Ω) (extend Γ C) (isPropType (extend Γ C) F) t) :
    Tm (Ω := Ω) (extend (extend Γ C) (decoded C F))
      (subTy (decoded C F) (weaken (extend Γ C) (decoded C F))) (encodeRecover Γ C F) := by
  have hH := holdsType hC (collectTerm hC hF)
  exact ((encodedGenericTerm hC hF).substitute (decodedRecoverySub hC hF ht)).convert
    ((Ty.subComp hH (Ty.weaken hF) (decodedRecoverySub hC hF ht)).transitive
      (typeSubEqual (decodedRecoveryProjection hC hF ht)))

/-- The decoded round trip is a typed identity; no truncation eta rule is assumed. -/
def encodeRecoverPath (hC : Ty (Ω := Ω) Γ C) (hF : Ty (Ω := Ω) (extend Γ C) F)
    (ht : Tm (Ω := Ω) (extend Γ C) (isPropType (extend Γ C) F) t) :
    Tm (Ω := Ω) (extend (extend Γ C) (decoded C F))
      (identity (subTy (decoded C F) (weaken (extend Γ C) (decoded C F)))
        (encodeRecover Γ C F) (generic (extend Γ C) (decoded C F)))
      (Syntax.pairwiseApply (extend Γ C) (decoded C F)
        (weaken (extend Γ C) (decoded C F)) (encodeRecover Γ C F)
        (generic (extend Γ C) (decoded C F))
        (Proposition.Pairwise.openWitness (extend Γ C) (decoded C F) (Syntax.witness (decoded C F)))) := by
  have hH := holdsType hC (collectTerm hC hF)
  exact Proposition.Pairwise.Tm.applyWitness hH (Ty.weaken hH)
    (encodeRecoverTerm hC hF ht) (genericTerm hH) (decodedWitness hC hF)

end SquareKit.Internal.DependentJudgments.Proposition.Normalization
