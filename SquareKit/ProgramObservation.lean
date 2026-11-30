import SquareKit.TrackedRecursionAssembly
import SquareKit.TrackedRecursionClients

/-! Total semantic Boolean observations, their switching fixed computation, and
computable syntax-sensitive controls. -/

namespace Realizability.TrackedRecursion
open Encodable Denumerable
open Nat.Partrec (Code)
open Assembly

/-- A semantic Boolean observer induces a total computable observer on codes. -/
theorem boolean_observation_computable
    (h : Hom computationAssembly (encoded Bool)) :
    Computable (σ := Bool) (fun c : Code => (h.toFun (represented c) : Bool)) := by
  obtain ⟨φ, hp, ht⟩ := h.tracked
  have hn : Computable (fun n : Nat => encode (α := Bool) (h.toFun (represented (ofNat Code n)) : Bool)) := by
    apply Partrec.nat_iff.mpr
    apply hp.of_eq_tot
    intro n
    obtain ⟨m, hm, he⟩ := ht (represented (ofNat Code n)) n rfl
    exact he ▸ hm
  apply Computable.encode_iff.mp
  simpa using hn.comp (Computable.encode : Computable (encode (α := Code)))

/-- Select the opposite observed branch when the two supplied programs differ. -/
def switchCode (observe : Code → Bool) (onFalse onTrue : Code) (c : Code) : Code :=
  cond (observe c) onFalse onTrue

theorem switchCode_computable (observe : Code → Bool) (ho : Computable observe)
    (onFalse onTrue : Code) : Computable (switchCode observe onFalse onTrue) :=
  Computable.cond ho (Computable.const onFalse) (Computable.const onTrue)

/-- The selected switching transformer and its fixed computation are retained. -/
theorem boolean_switch_fixed (h : Hom computationAssembly (encoded Bool))
    (a b : Code) :
    ∃ p : Computation,
      p = cond (h.toFun p) (represented a) (represented b) := by
  let F := switchCode (fun c => h.toFun (represented c)) a b
  have hF : Computable F := switchCode_computable _ (boolean_observation_computable h) a b
  obtain ⟨p, hp⟩ := realized_recursion
    (fun p q => q = cond (h.toFun p) (represented a) (represented b)) F hF (by
      intro c
      dsimp [F, switchCode]
      cases h.toFun (represented c) <;> rfl)
  exact ⟨p, hp⟩

/-- Every admitted total extensional Boolean observation is constant. -/
theorem boolean_observation_constant (h : Hom computationAssembly (encoded Bool))
    (p q : Computation) : h.toFun p = h.toFun q := by
  by_contra he
  obtain ⟨a, rfl⟩ := represented_surjective p
  obtain ⟨b, rfl⟩ := represented_surjective q
  cases ha : h.toFun (represented a) <;> cases hb : h.toFun (represented b)
  · exact he (ha.trans hb.symm)
  · obtain ⟨p, hp⟩ := boolean_switch_fixed h a b
    have hx := congrArg h.toFun hp
    cases hv : h.toFun p <;> simp [hv, ha, hb] at hx
  · obtain ⟨p, hp⟩ := boolean_switch_fixed h b a
    have hx := congrArg h.toFun hp
    cases hv : h.toFun p <;> simp [hv, ha, hb] at hx
  · exact he (ha.trans hb.symm)


/-- A total code analysis respecting denotation induces a semantic assembly observer. -/
def booleanObserver (observe : Computation → Bool)
    (ho : Computable (fun c : Code => observe (represented c))) :
    Hom computationAssembly (encoded Bool) where
  toFun := observe
  tracked := by
    refine ⟨fun n => Part.some (encode (observe (represented (ofNat Code n)))), ?_, ?_⟩
    · exact Partrec.nat_iff.mp
        (Computable.encode.comp (ho.comp (Computable.ofNat Code)))
    · intro p n hn
      refine ⟨encode (observe (represented (ofNat Code n))), by simp, ?_⟩
      change encode (observe (represented (ofNat Code n))) = encode (observe p)
      exact congrArg (fun q => encode (observe q)) (Subtype.ext hn)

theorem code_analysis_constant (observe : Computation → Bool)
    (ho : Computable (fun c : Code => observe (represented c))) (p q : Computation) :
    observe p = observe q := boolean_observation_constant (booleanObserver observe ho) p q

/-- No total semantic analyzer decides whether evaluation returns zero at input zero. -/
theorem no_zero_return_analyzer :
    ¬∃ h : Hom computationAssembly (encoded Bool),
      ∀ p, h.toFun p = true ↔ 0 ∈ p.val 0 := by
  rintro ⟨h, hh⟩
  have hzero : h.toFun (constant 0) = true := (hh _).mpr (by simp)
  have hone : h.toFun (constant 1) = true :=
    (boolean_observation_constant h (constant 1) (constant 0)).trans hzero
  have hbad := (hh _).mp hone
  simp at hbad

/-- Evaluation bounded by Mathlib’s value/fuel bound is a total code observation. -/
def boundedEvaluation (bound : Nat) (c : Code) (input : Nat) : Option Nat :=
  Code.evaln bound c input

theorem boundedEvaluation_computable (bound input : Nat) :
    Computable (fun c => boundedEvaluation bound c input) :=
  Code.primrec_evaln.to_comp.comp
    ((Computable.pair (Computable.pair (Computable.const bound) Computable.id)
      (Computable.const input)))

theorem boundedEvaluation_sound {bound input value : Nat} {c : Code}
    (h : value ∈ boundedEvaluation bound c input) : value ∈ c.eval input :=
  Code.evaln_sound h

/-- Syntax inspection is computable even when semantically equal programs have different answers. -/
def isZeroSyntax (c : Code) : Bool := decide (encode c = encode Code.zero)

theorem isZeroSyntax_computable : Computable isZeroSyntax :=
  (Primrec.eq.comp Primrec.encode (Primrec.const (encode Code.zero))).decide.to_comp

theorem syntax_inspection_not_extensional :
    Code.zero.eval = (Code.comp Code.zero Code.zero).eval ∧
    isZeroSyntax Code.zero ≠ isZeroSyntax (Code.comp Code.zero Code.zero) := by
  constructor
  · funext n
    change Part.some 0 = (Part.some 0).bind (fun _ => Part.some 0)
    simp
  · decide


/-- A bounded run can distinguish programs with identical unbounded meaning. -/
theorem boundedEvaluation_not_extensional :
    Code.zero.eval = (Code.comp Code.zero Code.succ).eval ∧
    boundedEvaluation 1 Code.zero 0 = some 0 ∧
    boundedEvaluation 1 (Code.comp Code.zero Code.succ) 0 = none := by
  refine ⟨?_, by simp [boundedEvaluation, Code.evaln], by simp [boundedEvaluation, Code.evaln]⟩
  funext n
  change Part.some 0 = (Part.some (n + 1)).bind (fun _ => Part.some 0)
  simp

/-- The bounded control is admitted on syntax, where its input code is retained. -/
def boundedEvaluationObserver (bound input : Nat) : Hom (encoded Code) (encoded (Option Nat)) :=
  ofComputable (fun c => boundedEvaluation bound c input) (boundedEvaluation_computable bound input)

/-- The syntax control has an ordinary encoded-source tracker. -/
def syntaxObserver : Hom (encoded Code) (encoded Bool) :=
  ofComputable isZeroSyntax isZeroSyntax_computable

end Realizability.TrackedRecursion
