import Applications.QuantumSemantics.Access

/-! Classify physical observers from their labels alone. -/
namespace Examples.LabeledAccess
open QuantumSemantics.Encryption

theorem noninitial : Recoverable ({0,2} : Labels 3) {1,2} :=
  (classify_iff _ _).1.mpr (by decide)

theorem multiple : Recoverable ({0,2} : Labels 3) {0,1,2} :=
  noninitial.mono (by decide) (by decide)

theorem missing : Private ({0,2} : Labels 3) {0,2} :=
  (classify_iff _ _).2.1.mpr (by decide)

theorem even_width : Private ({0} : Labels 2) {1} :=
  (classify_iff _ _).2.1.mpr (by decide)

theorem even_signals : Private ({0,2} : Labels 3) {1} :=
  (classify_iff _ _).2.1.mpr (by decide)

theorem odd_both : ClassicalOnly ({0,2,4} : Labels 5) {1,3} :=
  (classify_iff _ _).2.2.mpr (by decide)

end Examples.LabeledAccess
