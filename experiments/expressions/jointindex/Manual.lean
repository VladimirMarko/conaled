import Start
namespace SquareKit.PendingIndex
open DependentPairTheoryTransport IndexTerm Collision

theorem answer : ∀ u, task.Solves u ↔ u = solution := by
  intro u
  constructor
  · rintro ⟨h₁,h₂,_⟩
    apply resolves
    funext i
    cases i
    · exact h₁
    · exact h₂
  · rintro rfl
    exact ⟨rfl,rfl,(productive_iff _).mpr ⟨.var true,rfl⟩⟩

end SquareKit.PendingIndex
