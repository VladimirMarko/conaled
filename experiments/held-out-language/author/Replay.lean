import Trial

namespace Weaving
open FirstOrderCompiler FirstOrderCompiler.Display Wedge

variable {Γ Δ : Ctx} {G : Display Op Γ} {D : Display Op Δ}

theorem generated (w : Wedge G) (s : Map meaning D G) (x : Point meaning D) :
    map (punch ∘ raiseWarp) (run top (w.reindex s) x) = run card w (s.act x) :=
  Eq.trans (Preserves.run_map (Preserves.comp punch_preserves raiseWarp_preserves) (w.reindex s) x) (run_reindex card w s x)

/-- Move the comparison after changing the environment. -/
theorem edited (w : Wedge G) (s : Map meaning D G) (x : Point meaning D) :
    map (punch ∘ raiseWarp) (run top (w.reindex s) x) = run card w (s.act x) :=
  (congrArg (map (punch ∘ raiseWarp)) (run_reindex top w s x)).trans
    ((punch_preserves.comp raiseWarp_preserves).run_map w (s.act x))

theorem direct (w : Wedge G) (s : Map meaning D G) (x : Point meaning D) :
    map (punch ∘ raiseWarp) (run top (w.reindex s) x) = run card w (s.act x) :=
  (punch_preserves.comp raiseWarp_preserves).run_map_reindex w s x

def inspect {A : Type} (d : Draft A) : Option A :=
  if h : 2 < d.1 then some (repair d h) else none

/-- Compare the transported draft against the repair request in the old environment. -/
theorem forward_hole :
    inspect (run card sample ((shift.comp twice).act (point 1))) = some (some ()) := by
  rw [← generated, ← forward_eq]
  rfl

theorem reverse_blank :
    inspect (run card sample ((twice.comp shift).act (point 1))) = some none := by
  rw [← edited, ← reverse_eq]
  rfl

theorem forward_card :
    repair (run card forward (point 1)) (by decide) = some () := by
  have h := forward_hole
  rw [← run_reindex, ← forward_eq] at h
  exact Option.some.inj h

theorem reverse_card :
    repair (run card reverse (point 1)) (by decide) = none := by
  have h := reverse_blank
  rw [← run_reindex, ← reverse_eq] at h
  exact Option.some.inj h

end Weaving
