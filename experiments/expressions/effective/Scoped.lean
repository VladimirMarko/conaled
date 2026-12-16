import Chain
import Contract

namespace Supplier
open WordVM

theorem exact_observation (xs : List Atom) : (summarize xs).output = .same ↔
    ∀ x y w, observe (fun z => (Supplier.run xs z).saved) x y w =
      some ((((x ++ y) ++ x) ++ (x ++ y)),w) := by
  rw [values]
  exact ⟨fun h x y w => (criterion _ x y w).mpr (h w),
    fun h w => (criterion _ [] [] w).mp (h [] [] w)⟩

theorem cancels (w : Bits) :
    Supplier.run [.flip,.flip] w = ⟨w,0⟩ :=
  (process _).mp rfl w

theorem single_fails : ¬ ∀ w, (Supplier.run [.flip] w).saved = w := by
  rw [← values]
  decide

theorem admitted {p q : Program} {i j : Nat} {s : Summary}
    (ok : assess p i q j = some s) (kept : s.output = .same) (x y w : Bits) :
    applyRoot p i w = some ⟨w,s.lines⟩ ∧ applyRoot q j w = some ⟨w,s.lines⟩ ∧
      observe (fun z => (s.atWord z).saved) x y w =
        some ((((x ++ y) ++ x) ++ (x ++ y)),w) := by
  have h := agreement ok w
  have fixed (z : Bits) : s.atWord z = ⟨z,s.lines⟩ := by
    simp [Summary.atWord,kept,Transform.apply]
  rw [fixed] at h
  exact ⟨h.1,h.2,(criterion _ _ _ _).mpr (congrArg Result.saved (fixed w))⟩

end Supplier
