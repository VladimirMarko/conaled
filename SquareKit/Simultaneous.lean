import SquareKit.SelectedFixedPoint
import SquareKit.GuardedStreams

/-! Eliminate the second unknown first. In the ordered case the inner least
solution varies continuously. For streams we derive strict dependence on
the external stream from a joint guard. -/

namespace SelectedFixedPoint
open OmegaCompletePartialOrder

variable {X Y : Type*} [OmegaCompletePartialOrder X] [OmegaCompletePartialOrder Y]
  [OrderBot Y]

/-- Hold the first coordinate fixed during the inner iteration. -/
def sectionAt (g : X × Y →𝒄 Y) (x : X) : Y →𝒄 Y :=
  g.comp (.ofFun fun y => (x, y))

private theorem inner_mono (g : X × Y →𝒄 Y) :
    Monotone fun x => solution (sectionAt g x) := by
  intro x x' h
  apply solution_le
  exact (g.monotone (Prod.mk_le_mk.mpr ⟨h, le_rfl⟩)).trans_eq
    (solution_fixed (sectionAt g x'))

/-- The supremum of inner answers is pre-fixed at the supremum parameter. -/
noncomputable def inner (g : X × Y →𝒄 Y) : X →𝒄 Y where
  toOrderHom := ⟨_, inner_mono g⟩
  map_ωSup' c := by
    let s : X →o Y := ⟨_, inner_mono g⟩
    change solution (sectionAt g (ωSup c)) = ωSup (c.map s)
    apply le_antisymm
    · apply solution_le
      change g (ωSup (c.zip (c.map s))) ≤ _
      rw [g.continuous]
      apply ωSup_le
      intro i
      exact (solution_fixed (sectionAt g (c i))).le.trans (le_ωSup (c.map s) i)
    · exact ωSup_le _ _ fun i => inner_mono g (le_ωSup c i)

theorem inner_fixed (g : X × Y →𝒄 Y) (x : X) : g (x, inner g x) = inner g x :=
  solution_fixed (sectionAt g x)

def coupled (f : X × Y →𝒄 X) (g : X × Y →𝒄 Y) : X × Y →𝒄 X × Y :=
  .ofFun (fun p => (f p, g p)) (Prod.ωScottContinuous.prodMk
    f.ωScottContinuous g.ωScottContinuous)

noncomputable def outer (f : X × Y →𝒄 X) (g : X × Y →𝒄 Y) : X →𝒄 X :=
  f.comp (.ofFun (fun x => (x, inner g x))
    (Prod.ωScottContinuous.prodMk ωScottContinuous.id (inner g).ωScottContinuous))

variable [OrderBot X]

/-- Bekić decomposition for pointed ω-CPOs. -/
theorem decompose (f : X × Y →𝒄 X) (g : X × Y →𝒄 Y) :
    solution (coupled f g) =
      (solution (outer f g), inner g (solution (outer f g))) := by
  apply le_antisymm
  · exact solution_le _ ⟨(solution_fixed (outer f g)).le, (inner_fixed g _).le⟩
  · let p := solution (coupled f g)
    have h := solution_fixed (coupled f g)
    have hy : inner g p.1 ≤ p.2 :=
      solution_le (sectionAt g p.1) (congrArg Prod.snd h).le
    have hx : solution (outer f g) ≤ p.1 := solution_le _
      ((f.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hy⟩)).trans (congrArg Prod.fst h).le)
    exact ⟨hx, ((inner g).monotone hx).trans hy⟩

/-- A parameter change may also change the representation of both unknowns.
The square is checked before either elimination. -/
theorem map_decomposition {P Q U V : Type*}
    [OmegaCompletePartialOrder U] [OrderBot U] [OmegaCompletePartialOrder V] [OrderBot V]
    (f : P → X × Y →𝒄 X) (g : P → X × Y →𝒄 Y)
    (r : Q → U × V →𝒄 U) (s : Q → U × V →𝒄 V)
    (u : P → Q) (k : X × Y →𝒄 U × V) (strict : k ⊥ = ⊥)
    (sq : ∀ p z, k (f p z, g p z) = (r (u p) (k z), s (u p) (k z))) (p : P) :
    k (solution (outer (f p) (g p)), inner (g p) (solution (outer (f p) (g p)))) =
      (solution (outer (r (u p)) (s (u p))),
        inner (s (u p)) (solution (outer (r (u p)) (s (u p))))) := by
  rw [← decompose, ← decompose]
  exact map_solution _ _ k strict (sq p)

end SelectedFixedPoint

namespace SquareKit.GuardedStreams

variable {X Y : Type*}

/-- Two unknown streams share a clock. -/
def pair (x : Stream X) (y : Stream Y) : Stream (X × Y) := fun n => (x n, y n)

variable (F : Stream (X × Y) → Stream (X × Y))

def rightAt (x : Stream X) (y : Stream Y) : Stream Y :=
  Prod.snd ∘ F (pair x y)

def right (b : Y) (x : Stream X) := solve (rightAt F x) b

def leftBody (b : Y) (x : Stream X) : Stream X :=
  Prod.fst ∘ F (pair x (right F b x))

def nested (a : X) (b : Y) : Stream (X × Y) :=
  let x := solve (leftBody F b) a
  pair x (right F b x)

variable {F} (h : Guarded F)
include h

theorem rightAt_guarded (x : Stream X) : Guarded (rightAt F x) := by
  intro n s t e
  exact congrArg Prod.snd (h n (pair x s) (pair x t) fun i hi =>
    Prod.ext rfl (e i hi))

theorem right_guarded (b : Y) : Guarded (right F b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x x' e
    refine (congrFun (solve_fixed (rightAt_guarded h x) b) n).trans ?_
    refine Eq.trans ?_ (congrFun (solve_fixed (rightAt_guarded h x') b) n).symm
    exact congrArg Prod.snd (h n (pair x (right F b x)) (pair x' (right F b x'))
      fun i hi => Prod.ext (e i hi) (ih i hi x x' fun j hj => e j (lt_trans hj hi)))

theorem leftBody_guarded (b : Y) : Guarded (leftBody F b) := by
  intro n x x' e
  exact congrArg Prod.fst (h n (pair x (right F b x)) (pair x' (right F b x'))
    fun i hi => Prod.ext (e i hi) (right_guarded h b i x x' fun j hj => e j (lt_trans hj hi)))

theorem decompose (a : X) (b : Y) :
    nested F a b = solve F (a, b) := by
  apply unique h
  funext n
  exact Prod.ext (congrFun (solve_fixed (leftBody_guarded h b) a) n)
    (congrFun (solve_fixed (rightAt_guarded h (solve (leftBody F b) a)) b) n)

/-- The coefficient interpretation may forget either coordinate. -/
theorem map_nested {U V : Type*} {G : Stream (U × V) → Stream (U × V)}
    (hg : Guarded G) (k : X × Y → U × V) (a : X) (b : Y) (u : U) (v : V)
    (sq : ∀ s, k ∘ F s = G (k ∘ s)) :
    k ∘ nested F a b = nested G u v := by
  rw [decompose h, decompose hg]
  exact map_solution h hg k _ _ sq

end SquareKit.GuardedStreams
