import Examples.PathComparison

/-! Compare two finite routes directly, without a file or image table. -/
namespace SquareKit.FiniteTheory.Translation.Paths
open FirstOrderCompiler

def start : Symbol := ⟨"start",.nullary⟩
def step : Symbol := ⟨"step",.unary⟩
abbrev language := [start,step]

def addTwo : MapOf language language
  | _, _, .call s h =>
    if c : s = start then by
      subst s
      exact .prim (.call step (by decide)) (.prim (.call start (by decide)) .unit)
    else .prim (.call s h) (.var .here)

def four : Model 3 := [("start",[0]),("step",[2,3,0,1])]
def two : Model 1 := [("start",[0]),("step",[0,1])]

def basic : Destination language 3 := ⟨language,Interpretation.ident,four⟩
def changed : Destination language 3 := ⟨language,addTwo,four⟩
def small : Destination language 1 := ⟨language,Interpretation.ident,two⟩

def parity {n m} : Link n m := fun x y => x.val % 2 = y.val % 2

instance {n m} : DecidableRel (parity (n := n) (m := m)) := by
  unfold parity
  infer_instance

theorem two_sizes : StackMachine.Across (Link.representation (parity (n := 3) (m := 1)))
    changed.images small.images (meaning changed.model) (meaning small.model) := by
  apply (Destination.across (i := changed) (j := small)).mpr
  exact Destination.local_iff.mp (by decide +kernel)

theorem constant_difference :
    Destination.Local parity basic changed ∧ ¬ Destination.Local Eq basic changed :=
  by decide +kernel

theorem separate : ¬ Destination.Preserves Eq basic changed := by
  intro h
  have e := h (.prim (.call start (by decide)) .unit) 0 0 0 0 rfl rfl
  rw [Destination.result_eq,Destination.result_eq] at e
  exact (by decide : (0 : Value 3) ≠ 2) e

def emptyLink {n m} : Link n m := fun _ _ => False

theorem vacuous : Destination.Preserves emptyLink basic changed ∧
    ¬ Destination.Local emptyLink basic changed :=
  ⟨fun _ _ _ _ _ h => h.elim, fun h => by
    obtain ⟨_,_,e⟩ := (Destination.local_iff.mp h).2 "start" (by decide)
    exact e⟩

example (a : Destination [step] 3) (b : Destination [step] 1) :
    Destination.Local emptyLink a b := by
  apply Destination.local_iff.mpr
  exact ⟨fun _ _ _ _ _ e => e.elim,fun _ h => by simp [step] at h⟩

end SquareKit.FiniteTheory.Translation.Paths
