import Trial
import Applications.Stack.Machine
import SquareKit.FirstOrderFamily
import Applications.Memoization.Dependent
import Applications.Memoization.Slots

/-! Three ways to obtain the same complete weaving draft. -/
namespace Weaving.Wedge
open FirstOrderCompiler FirstOrderCompiler.Display
open Applications.Memoization Representation.Dependent

variable {Γ Δ : Ctx} {G : Display Op Γ} {D : Display Op Δ} {A B : Type}

abbrev Cell (w : Wedge G) (A : Type) :
    Family meaning ((G.extend w.height).extend width) := fun _ => A

abbrev Row (w : Wedge G) (A : Type) :=
  Family.Product (G := G.extend w.height) width (Cell w A)

def entries (m : Fin 2 → A) (w : Wedge G) : Family.Elements (Cell w A) :=
  fun y => m (w.cells.read y)

def whole (m : Fin 2 → A) (w : Wedge G) (x : Point meaning G) : Draft A :=
  ⟨_, Family.curry (B := Row w A) (Family.curry (B := Cell w A) (entries m w)) x⟩

theorem whole_eq (m : Fin 2 → A) (w : Wedge G) (x : Point meaning G) :
    whole m w x = run m w x := rfl

theorem whole_reindex (m : Fin 2 → A) (w : Wedge G) (s : Map meaning D G)
    (x : Point meaning D) : whole m (w.reindex s) x = whole m w (s.act x) :=
  run_reindex m w s x

theorem translate {m : Fin 2 → A} {n : Fin 2 → B} {f : A → B}
    (h : Preserves m n f) (w : Wedge G) (x : Point meaning G) :
    map f (whole m w x) = whole n w x := by
  have rows := Family.map_curry (B := Cell w A) (C := Cell w B)
    (fun _ => f) (entries m w) (entries n w) (fun y => h (w.cells.read y))
  exact congrArg (Sigma.mk _) (Family.map_curry (B := Row w A) (C := Row w B)
    (Display.Family.map (B := Cell w A) (C := Cell w B) (fun _ => f))
    _ _ rows x)

theorem punch_all (w : Wedge G) (s : Map meaning D G) (x : Point meaning D) :
    map (punch ∘ raiseWarp) (whole top (w.reindex s) x) = whole card w (s.act x) :=
  (translate (punch_preserves.comp raiseWarp_preserves) _ _).trans (whole_reindex _ _ _ _)

/- The stack target computes heights and open crossings. The host
enumerates legal points and provides the table operations. -/
def count (u : Count Γ) (ρ : Val Nat (context Γ)) : Nat :=
  (StackMachine.run meaning ((compile (StackMachine.target Op meaning) u).code []) (ρ, ())).1

theorem count_eq (u : Count Γ) (ρ : Val Nat (context Γ)) :
    count u ρ = eval meaning u ρ :=
  congrArg Prod.fst (StackMachine.compile_correct meaning u [] ρ ())

def crossingAt (u : Count Γ) (ρ : Val Nat (context Γ)) : Fin 2 :=
  ⟨count (.prim .parity u) ρ, by rw [count_eq]; exact Nat.mod_lt _ (by decide : 0 < 2)⟩

abbrev Table (A : Type) :=
  (h : Nat) × (Slots.representation h).Dependent (fun i => Slots.Data (i.val + 1) A)

def execute (m : Fin 2 → A) (w : Wedge G) (x : Point meaning G) : Table A :=
  ⟨count w.height x.val, tabulate _ (fun i => Slots.tabulate (i.val + 1)
    (fun j => m (crossingAt w.body ((x.val, i.val), j.val))))⟩

def decode (t : Table A) : Draft A :=
  ⟨t.1, fun i j => (Slots.read (t.2.lookup i) j).1⟩

theorem execute_eq (m : Fin 2 → A) (w : Wedge G) (x : Point meaning G) :
    decode (execute m w x) = whole m w x := by
  unfold execute
  rw [count_eq]
  apply congrArg (Sigma.mk _)
  funext i j
  dsimp only [decode]
  rw [lookup_tabulate, Slots.read_tabulate]
  apply congrArg m
  apply Fin.ext
  exact count_eq _ _

theorem table_card (w : Wedge G) (s : Map meaning D G) (x : Point meaning D) :
    map (punch ∘ raiseWarp) (decode (execute top (w.reindex s) x)) =
      decode (execute card w (s.act x)) := by
  rw [execute_eq, execute_eq, punch_all]

theorem order_matters (k : Nat) :
    (decode (execute top forward (point k))).1 ≠ (decode (execute top reverse (point k))).1 := by
  rw [execute_eq, execute_eq]
  exact different_heights k

/-- Materialize every row for inspection, without a default crossing. -/
def rows (t : Table A) : List (List A) :=
  List.ofFn (fun i => List.ofFn ((decode t).2 i))

example : rows (execute loom sample (point 0)) = [] := rfl

example : rows (execute loom forward (point 1)) =
    [[false], [true, false], [false, true, false]] := by decide

example : rows (execute card reverse (point 1)) =
    [[some ()], [none, some ()], [some (), none, some ()], [none, some (), none, some ()]] := by
  decide

example :
    repair (decode (execute loom ((Wedge.mk (G := input) (.var .here)
      (.var (.there .here))).reindex (shift.comp twice)) (point 1))) (by decide) = true ∧
    repair (decode (execute loom ((Wedge.mk (G := input) (.var .here)
      (.var .here)).reindex (shift.comp twice)) (point 1))) (by decide) = false := by
  decide

end Weaving.Wedge
