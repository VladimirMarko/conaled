import Examples.RelationReplay

/-! Direct Lean control for paths.relations. -/
namespace SquareKit.FiniteTheory.Comparison.Shades

def ops : Vocabulary := [⟨"reflect", .unary⟩]
def bit : Site := ⟨"bit", 1, [2, 2], [("reflect", [1, 0])]⟩
def tone : Site := ⟨"tone", 2, [0, 3, 3], [("reflect", [2, 1, 0])]⟩
def shade : Site := ⟨"shade", 3, [4, 4, 4, 4], [("reflect", [3, 2, 1, 0])]⟩

def blur : Grid := [1, 1, 0, 0, 1, 1]
def split : Grid := [1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1]
def path : Path bit shade := .through tone blur split
def direct : Path bit shade := .direct [1, 1, 1, 0, 0, 1, 1, 1]

def negative : Program ops :=
  .letE (.prim (.call ⟨"reflect", .unary⟩ (by decide)) (.var .here)) (.var .here)

/-- Both presentations compare exactly the same pairs of values. -/
theorem same : ∀ x y, path.relates x y ↔ direct.relates x y := by decide +kernel

theorem throughout : ∀ x v y w, path.Admits x v y w →
    path.Admits x (run bit.model negative x v) y (run shade.model negative y w) :=
  fun x v y w => path.results x v y w negative (by decide +kernel) (by decide +kernel)

/-- Matrix equality loses the requirement on the middle state. -/
theorem gap :
    direct.Admits 0 0 0 1 ∧ ¬ path.Admits 0 0 0 1 ∧ ¬ Transports bit tone blur := by
  decide +kernel

/-- A legal source now has state 1, which can only reach tones 1 and 2.
Keep the original middle limit, including the empty fiber at tone 0. -/
def restricted : Site := {bit with limits := [0, 2]}

def safe : Path restricted shade := .through tone blur split

theorem admitted (x v : Value restricted.n) (y w : Value shade.n)
    (hx : safe.relates x y) (hv : safe.relates v w) (h : v.val < restricted.limit x) :
    safe.Admits x v y w :=
  Transports.admits restricted tone shade blur split
    (by decide +kernel) (by decide +kernel) x v y w hx hv h

example : safe.Admits 1 0 3 0 :=
  admitted 1 0 3 0 (by decide +kernel) (by decide +kernel) (by decide)

/-- The same bit permits several shades, and a single shade
can represent both bits. -/
theorem no_decoder :
    ¬ ∃ read : Value shade.n → Value bit.n, ∀ i j, path.relates i j → read j = i := by
  rintro ⟨read, h⟩
  have clash := (h 0 1 (by decide +kernel)).symm.trans (h 1 1 (by decide +kernel))
  exact (by decide : (0 : Value bit.n) ≠ 1) clash

/-- Equality of labels would fill the missing corner. -/
theorem no_labels {α : Type} :
    ¬ ∃ f : Value bit.n → α, ∃ g : Value shade.n → α,
      ∀ i j, path.relates i j ↔ f i = g j := by
  rintro ⟨f, g, h⟩
  have a := (h 0 1).mp (by decide +kernel)
  have b := (h 1 1).mp (by decide +kernel)
  have c := (h 1 3).mp (by decide +kernel)
  exact (by decide +kernel : ¬ path.relates 0 3) ((h 0 3).mpr ((a.trans b.symm).trans c))

/-- Empty input relatedness makes open comparison vacuous.
A nullary operation still has a pair of related unit arguments. -/
theorem empty_gap (L : Model 1) (R : Model 2) :
    let σ : Vocabulary := [⟨"zero", .nullary⟩]
    let r : Link 1 2 := fun _ _ => False
    Link.Preserves σ r L R ∧ ¬ Link.Laws σ r L R := by
  exact ⟨fun _ _ _ _ _ h => h.elim, fun h => h ⟨"zero", .nullary⟩ (by simp) () () trivial⟩

end SquareKit.FiniteTheory.Comparison.Shades
