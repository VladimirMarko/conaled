import Examples.OverlapSource
import Examples.RelationClients

/-! Keep the expanded matrix fixed while changing explanations.
The old middle bound remains observable. -/
namespace SquareKit.FiniteTheory.Comparison.Overlap
open Shades

def first : Block := ⟨"blur","bit","tone",[["a"],["b"]],[["a"],["a","b"],["b"]]⟩
def extra : Block :=
  ⟨"blur","bit","tone",[["a","c"],["b"]],[["a","c"],["a","b","c"],["b"]]⟩

def next : Block :=
  ⟨"split","tone","shade",[["a"],["b"],["c"]],[["a"],["b"],["b"],["c"]]⟩

example : block "blur" "bit" "tone" ["a:c","b","/","a:c","a:b:c","b"] = .ok extra := rfl

example : first.groups.grid = blur ∧ extra.groups.grid = blur ∧ next.groups.grid = split :=
  by decide +kernel

def reasons (b : Block) (x : Fin b.xs.length) (y : Fin b.ys.length) :=
  (b.groups.left x).filter (b.groups.right y).contains

example : reasons first ⟨0,by decide⟩ ⟨0,by decide⟩ = ["a"] ∧
    reasons extra ⟨0,by decide⟩ ⟨0,by decide⟩ = ["a","c"] := by decide +kernel

/-- Both reflections preserve the link, but neither explanation of (0,0)
is available for its image (1,2). -/
theorem changed_reason :
    Link.Laws ops (edge bit tone extra.groups.grid) bit.model tone.model ∧
    run bit.model negative 0 0 = 1 ∧ run tone.model negative 0 0 = 2 ∧
    reasons extra ⟨1,by decide⟩ ⟨2,by decide⟩ = ["b"] := by
  rw [run_eq, run_eq]
  exact ⟨by decide +kernel, rfl, rfl, by decide +kernel⟩

def unrestricted : Site := {tone with limits := [3,3,3]}

def blocked : Path bit shade := .through tone extra.groups.grid next.groups.grid
def relaxed : Path bit shade := .through unrestricted extra.groups.grid next.groups.grid

example : blocked.relates 0 0 ∧ blocked.relates 0 1 ∧
    ¬ blocked.Admits 0 0 0 1 ∧ relaxed.Admits 0 0 0 1 := by decide +kernel

example : (Groups.ofRelation (fun (_ : Fin 0) (_ : Fin 3) => True)).grid = [] := rfl

/-- Row labels recover this many-to-many matrix without a decoder. -/
example (x : Value bit.n) (y : Value tone.n) :
    edge bit tone (Groups.ofRelation (edge bit tone blur)).grid x y ↔
    edge bit tone blur x y :=
  (Groups.edge_iff bit tone _ x y).trans (Groups.shares_iff _ x y)

/-- The extra explanation survives checking the actual direct query.
It cannot justify the missing corner. -/
example : extra.Explains 0 0 ∧ ¬ extra.Explains 0 2 := by
  let q : Query := ⟨ops,bit,tone,.direct blur,negative,0,0,0,0⟩
  have h : extra.Matches q := by decide +kernel
  exact ⟨(h.iff_explains 0 0).mp (by decide +kernel),
    fun e => (by decide +kernel : ¬ edge bit tone blur 0 2) ((h.iff_explains 0 2).mpr e)⟩

end SquareKit.FiniteTheory.Comparison.Overlap
