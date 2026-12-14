import Examples.StyleBatch

namespace StyleRepair.Publication.Shared
open Durability.Publication

theorem compareScope_self (xs : Scope) : (compareScope xs xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [compareScope, ih]

theorem search_absent (xs : Scope) (h : xs.lookup 'x' = none) :
    (search xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨c, v⟩
    cases he : 'x' == c <;> simp only [List.lookup_cons, he, reduceCtorEq] at h
    simp [search, he, ih h]

/-- Deep work only. Count comparisons in metadata, then name probes
only if the owner actually reaches the content check. -/
def owner (p : Program) (w : Packet) : Nat × Nat :=
  let r := metadata p w
  (r.2, if r.1 then (content w).2 else 0)

def uses (p : Program) := (view p.lines).count Op.named

/-- Analytical tariff for a successful chronological delivery, with
structural equality and flat transport. The shared checker columns come
from the actual comparison and search operations. -/
structure Cost where
  localProbes : Nat
  sharedLocalProbes : Nat
  rawComparisons : Nat
  rawProbes : Nat
  sharedComparisons : Nat
  sharedProbes : Nat
  rawBindings : Nat
  sharedBindings : Nat
  deriving Repr, DecidableEq

def costs (p : Program) : Cost :=
  let w := pack p
  let depths := uses p * (search p.scope).2
  let bindings := uses p * p.scope.length
  let r := owner p w
  ⟨depths, (once p (view p.lines)).2, 2 * bindings, depths, r.1, r.2,
   bindings, w.scope.length⟩

def repeated (s : Scope) (n : Nat) : Program :=
  { scope := s, lines := List.replicate n ⟨.named, []⟩ }

theorem repeated_tags (s : Scope) (n : Nat) :
    view (repeated s n).lines = List.replicate n .named := by
  simp [repeated, view, List.map_replicate, Token.op]

theorem scope_repeated (s : Scope) (n : Nat) :
    (pack (repeated s (n+1))).scope = s := by
  have named : Op.named ∈ view (repeated s (n+1)).lines := by simp [repeated_tags]
  simp only [pack, ite_eq_left named]
  rfl

theorem owner_repeated (s : Scope) (n : Nat) :
    let p := repeated s (n+1)
    owner p (pack p) = (s.length, (search s).2) := by
  have tags : ((pack (repeated s (n+1))).rows.map Prod.fst) =
      view (repeated s (n+1)).lines := by
    simp [pack, List.map_map, Function.comp_def]
  have named : Op.named ∈ view (repeated s (n+1)).lines := by simp [repeated_tags]
  have sc := scope_repeated s n
  have ok := (metadata_iff (repeated s (n+1)) (pack (repeated s (n+1)))).mpr (by
    rw [pack_eq]
    simp [produce, List.map_map, Function.comp_def])
  dsimp only [owner]
  rw [ite_eq_left ok]
  simp only [metadata, content, tags, sc, once, named, Packet.env]
  simp [pack, compareScope_self, repeated]

theorem costs_repeated (s : Scope) (n : Nat) :
    let d := s.length
    let r := (search s).2
    let k := n + 1
    costs (repeated s k) = ⟨k*r, r, 2*(k*d), k*r, d, r, k*d, d⟩ := by
  have sc := scope_repeated s n
  simp only [costs, owner_repeated, sc, uses, once, repeated_tags]
  simp [repeated]

def late : Scope := List.replicate 63 ('z', false) ++ [('x', true)]
def early : Scope := ('x', true) :: List.replicate 63 ('z', false)
def absent : Scope := List.replicate 64 ('z', false)

example : costs (repeated late 16) = ⟨1024,64,2048,1024,64,64,1024,64⟩ :=
  (costs_repeated late 15).trans (by decide)

example : costs (repeated early 16) = ⟨16,1,2048,16,64,1,1024,64⟩ :=
  (costs_repeated early 15).trans (by decide)

example : costs (repeated absent 1) = ⟨64,64,128,64,64,64,64,64⟩ := by
  rw [costs_repeated absent 0, search_absent absent (by decide)]
  rfl

end StyleRepair.Publication.Shared
