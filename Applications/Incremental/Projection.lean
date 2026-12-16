import Applications.Incremental.Lookup

/-! Project a fixed query onto physical cells through different, fixed paths. -/
set_option autoImplicit false
set_option warningAsError true

namespace Incremental.Lookup
variable {I K J V A : Type}

structure Projection (I K J V : Type) where
  cell : I → K → Option J
  stop : V

namespace Projection
variable (p : Projection I K J V) (q : Query K V A)

def view (x : J → V) (i : I) (k : K) := ((p.cell i k).map x).getD p.stop
def footprint (i : I) (r : Record K V A) := r.2.filterMap fun a => p.cell i a.1

theorem same_iff (x y : J → V) (i j : I) :
    q.run (p.view x i) = q.run (p.view y j) ↔
    ∀ k ∈ (q.run (p.view x i)).2.map Prod.fst, p.view x i k = p.view y j k :=
  q.record_eq_iff _ _

theorem reuse (x y : J → V) (i : I) :
    q.run (p.view x i) = q.run (p.view y i) ↔
    ∀ j ∈ p.footprint i (q.run (p.view x i)), x j = y j := by
  rw [same_iff]
  constructor
  · intro h j hj
    obtain ⟨a,ha,hj⟩ := List.mem_filterMap.mp hj
    have e := h a.1 (List.mem_map.mpr ⟨a,ha,rfl⟩)
    simpa [view,show p.cell i a.1 = some j from hj] using e
  · intro h k hk
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
    cases e : p.cell i a.1 with
    | none => simp [view,e]
    | some j =>
      have eq := h j (List.mem_filterMap.mpr ⟨a,ha,e⟩)
      simp [view,e,eq]

variable [DecidableEq J]

def restore (x : J → V) (old : I → Record K V A) (d : J × V) (i : I) :=
  if d.1 ∈ p.footprint i (old i) then q.run (p.view (change x d) i) else old i

theorem restore_eq (x : J → V) (old : I → Record K V A)
    (h : ∀ i, old i = q.run (p.view x i)) (d : J × V) (i : I) :
    p.restore q x old d i = q.run (p.view (change x d) i) := by
  unfold restore
  split
  · rfl
  · rename_i no
    rw [h] at no ⊢
    exact (p.reuse q _ _ i).mpr fun j hj =>
      (Function.update_of_ne (show j ≠ d.1 from fun e => no (e ▸ hj)) _ _).symm

def step (s : (J → V) × (I → Record K V A)) (d : J × V) :=
  (change s.1 d,p.restore q s.1 s.2 d)

theorem restored (s : (J → V) × (I → Record K V A))
    (h : ∀ i, s.2 i = q.run (p.view s.1 i)) (ds : List (J × V)) (i : I) :
    (ds.foldl (p.step q) s).2 i = q.run (p.view (ds.foldl change s.1) i) := by
  induction ds generalizing s with
  | nil => exact h _
  | cons d ds ih => exact ih _ (p.restore_eq q s.1 s.2 h d)

/-- A previously shared record splits if only one path reads a changed value.
When both paths depend on it, even their continuations may need separate runs. -/
theorem split_of_read (x : J → V) (i j : I) (d : J × V)
    (eq : q.run (p.view x i) = q.run (p.view x j))
    (hit : d.1 ∈ p.footprint i (q.run (p.view x i)))
    (miss : d.1 ∉ p.footprint j (q.run (p.view x j)))
    (diff : x d.1 ≠ d.2) :
    q.run (p.view (change x d) i) ≠ q.run (p.view (change x d) j) := by
  have kept := (p.reuse q x (change x d) j).mpr fun k hk =>
    (Function.update_of_ne (show k ≠ d.1 from fun e => miss (e ▸ hk)) _ _).symm
  intro h
  have same := (p.reuse q x (change x d) i).mp (eq.trans (kept.trans h.symm)) _ hit
  exact diff (by simpa [change] using same)

end Projection
end Incremental.Lookup
