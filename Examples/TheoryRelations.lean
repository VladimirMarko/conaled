import Examples.TheoryReplay

/-! A model chooses both its carrier and the range of admissible second
inputs at each first input. A relation need not respect that range. -/
namespace SquareKit.FiniteTheory.Comparison

structure Site where
  name : String
  n : Nat
  limits : List Nat
  model : Model n

def Site.limit (L : Site) (x : Value L.n) : Nat := L.limits[x.val]?.getD 0

abbrev Grid := List Nat

variable {L M R : Site} {σ : Vocabulary}

def edge (L R : Site) (cells : Grid) : Link L.n R.n :=
  fun x y => cells[x.val * (R.n + 1) + y.val]?.getD 0 = 1

instance (L R : Site) (cells : Grid) : DecidableRel (edge L R cells) := by
  intro x y
  unfold edge
  infer_instance

/-- Universal transport is a separate obligation, even for an edge
whose operations all preserve relatedness. -/
def Transports (L R : Site) (cells : Grid) : Prop :=
  ∀ x v y w, edge L R cells x y → edge L R cells v w →
    v.val < L.limit x → w.val < R.limit y

instance (L R : Site) (cells : Grid) : Decidable (Transports L R cells) := by
  unfold Transports
  infer_instance

inductive Path (L R : Site) where
  | direct (a : Grid)
  | through (M : Site) (a b : Grid)

namespace Path

def relates : Path L R → Link L.n R.n
  | .direct a => edge L R a
  | .through M a b => Relational.CompRel (edge L M a) (edge M R b)

instance (p : Path L R) : DecidableRel p.relates := by
  cases p with
  | direct a => exact inferInstanceAs (DecidableRel (edge L R a))
  | through M a b =>
    intro x y
    exact inferInstanceAs (Decidable (∃ z, edge L M a x z ∧ edge M R b z y))

def Laws (σ : Vocabulary) : Path L R → Prop
  | .direct a => Link.Laws σ (edge L R a) L.model R.model
  | .through M a b => Link.Laws σ (edge L M a) L.model M.model ∧
      Link.Laws σ (edge M R b) M.model R.model

instance (p : Path L R) : Decidable (p.Laws σ) := by
  cases p <;> unfold Laws <;> infer_instance

theorem preserves (p : Path L R) (h : p.Laws σ) :
    Link.Preserves σ p.relates L.model R.model := by
  cases p with
  | direct a => exact Link.Laws.preserves h
  | through M a b =>
    rw [Laws] at h
    exact h.1.preserves.via h.2.preserves

def Ranges (t : Program σ) : Path L R → Prop
  | .direct _ => Closed L.limit L.model t ∧ Closed R.limit R.model t
  | .through M _ _ => Closed L.limit L.model t ∧ Closed M.limit M.model t ∧
      Closed R.limit R.model t

instance (t : Program σ) (p : Path L R) : Decidable (p.Ranges t) := by
  cases p <;> unfold Ranges <;> infer_instance

variable (x v : Value L.n) (y w : Value R.n)

def Bridge (M : Site) (a b : Grid) (z u : Value M.n) : Prop :=
  edge L M a x z ∧ edge M R b z y ∧ edge L M a v u ∧ edge M R b u w ∧ u.val < M.limit z

instance (M : Site) (a b : Grid) (z u : Value M.n) :
    Decidable (Bridge (L := L) (R := R) x v y w M a b z u) := by
  unfold Bridge
  infer_instance

/-- The middle inputs must inhabit one fiber together. -/
def Connects : Path L R → Prop
  | .direct a => edge L R a x y ∧ edge L R a v w
  | .through M a b => ∃ z u, Bridge (L := L) (R := R) x v y w M a b z u

instance (p : Path L R) : Decidable (p.Connects x v y w) := by
  cases p <;> unfold Connects <;> infer_instance

def Admits (p : Path L R) : Prop := v.val < L.limit x ∧ w.val < R.limit y ∧ p.Connects x v y w

instance (p : Path L R) : Decidable (p.Admits x v y w) := by
  unfold Admits
  infer_instance

theorem related (p : Path L R) (h : p.Connects x v y w) :
    p.relates x y ∧ p.relates v w := by
  cases p with
  | direct => exact h
  | through M a b =>
    rw [Connects] at h
    obtain ⟨z, u, hx, hy, hv, hw, _⟩ := h
    exact ⟨⟨z, hx, hy⟩, ⟨u, hv, hw⟩⟩

private theorem closed_run (L : Site) (t : Program σ) (h : Closed L.limit L.model t)
    (x v : Value L.n) (hv : v.val < L.limit x) : (run L.model t x v).val < L.limit x := by
  rw [run_eq]
  exact h x v hv

/-- Track any specified witness, including when several are possible. -/
theorem Bridge.results {a b : Grid} {z u : Value M.n} (t : Program σ)
    (left : Link.Laws σ (edge L M a) L.model M.model)
    (right : Link.Laws σ (edge M R b) M.model R.model)
    (closed : Closed M.limit M.model t)
    (h : Bridge (L := L) (R := R) x v y w M a b z u) :
    Bridge (L := L) (R := R) x (run L.model t x v) y (run R.model t y w)
      M a b z (run M.model t z u) := by
  obtain ⟨hx, hy, hv, hw, hm⟩ := h
  exact ⟨hx, hy, left.preserves t x v z u hx hv, right.preserves t z u y w hy hw,
    closed_run M t closed z u hm⟩

/-- Keep the witness state and use the intermediate run as the new
witness value. Both links and all three fiber bounds survive. -/
theorem results (p : Path L R) (t : Program σ) (laws : p.Laws σ) (ranges : p.Ranges t)
    (h : p.Admits x v y w) :
    p.Admits x (run L.model t x v) y (run R.model t y w) := by
  obtain ⟨hl, hr, inputs⟩ := h
  cases p with
  | direct a =>
    rw [Ranges] at ranges
    rw [Connects] at inputs
    exact ⟨closed_run L t ranges.1 x v hl, closed_run R t ranges.2 y w hr,
      inputs.1, Link.Laws.preserves laws t x v y w inputs.1 inputs.2⟩
  | through M a b =>
    rw [Ranges] at ranges
    rw [Laws] at laws
    rw [Connects] at inputs
    obtain ⟨z, u, bridge⟩ := inputs
    exact ⟨closed_run L t ranges.1 x v hl, closed_run R t ranges.2.2 y w hr,
      z, run M.model t z u, bridge.results x v y w t laws.1 laws.2 ranges.2.1⟩

end Path

/-- Given related endpoints, transport on both legs suffices. Neither
leg has to supply a mate for an arbitrary source input. -/
theorem Transports.admits (L M R : Site) (a b : Grid) (ha : Transports L M a) (hb : Transports M R b)
    (x v : Value L.n) (y w : Value R.n)
    (hx : (Path.through (L := L) (R := R) M a b).relates x y)
    (hv : (Path.through (L := L) (R := R) M a b).relates v w)
    (h : v.val < L.limit x) :
    (Path.through (L := L) (R := R) M a b).Admits x v y w := by
  rw [Path.relates] at hx hv
  obtain ⟨z, ax, bx⟩ := hx
  obtain ⟨u, av, bv⟩ := hv
  have hm := ha x v z u ax av h
  refine ⟨h, hb z u y w bx bv hm, ?_⟩
  rw [Path.Connects]
  exact ⟨z, u, ax, bx, av, bv, hm⟩

end SquareKit.FiniteTheory.Comparison
