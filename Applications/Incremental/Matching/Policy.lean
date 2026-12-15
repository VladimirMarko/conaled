import Applications.Incremental.Matching.Choice

/-! Local cost comparisons and a shared-count specialization. -/
namespace Incremental.Matching
open Dijkstra.Store
variable {n : Nat} {S : Type} {r : Rule S} {a : Scan S} {b : Body}

abbrev Price (n : Nat) := Batch n → Bool → Nat

def cheapest (cost : Price n) (q : Batch n) : Bool := decide (cost q true ≤ cost q false)

def due (cost : Price n) (s : State S n) (p : Command n) :=
  let q := (group s.scratch p.2).2
  if check s.input q && !q.isEmpty then cost q (p.1 q) else 0

def bill (a : Scan S) (r : Rule S) (cost : Price n) :
    State S n → List (Command n) → Nat
  | _,[] => 0
  | s,p::ps => due cost s p + bill a r cost (adaptive a r p.1 s p.2).1 ps

/-- The continuations have identical state and see the same future prices.
This compares branch charges, excluding the price of learning which branch to use. -/
theorem cheapest_le (ha : Agrees b r a) (hr : Sound b r) (cost : Price n)
    (ps : List (Command n)) {s : State S n} {x : World n} (v : Ready b r x s) :
    bill a r cost s (ps.map fun p => (cheapest cost,p.2)) ≤ bill a r cost s ps := by
  induction ps generalizing s x with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [List.map_cons,bill,bill,adaptive_eq ha hr _ v,adaptive_eq ha hr _ v]
    apply Nat.add_le_add _ (ih (attempt_spec hr v p.2).1)
    simp only [due]
    split
    · generalize (group s.scratch p.2).2 = q
      by_cases h : cost q true ≤ cost q false
      · simp [cheapest,h]
        cases p.1 q <;> simp [h]
      · simp [cheapest,h]
        cases p.1 q <;> simp [Nat.le_of_not_ge h]
    · exact le_rfl

structure Rate where
  rebuild : Nat
  saving : Nat
  perRow : Nat

def Rate.cost (t : Rate) (q : Batch n) (keep : Bool) :=
  t.rebuild * q.length + if keep then t.saving * q.length else t.perRow * n

def byLength (saving threshold : Nat) (q : Batch n) : Bool :=
  decide (saving * q.length ≤ threshold)

def Rate.choose (t : Rate) (n : Nat) : Batch n → Bool :=
  byLength t.saving (t.perRow * n)

theorem Rate.choose_eq (t : Rate) :
    t.choose n = cheapest (t.cost (n := n)) := by
  funext q
  simp [Rate.choose,byLength,cheapest,Rate.cost]

def withoutTrace : Rate := ⟨0,10,3⟩

def withTrace : Rate := ⟨8,5,2⟩

def renew (e : Expr) : Rule Trace where
  start := (cached e).start
  step x d old :=
    let u := save (x+d) e
    (u,u.result-old.result)

theorem renew_sound (b : Body) : Sound b (renew (lower b)) := by
  refine ⟨(cached_sound b).1,?_⟩
  intro x d
  simp only [renew,cached,result_save,lower_eq]
  exact ⟨trivial, by abel⟩

/-- Share the updated counts between installation and payload reconstruction. -/
def retotal (e : Expr) (t : Index Trace n) (a : Fin n × Counts) : Index Trace n :=
  let row := lookup t.rows a.1
  let x := row.1 + a.2
  let u := save x e
  ⟨write t.rows a.1 (x,u),t.total + (u.result-row.2.result)⟩

theorem retotal_eq (e : Expr) : (retotal e (n := n)) = tick (renew e) := rfl

theorem retotal_valid {b : Body} {x : Input n} {t : Index Trace n}
    (h : Valid b (cached (lower b)) x t) (q : Batch n) :
    Valid b (cached (lower b)) (adjust x q) (q.foldl (retotal (lower b)) t) := by
  rw [retotal_eq]
  exact apply_valid (renew_sound b) h q

theorem retotal_le {v : Slots n} (c : Clear v) (p : Batch n) (keep : Bool) :
    let q := (group v p).2
    10 * q.length ≤ withTrace.cost q keep := by
  have b := (group_spec c p).2.1
  have le := b.length_le_card
  simp only [List.length_map, Fintype.card_fin] at le
  change (group v p).2.length ≤ n at le
  cases keep <;> simp [withTrace,Rate.cost] <;> omega

/-- Test the cutoff without traversing the rest of a long batch. -/
def byDrop (limit : Nat) (q : Batch n) : Bool := (q.drop limit).isEmpty

def Rate.bounded (t : Rate) (n : Nat) : Batch n → Bool :=
  byDrop (t.perRow*n / t.saving)

theorem Rate.bounded_eq (t : Rate) (pos : 0 < t.saving) :
    t.bounded n = cheapest (t.cost (n := n)) := by
  rw [← t.choose_eq]
  funext q
  apply Bool.eq_iff_iff.mpr
  simp only [bounded,byDrop,choose,byLength,List.isEmpty_iff,decide_eq_true_eq,← List.length_eq_zero_iff,
    List.length_drop,Nat.sub_eq_zero_iff_le,Nat.le_div_iff_mul_le pos,Nat.mul_comm q.length]

/-- The fused installation reuses the count addition it already performed. -/
def fused (e : Expr) (s : State Trace n) (p : Batch n) : State Trace n × ℤ :=
  let (w,q) := group s.scratch p
  if check s.input q then
    let t := q.foldl (retotal e) s.index
    (⟨t,w,true⟩,t.total-s.index.total)
  else (⟨s.index,w,false⟩,0)

theorem fused_eq {x : World n} {s : State Trace n} (v : Ready b (cached (lower b)) x s)
    (p : Batch n) : fused (lower b) s p = attempt (cached (lower b)) s p := by
  have eq := (retotal_valid v.1 (group s.scratch p).2).unique
    (apply_valid (cached_sound b) v.1 _)
  simp only [fused,attempt,eq]

end Incremental.Matching
