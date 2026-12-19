import Mathlib.Data.List.Dedup

/-! Propose one output for every observed key. The relation can allow
multiple outputs. Checking the resulting function is independent of search. -/
namespace FiniteReadout
variable {X K Y : Type} [DecidableEq K]

def read (table : List (K × Y)) (fallback : Y) (k : K) :=
  (table.lookup k).getD fallback

def Fits (xs : List X) (key : X → K) (ok : X → Y → Prop) (f : K → Y) :=
  ∀ x ∈ xs, ok x (f (key x))

variable (xs : List X) (key : X → K) (ok : X → Y → Prop)
  [∀ x y, Decidable (ok x y)] (ys : List Y) (fallback : Y)

instance (f : K → Y) : Decidable (Fits xs key ok f) := by
  unfold Fits
  infer_instance

/-- Exhaustion yields a fallback. Only `Fits` certifies a proposal. -/
def choose (k : K) :=
  (ys.find? fun y => decide (∀ x ∈ xs, key x = k → ok x y)).getD fallback

def derive := (xs.map key).dedup.map fun k => (k, choose xs key ok ys fallback k)

private theorem at_key (ks : List K) (k : K) (h : k ∈ ks) :
    read (ks.map fun i => (i, choose xs key ok ys fallback i)) fallback k =
      choose xs key ok ys fallback k := by
  induction ks with
  | nil => contradiction
  | cons a ks ih =>
    by_cases e : k = a
    · simp [read,e]
    · simpa [read,List.lookup_cons,beq_eq_false_iff_ne.mpr e] using ih ((List.mem_cons.mp h).resolve_left e)

/-- It suffices to offer one valid assignment on the observed keys. -/
theorem complete {f : K → Y} (fit : Fits xs key ok f)
    (offered : ∀ x ∈ xs, f (key x) ∈ ys) :
    Fits xs key ok (read (derive xs key ok ys fallback) fallback) := by
  intro x hx
  unfold derive
  rw [at_key _ _ _ _ _ _ _ (List.mem_dedup.mpr (List.mem_map_of_mem hx))]
  unfold choose
  cases h : ys.find? (fun y => decide (∀ a ∈ xs, key a = key x → ok a y)) with
  | none =>
    apply False.elim (List.find?_eq_none.mp h _ (offered x hx) _)
    apply decide_eq_true
    intro a ha e
    rw [← e]
    exact fit a ha
  | some y =>
    have ht := List.find?_some h
    have good : ∀ a ∈ xs, key a = key x → ok a y := of_decide_eq_true ht
    exact good x hx rfl

omit [DecidableEq K] [∀ x y, Decidable (ok x y)] in
theorem obstruction {a b : X} (ha : a ∈ xs) (hb : b ∈ xs) (e : key a = key b)
    (bad : ∀ y, ok a y → ok b y → False) (f : K → Y) : ¬ Fits xs key ok f := by
  intro h
  exact bad _ (h a ha) (e.symm ▸ h b hb)

end FiniteReadout
