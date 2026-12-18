import SquareKit.ListFusion

/-! One finite, pure map and filter feeding an ordered fold. The baseline
retains the source of each pass until the destination is complete. -/
namespace SquareKit.ProducerFusion

variable {A B C : Type*}

def values (f : A → B) (keep : B → Bool) (xs : List A) :=
  (xs.map f).filter keep

def push (keep : B → Bool) (step : C → B → C) (s : C) (y : B) : C :=
  if keep y then step s y else s

/-- Scalar actions count calls to map, test and consume, irrespective of
their internal cost. The caller retains the input and an accumulator slot. -/
structure Meter where
  allocated : Nat
  live : Nat
  peak : Nat
  calls : Nat
  deriving Repr, DecidableEq

def Meter.reserve (m : Meter) : Meter :=
  ⟨m.allocated + 1, m.live + 1, max m.peak (m.live + 1), m.calls⟩

def Meter.release (m : Meter) (n : Nat) : Meter := { m with live := m.live - n }

def Meter.call (m : Meter) : Meter := { m with calls := m.calls + 1 }

/-- Each successful write reserves a fresh cell. The construction stack
and intermediate register are outside the list-cell model. -/
def collect (op : A → Option B) : List A → Meter → List B × Meter
  | [], m => ([], m)
  | x :: xs, m =>
    match op x with
    | none => collect op xs m.call
    | some y =>
      let r := collect op xs m.call.reserve
      (y :: r.1, r.2)

/-- The consumer can observe the complete sequence by choosing list snoc. -/
def consume (step : C → B → C) : List B → C → Meter → C × Meter
  | [], s, m => (s, m)
  | y :: ys, s, m => consume step ys (step s y) m.call

def start (xs : List A) : Meter :=
  ⟨0, xs.length + 1, xs.length + 1, 0⟩

def stored (f : A → B) (keep : B → Bool) (step : C → B → C) (seed : C)
    (xs : List A) : C × Meter :=
  let (ys,m) := collect (fun x => some (f x)) xs (start xs)
  let (zs,t) := collect (fun y => if keep y then some y else none) ys m
  let (s,u) := consume step zs seed (t.release ys.length)
  (s, u.release zs.length)

/-- Inline the two scalar actions and branch before entering the consumer. -/
def direct (f : A → B) (keep : B → Bool) (step : C → B → C) :
    List A → C → Meter → C × Meter
  | [], s, m => (s,m)
  | x :: xs, s, m =>
    let y := f x
    if keep y then direct f keep step xs (step s y) m.call.call.call
    else direct f keep step xs s m.call.call

theorem collect_exact (op : A → Option B) (xs : List A) (m : Meter) (h : m.live ≤ m.peak) :
    collect op xs m =
      let ys := xs.filterMap op
      (ys, ⟨m.allocated + ys.length, m.live + ys.length, max m.peak (m.live + ys.length),
        m.calls + xs.length⟩) := by
  induction xs generalizing m with
  | nil => simp [collect, max_eq_left h]
  | cons x xs ih =>
    cases e : op x with
    | none =>
      simp only [collect, e, List.filterMap_cons, ih m.call h]
      simp only [Meter.call, List.length_cons]
      congr 2; omega
    | some y =>
      simp only [collect, e, List.filterMap_cons, ih m.call.reserve (le_max_right _ _)]
      simp only [Meter.call, Meter.reserve, List.length_cons]
      congr 2 <;> omega

theorem consume_exact (step : C → B → C) (ys : List B) (s : C) (m : Meter) :
    consume step ys s m = (ys.foldl step s, { m with calls := m.calls + ys.length }) := by
  induction ys generalizing s m with
  | nil => rfl
  | cons y ys ih =>
    simp only [consume, ih, List.foldl_cons, List.length_cons, Meter.call]
    congr 2
    omega

theorem stored_exact (f : A → B) (keep : B → Bool) (step : C → B → C) (s : C)
    (xs : List A) :
    stored f keep step s xs =
      let ys := values f keep xs
      (ys.foldl step s, ⟨xs.length + ys.length, xs.length + 1,
        xs.length + 1 + xs.length + ys.length, 2 * xs.length + ys.length⟩) := by
  have hm : xs.filterMap (fun x => some (f x)) = xs.map f := by
    induction xs <;> simp_all
  have hk (zs : List B) :
      zs.filterMap (fun y => if keep y then some y else none) = zs.filter keep := by
    induction zs with
    | nil => rfl
    | cons z zs ih => cases e : keep z <;> simp [e, ih]
  unfold stored
  rw [collect_exact _ _ _ le_rfl, hm]
  simp only [List.length_map]
  rw [collect_exact _ _ _ (le_max_right _ _), hk]
  simp only [consume_exact, Meter.release, start, values, List.length_map]
  congr 2 <;> omega

/-- The source-to-source transformation uses the existing reachable fold law. -/
theorem fuse (f : A → B) (keep : B → Bool) (step : C → B → C) (s : C)
    (xs : List A) :
    (values f keep xs).foldl step s =
      xs.foldl (fun z x => push keep step z (f x)) s := by
  let emit (ys : List B) (x : A) := if keep (f x) then ys ++ [f x] else ys
  have spec (zs : List A) (ys : List B) :
      zs.foldl emit ys = ys ++ values f keep zs := by
    induction zs generalizing ys with
    | nil => simp [values]
    | cons x zs ih =>
      rw [List.foldl_cons, ih]
      cases e : keep (f x) <;> simp [values, emit, e]
  have h := ListFusion.foldl_reachable emit (fun z x => push keep step z (f x))
    (fun ys => ys.foldl step s) (fun _ => True) [] trivial (by simp)
    (by intro ys x _; cases e : keep (f x) <;> simp [emit, push, e]) xs
  simpa only [spec, List.nil_append, List.foldl_nil] using h

theorem direct_exact (f : A → B) (keep : B → Bool) (step : C → B → C) (s : C)
    (xs : List A) (m : Meter) :
    direct f keep step xs s m =
      (xs.foldl (fun z x => push keep step z (f x)) s,
        { m with calls := m.calls + 2 * xs.length + (values f keep xs).length }) := by
  induction xs generalizing s m with
  | nil => rfl
  | cons x xs ih =>
    cases e : keep (f x) <;>
      simp [direct, e, ih, values, push, Meter.call] <;> omega

def fused (f : A → B) (keep : B → Bool) (step : C → B → C) (s : C) (xs : List A) :=
  direct f keep step xs s (start xs)

/-- Both releases occur on the stored path. Each of peak and cumulative
allocation increases by the size of both buffers, even when the consumer ignores its input. -/
theorem compare_runs (f : A → B) (keep : B → Bool) (step : C → B → C) (s : C)
    (xs : List A) :
    let old := stored f keep step s xs
    let new := fused f keep step s xs
    let extra := xs.length + (values f keep xs).length
    old.1 = new.1 ∧ old.2.live = new.2.live ∧ old.2.calls = new.2.calls ∧
      old.2.allocated = new.2.allocated + extra ∧ old.2.peak = new.2.peak + extra := by
  simp only [fused, stored_exact, direct_exact, start, fuse]
  exact ⟨trivial, trivial, by omega, by omega, by omega⟩

theorem ordered (f : A → B) (keep : B → Bool) (xs : List A) :
    (fused f keep (fun ys y => ys ++ [y]) [] xs).1 = values f keep xs := by
  have h (ys zs : List B) :
      ys.foldl (fun ws y => ws ++ [y]) zs = zs ++ ys := by
    induction ys generalizing zs <;> simp_all
  simp only [fused, direct_exact, ← fuse, h, List.nil_append]

end SquareKit.ProducerFusion
