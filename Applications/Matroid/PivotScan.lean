/-! # Pivot observations with composed and tabulated residual columns

The scan needs only arithmetic operations. ColumnReduction proves the link
to linear elimination over a field. Keeping this kernel independent of the
field library also permits native measurements over binary columns.
-/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PivotScan

inductive Mode
  | composed
  | projected

universe u w
variable {k : Type u} {E : Type w} {r : Nat}
local notation "V" => Fin r → k

def initial : Mode → V → V
  | .composed => id
  | .projected => fun x => (Vector.ofFn x).get

variable [Sub k] [Mul k] (divide : k → k → k)

/-- Storing a closure still performs the four reads for each requested row.
The projected version has the same values but can rebuild the table per read. -/
def extend (m : Mode) (f : V → V) (b : V) (i : Fin r) (y : V) : V :=
  let x := f y
  match m with
  | .composed => fun j => x j - divide (x i) (b i) * b j
  | .projected =>
    let c := divide (x i) (b i)
    (Vector.ofFn (fun j => x j - c * b j)).get

structure State (k : Type u) (E : Type w) (r : Nat) where
  pivots : List (E × Fin r)
  reduce : (Fin r → k) → (Fin r → k)

variable [Zero k] [DecidableEq k] (v : E → Fin r → k)

def step (m : Mode) (s : State k E r) (e : E) : State k E r :=
  let b := s.reduce (v e)
  match (List.finRange r).find? (fun i => decide (b i ≠ 0)) with
  | none => s
  | some i => ⟨(e,i) :: s.pivots, extend divide m s.reduce b i⟩

/-- The successful labels and their first nonzero residual rows, in scan order. -/
def trace (m : Mode) (xs : List E) : List (E × Fin r) :=
  (xs.foldl (step divide v m) ⟨[], initial m⟩).pivots.reverse

omit [Sub k] [Mul k] [Zero k] [DecidableEq k] in
theorem initial_eq (m : Mode) : initial (k := k) (r := r) m = id := by
  cases m with
  | composed => rfl
  | projected => funext x i; simp [initial, Vector.get]; rfl

omit [Zero k] [DecidableEq k] in
theorem extend_eq (m : Mode) (f : V → V) (b : V) (i : Fin r) (y : V) (j : Fin r) :
    extend divide m f b i y j = f y j - divide (f y i) (b i) * b j := by
  cases m <;> simp [extend, Vector.get]
  rfl

theorem step_eq (m : Mode) : step divide v m = step divide v .composed := by
  have h : extend (r := r) divide m = extend divide .composed := by
    funext f b i x j
    rw [extend_eq, extend_eq]
  funext s e
  simp only [step, h]

theorem trace_eq (m : Mode) (xs : List E) :
    trace divide v m xs = trace divide v .composed xs := by
  rw [trace, trace, step_eq, initial_eq, initial_eq]

/-- Keep the vector as the result type across the call boundary. -/
structure Tables (k : Type u) (E : Type w) (r : Nat) where
  pivots : List (E × Fin r)
  reduce : (Fin r → k) → Vector k r

/-- Shared by the production solver and the instrumented trace. -/
def vectorExtend (f : V → Vector k r) (b : Vector k r) (i : Fin r) (y : V) : Vector k r :=
  let x := f y
  let c := divide (x.get i) (b.get i)
  Vector.ofFn (fun j => x.get j - c * b.get j)

def vectorStep (s : Tables k E r) (e : E) : Tables k E r :=
  let b := s.reduce (v e)
  match (List.finRange r).find? (fun i => decide (b.get i ≠ 0)) with
  | none => s
  | some i => ⟨(e,i) :: s.pivots, vectorExtend divide s.reduce b i⟩

def vectorTrace (xs : List E) : List (E × Fin r) :=
  (xs.foldl (vectorStep divide v) ⟨[],Vector.ofFn⟩).pivots.reverse

def Tables.observe (s : Tables k E r) : State k E r :=
  ⟨s.pivots, fun y => (s.reduce y).get⟩

theorem observe_vectorStep (s : Tables k E r) (e : E) :
    (vectorStep divide v s e).observe = step divide v .projected s.observe e := by
  unfold step vectorStep
  dsimp only [Tables.observe]
  split <;> rfl

theorem vectorTrace_eq (xs : List E) :
    vectorTrace divide v xs = trace divide v .composed xs := by
  have h (s : Tables k E r) (ys : List E) :
      (ys.foldl (vectorStep divide v) s).observe =
        ys.foldl (step divide v .projected) s.observe := by
    induction ys generalizing s with
    | nil => rfl
    | cons e ys ih => rw [List.foldl_cons, ih, observe_vectorStep, List.foldl_cons]
  rw [← trace_eq _ _ .projected]
  exact congrArg (fun t => t.pivots.reverse) (h ⟨[],Vector.ofFn⟩ xs)

end Applications.Matroid.PivotScan
