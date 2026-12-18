import Applications.Matroid.PivotScan

/-! # Choosing residual storage before a pivot search

A successful scan already knows the zero prefix and the first nonzero
value. Only the suffix needs evaluating when retaining this column.
-/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PivotScan
universe u w
variable {k : Type u} {E : Type w} {r : Nat}
local notation "V" => Fin r → k

abbrev Bank (k : Type u) (r : Nat) := List (Fin r × Vector k r)
abbrev Factors (k : Type u) (r : Nat) := List (k × Vector k r)

variable [Sub k] [Mul k] (divide : k → k → k)

/-- Newest pivot first. The oldest update acts first. -/
def row (y : V) (j : Fin r) : Factors k r → k
  | [] => y j
  | (c,b) :: ts => row y j ts - c * b.get j

def freeze (y : V) : Bank k r → Factors k r
  | [] => []
  | (i,b) :: bs =>
    let ts := freeze y bs
    (divide (row y i ts) (b.get i),b) :: ts

def eager : Bank k r → V → Vector k r
  | [] => Vector.ofFn
  | (i,b) :: bs => vectorExtend divide (eager bs) b i

theorem row_eq (y : V) (j : Fin r) (bs : Bank k r) :
    row y j (freeze divide y bs) = (eager divide bs y).get j := by
  induction bs generalizing j with
  | nil => simp [freeze,row,eager,Vector.get]; rfl
  | cons t bs ih =>
    rcases t with ⟨i,b⟩
    simp [freeze,row,eager,vectorExtend,ih,Vector.get]
    rfl

variable [Zero k] [DecidableEq k]

def probe (f : V) (is : List (Fin r)) : Option (Fin r × k) :=
  is.findSome? fun i =>
    let a := f i
    if a ≠ 0 then some (i,a) else none

def complete (f : V) (i : Fin r) (a : k) : Vector k r :=
  Vector.ofFn fun j => if j < i then 0 else if j = i then a else f j

omit [Sub k] [Mul k] in
theorem probe_eq (f : V) (is : List (Fin r)) :
    probe f is = (is.find? fun i => decide (f i ≠ 0)).map (fun i => (i,f i)) := by
  unfold probe
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases h : f i = 0 <;> simp [List.findSome?,List.find?,h]; simpa using ih

omit [Sub k] [Mul k] in
theorem complete_eq (b : Vector k r) {i : Fin r}
    (h : (List.finRange r).find? (fun j => decide (b.get j ≠ 0)) = some i) :
    complete b.get i (b.get i) = b := by
  obtain ⟨_,j,hj,rfl,hz⟩ := List.find?_eq_some_iff_getElem.mp h
  ext l hl
  simp only [complete,Vector.getElem_ofFn]
  split
  · rename_i hlt
    have z := hz l (by simpa using hlt)
    symm; simpa [Vector.get] using z
  split
  · rename_i he
    rw [← he]
    rfl
  rfl

inductive Storage
  | eager | frozen
  deriving DecidableEq, Repr

def attempt (bs : Bank k r) (y : V) : Storage → Option (Fin r × Vector k r)
  | .eager =>
    let b := eager divide bs y
    ((List.finRange r).find? fun i => decide (b.get i ≠ 0)).map fun i => (i,b)
  | .frozen =>
    let ts := freeze divide y bs
    let f := fun j => row y j ts
    (probe f (List.finRange r)).map fun (i,a) => (i,complete f i a)

theorem attempt_eq (bs : Bank k r) (y : V) (m : Storage) :
    attempt divide bs y m = attempt divide bs y .eager := by
  cases m with
  | eager => rfl
  | frozen =>
    simp only [attempt,probe_eq,row_eq]
    cases h : (List.finRange r).find? (fun i => decide ((eager divide bs y).get i ≠ 0)) with
    | none => rfl
    | some i => simp only [Option.map_some,complete_eq _ h]

structure History (k : Type u) (E : Type w) (r : Nat) where
  pivots : List (E × Fin r)
  bank : Bank k r

variable (v : E → Fin r → k) (policy : Nat → Storage)

def advance (s : History k E r) (e : E) : History k E r :=
  match attempt divide s.bank (v e) (policy s.bank.length) with
  | none => s
  | some (i,b) => ⟨(e,i) :: s.pivots,(i,b) :: s.bank⟩

def adaptiveTrace (xs : List E) : List (E × Fin r) :=
  (xs.foldl (advance divide v policy) ⟨[],[]⟩).pivots.reverse

def observe (s : History k E r) : Tables k E r := ⟨s.pivots,eager divide s.bank⟩

theorem observe_advance (s : History k E r) (e : E) :
    observe divide (advance divide v policy s e) = vectorStep divide v (observe divide s) e := by
  unfold advance
  rw [attempt_eq]
  simp only [attempt,vectorStep,observe]
  split <;> rename_i he <;> split <;> rename_i hf <;>
    erw [hf] at he <;> cases he <;> rfl

theorem adaptiveTrace_eq (xs : List E) :
    adaptiveTrace divide v policy xs = trace divide v .composed xs := by
  have h (s : History k E r) (ys : List E) :
      observe divide (ys.foldl (advance divide v policy) s) =
        ys.foldl (vectorStep divide v) (observe divide s) := by
    induction ys generalizing s with
    | nil => rfl
    | cons e ys ih => rw [List.foldl_cons,ih,observe_advance,List.foldl_cons]
  rw [← vectorTrace_eq]
  exact congrArg (fun t => t.pivots.reverse) (h ⟨[],[]⟩ xs)

end Applications.Matroid.PivotScan
