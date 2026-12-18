import Applications.Memoization.Batch

/-! Select under a row-production tariff and a hard auxiliary payload budget.
Execution needs only the selected method and a total row. -/
namespace Applications.Memoization.Batch
variable {n : Nat} {V S E : Type}

inductive Method where
  | direct | table | memo
  deriving Repr, DecidableEq

/-- The table price assumes a flat vector. A memo entry holds key and value.
Each materialized slot pays allocation, initialization and retirement. -/
def slots (n : Nat) (w : Work) : Method → Nat
  | .direct => 0
  | .table => n
  | .memo => 2*w.misses

def price (n fee : Nat) (w : Work) (m : Method) : Nat :=
  w.requests + 3 * slots n w m + match m with
  | .direct => fee*w.requests
  | .table => fee*n + w.requests
  | .memo => fee*w.misses + w.requests + w.probes

/-- Key analysis visits each request, tests the memo list and performs
its comparisons. Charge three events per temporary key and three quotes. -/
def preparation (w : Work) := 2*w.requests + w.probes + 3*w.misses + 3

def select (n fee budget : Nat) (w : Work) : Method :=
  let use := if slots n w .table ≤ budget ∧ price n fee w .table < price n fee w .direct
    then Method.table else .direct
  if slots n w .memo ≤ budget ∧ price n fee w .memo < price n fee w use then .memo else use

theorem cheapest (n fee budget : Nat) (w : Work) :
    let m := select n fee budget w
    slots n w m ≤ budget ∧
      ∀ p, slots n w p ≤ budget → price n fee w m ≤ price n fee w p := by
  simp only [select]
  split_ifs <;> constructor
  all_goals first | (intro p hp; cases p; all_goals omega) | omega | exact Nat.zero_le _

def ceiling (m : Nat) : Work := ⟨m,m,m*m⟩

/-- The choices first use pessimistic bounds if only a request cap is known. -/
theorem capped (xs : List (Fin n)) {m : Nat} (h : xs.length ≤ m) (p : Method) (fee : Nat) :
    let w := predict [] xs
    slots n w p ≤ slots n (ceiling m) p ∧ price n fee w p ≤ price n fee (ceiling m) p := by
  obtain ⟨r,d,c⟩ := bounds xs []
  simp only [List.length_nil,Nat.zero_add] at c
  have b := Nat.mul_le_mul_left fee h
  have e := Nat.mul_le_mul_left fee (d.trans h)
  have t := Nat.mul_le_mul h h
  cases p <;> simp only [slots,price,ceiling,r] <;> omega

def execute (R : Representation (Fin n)) (f : Fin n → V) (xs : List (Fin n)) :
    Method → List V
  | .direct => xs.map f
  | .table =>
    let t := R.tabulate f
    xs.map (R.lookup t)
  | .memo => (sparse f [] xs).1

theorem execute_eq (R : Representation (Fin n)) (f : Fin n → V) (xs : List (Fin n))
    (m : Method) : execute R f xs m = xs.map f := by
  cases m <;> simp [execute,sparse_eq]

/-- Ordered reads may change the state or abort at the first error. -/
def reads (a : Fin n → S → Except E (V × S)) (s : S) :
    List (Fin n) → Except E (List V × S)
  | [] => .ok ([],s)
  | i::xs => do
    let (v,t) ← a i s
    let (vs,u) ← reads a t xs
    return (v::vs,u)

structure Permission (a : Fin n → S → Except E (V × S)) where
  row : Fin n → V
  pure_read : ∀ i s, a i s = .ok (row i,s)

/-- Refutations concern the global permission. Particular workloads can
still be safe, for example a single read or no reads. -/
inductive Evidence (a : Fin n → S → Except E (V × S)) where
  | missing
  | refuted (no : ¬ Nonempty (Permission a))
  | certified (p : Permission a)

inductive Decision where
  | missingProof
  | incompatible
  | chosen (m : Method)
  deriving DecidableEq, Repr

/-- Both refusals preserve the original order and multiplicity of reads. -/
def compile (R : Representation (Fin n)) (a : Fin n → S → Except E (V × S))
    (proof : Evidence a) (fee budget : Nat) (s : S) (xs : List (Fin n)) :
    Decision × Except E (List V × S) :=
  match proof with
  | .missing => (.missingProof,reads a s xs)
  | .refuted _ => (.incompatible,reads a s xs)
  | .certified p =>
    let m := select n fee budget (predict [] xs)
    (.chosen m,.ok (execute R p.row xs m,s))

theorem compile_eq (R : Representation (Fin n)) (a : Fin n → S → Except E (V × S))
    (proof : Evidence a) (fee budget : Nat) (s : S) (xs : List (Fin n)) :
    (compile R a proof fee budget s xs).2 = reads a s xs := by
  cases proof with
  | missing | refuted => rfl
  | certified p =>
    simp only [compile,execute_eq]
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [reads,p.pure_read]
      simp [Bind.bind,Except.bind,← ih]
      rfl

end Applications.Memoization.Batch
