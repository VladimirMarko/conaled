import Applications.Matroid.PivotTariff
import Examples.FiniteSharing

/-! # Choosing storage while computing a labelled independence decision -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.AdaptivePivot
open Applications.Matroid PivotScan

variable {k E : Type*} [Field k] [DecidableEq k] [DecidableEq E] {r : ℕ}

/-- Materialize the labels once, before testing membership. -/
def independent (v : E → Fin r → k) (xs : List E) (fee : ℕ) : Bool :=
  let labels := (adaptiveTrace (· / ·) v (Tariff.select fee r) xs).map Prod.fst
  xs.all fun e => decide (e ∈ labels)

theorem decision (v : E → Fin r → k) (xs : List E) (fee : ℕ) :
    independent v xs fee = ColumnReduction.independent v xs := by
  rw [independent,adaptiveTrace_eq]
  exact ColumnReduction.trace_decision v _ xs

theorem correct (v : E → Fin r → k) (xs : List E) (fee : ℕ) :
    independent v xs fee = true ↔ LinearIndepOn k v (ColumnReduction.labels xs) := by
  rw [decision,ColumnReduction.independent_iff]

theorem binary {I : Type} (v : I → Fin r → Fin 2) (xs : List I) (policy : ℕ → Storage) :
    adaptiveTrace (· * ·) v policy xs = ColumnReduction.linearTrace (k := ZMod 2) v xs := by
  exact (adaptiveTrace_eq _ _ _ _).trans (FiniteSharing.binary_trace v _ xs)

open Tariff

/-- A single schedule can switch in both directions. The third accepted
pivot makes eager evaluation cheaper on the next accepted column. -/
example : [0,1,2,3].map (select 4 8) = [.eager,.frozen,.frozen,.eager] := by decide

/-- The first four columns of the eight-row control, in input order. -/
def input (x : Fin 4) (i : Fin 8) : Fin 2 :=
  if (#[1,128,2,3] : Array ℕ)[x.val]!.testBit i.val then 1 else 0

def bank : Bank (Fin 2) 8 :=
  ([0,1,2].foldl (advance (· * ·) input (select 4 8)) ⟨[],[]⟩).bank

/-- The chosen policy meets the competing quote on the rejected fourth
column, but loses two units against the competitor in hindsight. -/
theorem rejection :
    let d := bank.length
    let a := select 4 8 d
    let result := attempt (· * ·) bank (input 3) a
    let hit := result.map Prod.fst
    d = 3 ∧ a = .eager ∧ result = none ∧
      result = attempt (· * ·) bank (input 3) .frozen ∧
      price 4 d hit a ≤ quote 4 8 d .frozen ∧
      price 4 d hit .frozen + 2 = price 4 d hit a := by
  have h := attempt_bound (· * ·) bank (input 3) 4 .frozen
  exact ⟨rfl,rfl,rfl,h.1,h.2,rfl⟩

example : independent (k := ZMod 2) FiniteSharing.columns [1,1,2] 4 = true ∧
    independent (k := ZMod 2) FiniteSharing.columns [0,1,1,2] 4 = false := by decide +kernel

end Examples.AdaptivePivot
