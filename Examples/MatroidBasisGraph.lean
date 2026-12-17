import Applications.Matroid.BasisGraph
import Examples.MatroidBicycleDimension

/-! # Obstructions on a binary triangle and two parallel pairs -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidBasisGraph
open Applications.Matroid BasisGraph FieldPlucker Applications.Graphs.WalkPotential
open MatroidBicycleDimension

private theorem minor_pair (v : Fin 4 → Fin 2 → ZMod 2) (hv : ∃ x, minor v x ≠ 0)
    (a b : Fin 4) (h : v a 0 * v b 1 - v a 1 * v b 0 ≠ 0) :
    (maximalMinors v hv).IsBase {a,b} := by
  refine ⟨![a,b],by ext x; simp [eq_comm, or_comm],?_⟩
  change (Matrix.of (fun i j : Fin 2 => v (![a,b] i) j)).det ≠ 0
  rw [Matrix.det_fin_two]
  exact h

private theorem replace {M : Matroid (Fin 4)} {i j k : Fin 4}
    (a : M.IsBase {i,k}) (b : M.IsBase {j,k}) (h : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    (graph M).Adj {i,k} {j,k} := by
  exact ⟨a,b,i,by simp,j,by grind,by ext; grind⟩

private theorem replace_right {M : Matroid (Fin 4)} {i j k : Fin 4}
    (a : M.IsBase {k,i}) (b : M.IsBase {k,j}) (h : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    (graph M).Adj {k,i} {k,j} := by
  rw [Set.pair_comm k i] at a ⊢
  rw [Set.pair_comm k j] at b ⊢
  exact replace a b h

/-- All signs are negative, so reversal works but the triangle product is negative. -/
theorem triangle :
    ¬ ∃ p, Realizes (graph MatroidBicycle.system.native) (fun _ _ => (-1 : ℤˣ)) p := by
  have ha : MatroidBicycle.system.native.IsBase {0,1} :=
    minor_pair MatroidBicycle.triangle MatroidBicycle.full 0 1 (by decide)
  have hb : MatroidBicycle.system.native.IsBase {2,1} :=
    minor_pair MatroidBicycle.triangle MatroidBicycle.full 2 1 (by decide)
  have hc : MatroidBicycle.system.native.IsBase {0,2} :=
    minor_pair MatroidBicycle.triangle MatroidBicycle.full 0 2 (by decide)
  rintro ⟨p,h⟩
  have hab := replace ha hb (by decide)
  have hac := replace_right ha hc (by decide)
  rw [Set.pair_comm (0 : Fin 4) 2] at hc hac
  have hbc := replace_right hb hc (by decide)
  have bad := h.local_laws.triangle hab hbc hac
  exact (by decide : (-1 : ℤˣ) * -1 ≠ -1) bad

open Classical in
def twist (A B : Set (Fin 4)) : ℤˣ := if 2 ∈ A ∧ 2 ∈ B then -1 else 1

theorem twist_reverse (A B : Set (Fin 4)) : twist A B * twist B A = 1 := by
  by_cases ha : 2 ∈ A <;> by_cases hb : 2 ∈ B <;> simp [twist, ha, hb]

private theorem no_diagonal {M : Matroid (Fin 4)} {i j k l : Fin 4}
    (h : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) :
    ¬(graph M).Adj {i,j} {k,l} := by
  rintro ⟨_,_,x,_,y,_,he⟩
  have hi : i ∉ ({k,l} : Set (Fin 4)) := by grind
  have hj : j ∉ ({k,l} : Set (Fin 4)) := by grind
  rw [he] at hi hj
  grind

/-- The four bases of two parallel pairs give a chordless square.
The bottom edge alone carries a negative sign. -/
theorem square :
    ¬ ∃ p, Realizes (graph parallelPairs.native) twist p := by
  have a : parallelPairs.native.IsBase {0,2} := minor_pair pairs full 0 2 (by decide)
  have b : parallelPairs.native.IsBase {1,2} := minor_pair pairs full 1 2 (by decide)
  have c : parallelPairs.native.IsBase {1,3} := minor_pair pairs full 1 3 (by decide)
  have d : parallelPairs.native.IsBase {0,3} := minor_pair pairs full 0 3 (by decide)
  rintro ⟨p,h⟩
  have bad := h.local_laws.square (replace a b (by decide)) (replace_right b c (by decide))
    (replace_right a d (by decide)) (replace d c (by decide))
    (by intro he; have : (0 : Fin 4) ∈ ({1,3} : Set (Fin 4)) := he ▸ Set.mem_insert _ _; simp at this)
    (by intro he; have : (1 : Fin 4) ∈ ({0,3} : Set (Fin 4)) := he ▸ Set.mem_insert _ _; simp at this)
    (no_diagonal (by decide)) (no_diagonal (by decide))
  simp [twist] at bad

/-- No transport conditions survive on the empty ground. -/
theorem singleton {G : Type*} [Group G] (M : Matroid Empty) (w : Set Empty → Set Empty → G) :
    ∃ p, Realizes (graph M) w p := by
  apply (exists_potential_iff M w).mpr
  have h : Realizes (graph M) w (fun _ => 1) :=
    fun A B e => (e.ne (Subsingleton.elim A B)).elim
  exact h.local_laws

end Examples.MatroidBasisGraph
