import Applications.AD.PartitionVisits
import Examples.MixedPartitions

/-! Structural and analytic witnesses with repeated visits. -/
noncomputable section
set_option autoImplicit false
namespace Examples.PartitionVisits
open Applications.Containers Applications.Containers.Visits
open Applications.AD Applications.AD.DualTower Examples.MixedPartitions
open OrderedFinpartition
open Classical
open SquareKit.SmoothAlgebra
attribute [local instance] Stage.ring Stage.scalar Stage.smooth

def aba : Fin 3 → Bool := ![false,true,false]

def addresses : Fin 3 ↪ Bool × Bool :=
  ⟨![(false,false),(true,false),(false,true)], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

def frame : Higher.Frame (Bool × Bool) ℕ 3 := ⟨addresses, fun _ => 7⟩

def parts := (Higher.compose Bool Bool ℕ 3).symm frame

theorem restore : Higher.compose Bool Bool ℕ 3 parts = frame := Equiv.apply_symm_apply _ _

theorem outer : visits (itinerary parts) = aba := by
  rw [outer_word, restore]
  funext i
  fin_cases i <;> rfl

theorem interleaved :
    let c := parts.1
    c.index 0 = c.index 2 ∧ c.index 0 ≠ c.index 1 := by
  have h (i : Fin 3) : parts.2.1.1 (parts.1.index i) = aba i := congrFun outer i
  let p := (regroup Bool 3 (itinerary parts)).2
  have hi : Function.Injective (label (visits (itinerary parts)) p) := by
    have eq : label (visits (itinerary parts)) p = ⇑parts.2.1.1 :=
      funext fun b => congrArg parts.2.1.1 (Blocks.index_emb parts.1 b _)
    rw [eq]
    exact parts.2.1.1.injective
  exact ⟨(maximal_iff _ p).mp hi 0 2 ((h 0).trans (h 2).symm),
    fun e => Bool.false_ne_true ((h 0).symm.trans ((congrArg parts.2.1.1 e).trans (h 1)))⟩

example (b : Fin parts.1.length) :
    Function.Injective (fun j => (addresses (parts.1.emb b j)).2) := by
  have h : visits (itinerary parts) = fun i => (addresses i).1 := by
    rw [outer_word, restore]
    rfl
  have hc : Compatible (fun i => (addresses i).1) parts.1 := by
    rw [← h]
    exact (regroup Bool 3 (itinerary parts)).2.2
  exact inside addresses ⟨parts.1,hc⟩ b

def nestedFill (x : Fin 3 → ℕ) :=
  Higher.fill parts.2.1 (fun b => Higher.fill (parts.2.2 b) (x ∘ parts.1.emb b))

theorem plug (x : Fin 3 → ℕ) (i : Fin 3) :
    nestedFill x (addresses i).1 (addresses i).2 = x i := by
  have h := (structural parts x).2
  rw [restore] at h
  exact (congrFun h (addresses i)).symm.trans (Higher.selected frame x i)

example :
    nestedFill (fun _ => 7) false false = nestedFill (fun _ => 7) false true ∧
    nestedFill ![3,4,5] false false ≠ nestedFill ![3,4,5] false true := by
  refine ⟨(plug _ 0).trans (plug (fun _ => 7) 2).symm, fun h => ?_⟩
  exact (by decide : (3:ℕ) ≠ 5) ((plug ![3,4,5] 0).symm.trans (h.trans (plug ![3,4,5] 2)))

def separate (w : Fin 3 → Bool) : Choice Bool 3 := ⟨atomic 3,w⟩

theorem lost : separate aba ≠ itinerary parts ∧ visits (separate aba) = visits (itinerary parts) := by
  have h : visits (separate aba) = aba := funext fun i =>
    congrArg aba (Blocks.index_emb (atomic 3) i (0 : Fin 1))
  refine ⟨fun e => ?_, h.trans outer.symm⟩
  have same (d : Choice Bool 3) (eq : d = itinerary parts) : d.1.index 0 = d.1.index 2 :=
    eq.symm ▸ interleaved.1
  exact (by decide : (0 : Fin 3) ≠ 2)
    ((Blocks.index_emb (atomic 3) (0 : Fin 3) (0 : Fin 1)).symm.trans
      ((same _ e).trans (Blocks.index_emb (atomic 3) (2 : Fin 3) (0 : Fin 1))))

def record (_ : Fin 3) (a : Bool) : Function.End (List Bool) := List.cons a

/-- Reading B then the two A visits in block order would change the trace. -/
example :
    ordered record (visits (itinerary parts)) [] = [false,true,false] ∧
    ordered record ![true,false,false] [] = [true,false,false] := by
  rw [outer]
  constructor <;> rfl

example {R : Type} [Semiring R] (u : Fin 3 → Bool → R) :
    (∑ c : OrderedFinpartition 3, ∑ l : Fin c.length → Bool, ordered u (visits ⟨c,l⟩)) =
      ∑ w : Fin 3 → Bool, ordered u w * (Fintype.card (Grouping w) : R) := by
  simpa using weighted u (fun _ _ => (1 : R))

def z : Fin 1 → Cube 2 := MixedEvaluation.pack 0 (fun _ => 1) (fun _ => 1) 0

private theorem product_z : top (z 0 * z 0) = 2 := by
  let y : DualNumber (DualNumber ℝ) := z 0
  change (y*y).snd.snd = 2
  have hy : y = ⟨⟨0,1⟩,⟨1,0⟩⟩ := rfl
  simp only [TrivSqZeroExt.snd_mul,TrivSqZeroExt.snd_add,smul_eq_mul,op_smul_eq_mul]
  rw [hy]
  norm_num [TrivSqZeroExt.fst, TrivSqZeroExt.snd]

theorem double_visit :
    contribution square z id (atomic 2) (fun _ => 0) = 2 := by
  have h (j : Fin 2) :
      read 2 (mask (id ∘ (atomic 2).emb j)) (z 0) = 1 := by
    fin_cases j <;> rfl
  let L := iteratedFDeriv ℝ 2 square.val (fun i => read 2 (fun _ => false) (z i))
  let v : Fin 2 → Fin 1 → ℝ := fun j i => read 2 (mask (id ∘ (atomic 2).emb j)) (z i)
  have hv : v = fun _ _ => 1 := by
    funext j i
    fin_cases i
    exact h j
  have ht : L v = contribution square z id (atomic 2) (fun _ => 0) := by
    rw [RepeatedSensitivity.words, Fintype.sum_unique]
    rfl
  rw [← ht,hv]
  unfold L
  rw [← full, square, DualTower.run, Structure.substitute, Structure.multiplication, Structure.projection]
  change top (z 0 * z 0) = 2
  exact product_z

example :
    (∑ l : Fin (atomic 2).length ↪ Fin 1, contribution square z id (atomic 2) l) ≠
      contribution square z id (atomic 2) (fun _ => 0) := by
  have : IsEmpty (Fin (atomic 2).length ↪ Fin 1) :=
    ⟨fun l => (by decide : (0:Fin 2) ≠ 1)
      (l.injective (Subsingleton.elim _ _))⟩
  rw [double_visit, Finset.sum_of_isEmpty]
  norm_num

theorem total :
    (∑ w : Fin 2 → Fin 1, ∑ p : Grouping w, contribution square z id p.1 (label w p)) = 2 := by
  rw [← visits_run _ _ _ strictMono_id]
  have hm : mask (id : Fin 2 → Fin 2) = fun _ => true := by funext i; simp [mask]
  rw [hm, square, DualTower.run, Structure.substitute, Structure.multiplication, Structure.projection]
  exact product_z

example :
    (∑ c : OrderedFinpartition 2, ∑ l : Fin c.length ↪ Fin 1, contribution square z id c l) +
      (∑ c : OrderedFinpartition 2,
        ∑ l : {l : Fin c.length → Fin 1 // ¬ Function.Injective l},
          contribution square z id c l.1) = 2 := by
  rw [← split_partitions, ← read_run _ _ _ strictMono_id, visits_run _ _ _ strictMono_id]
  exact total

/-- Even fixing the itinerary leaves two distinct witnesses. -/
example : 2 ≤ Fintype.card (Grouping aba) := by
  have hs : visits (separate aba) = aba := lost.2.trans outer
  have compatible (d : Choice Bool 3) (h : visits d = aba) : Compatible aba d.1 := by
    rw [← h]
    exact (regroup Bool 3 d).2.2
  let p : Grouping aba := ⟨(separate aba).1,compatible _ hs⟩
  let q : Grouping aba := ⟨(itinerary parts).1,compatible _ outer⟩
  have ne : p ≠ q := by
    intro e
    have hh : p.1.index 0 = p.1.index 2 := e.symm ▸ (show q.1.index 0 = q.1.index 2 from interleaved.1)
    exact (by decide : (0 : Fin 3) ≠ 2)
      ((Blocks.index_emb (atomic 3) (0 : Fin 3) (0 : Fin 1)).symm.trans
        (hh.trans (Blocks.index_emb (atomic 3) (2 : Fin 3) (0 : Fin 1))))
  exact Fintype.one_lt_card_iff.mpr ⟨p,q,ne⟩

end Examples.PartitionVisits
