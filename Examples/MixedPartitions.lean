import Applications.AD.MixedPartitions

/-! Three labels, including mixed and transported coefficients on one coordinate. -/
noncomputable section
set_option autoImplicit false
namespace Examples.MixedPartitions
open Applications.AD.DualTower SquareKit.SmoothAlgebra
attribute [local instance] Stage.ring Stage.scalar Stage.smooth

def square : Operation 1 := substitute multiplication (fun _ => projection 0)

def triple (a b c d e f g h : ℝ) : Cube 3 :=
  join (join (join a b) (join c d)) (join (join e f) (join g h))

/-- Coordinates in order ∅, 0, 1, 01, 2, 02, 12, 012.
The products are computed independently by tower multiplication. -/
theorem square_rule (a b c d e f g h : ℝ) :
    partitions square (fun _ => triple a b c d e f g h) id =
      2 * (a*h + b*g + c*f + d*e) := by
  rw [← top_partitions, square, run, Structure.substitute, Structure.multiplication,
    Structure.projection]
  let z : DualNumber (DualNumber (DualNumber ℝ)) := triple a b c d e f g h
  change (z*z).snd.snd.snd = _
  have hz : z = ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩ := rfl
  simp only [TrivSqZeroExt.snd_mul,smul_eq_mul,op_smul_eq_mul,
    TrivSqZeroExt.snd_add]
  rw [hz]
  simp only [TrivSqZeroExt.fst,TrivSqZeroExt.snd]
  ring

def ones : Fin 1 → Cube 3 := fun _ => triple 1 1 1 1 1 1 1 1

example : ∀ s, read 3 s (ones 0) = 1 := by
  intro s
  obtain ⟨i,j,k,hs⟩ : ∃ i j k, s = ![i,j,k] := ⟨s 0,s 1,s 2, by funext a; fin_cases a <;> rfl⟩
  subst s
  cases i <;> cases j <;> cases k <;> rfl

theorem eight : partitions square ones id = 8 := by
  unfold ones
  rw [square_rule]
  norm_num

example : partitions square (fun _ => triple 1 0 0 0 0 0 0 1) id = 2 := by
  rw [square_rule]
  norm_num

example : partitions (constant 1 17) ones id = 0 := by
  rw [← top_partitions, run, Structure.constant]
  rfl

def skip : Fin 2 → Fin 3 := ![0,2]

theorem skip_mono : StrictMono skip := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | decide | exact (by contradiction)

example : partitions square ones skip = 4 := by
  rw [← read_run _ _ _ skip_mono, square, run, Structure.substitute,
    Structure.multiplication, Structure.projection]
  let z : DualNumber (DualNumber (DualNumber ℝ)) := ones 0
  change (z*z).snd.fst.snd = _
  have hz : z = ⟨⟨⟨1,1⟩,⟨1,1⟩⟩,⟨⟨1,1⟩,⟨1,1⟩⟩⟩ := rfl
  simp only [TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_mul,smul_eq_mul,op_smul_eq_mul,
    TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add]
  rw [hz]
  norm_num [TrivSqZeroExt.fst,TrivSqZeroExt.snd]

example : partitions square (fun i => face 3 (mask skip) (ones i)) id = 0 := by
  rw [partitions_face _ _ _ strictMono_id, ite_eq_right]
  intro h
  exact (by decide : ¬ mask (id : Fin 3 → Fin 3) 1 ≤ mask skip 1) (h 1)

/-- A coefficient query supplied only as a Boolean selector. -/
example (s : Fin 3 → Bool) :
    ∃ k, ∃ e : Fin k → Fin 3, StrictMono e ∧ mask e = s ∧
      read 3 s (run 3 square ones) = partitions square ones e := by
  obtain ⟨k,e,he,rfl⟩ := enumerate s
  exact ⟨k,e,he,rfl,read_run _ _ _ he⟩

/-- The inner square contributes even at blocks of size two and three. -/
theorem fourth :
    (∑ c : OrderedFinpartition 3,
      iteratedFDeriv ℝ c.length square.val (fun _ => 1)
        (fun j _ => partitions square ones (c.emb j))) = 64 := by
  have h := nested square (fun _ => square) ones id strictMono_id
  have hbase : square.val (fun a => read 3 (fun _ => false) (ones a)) = 1 := one_mul _
  simp only [hbase, Function.id_comp] at h
  refine h.symm.trans ?_
  rw [partitions_substitute _ _ _ _ strictMono_id]
  have hsq : run 3 square ones = triple 1 2 2 4 2 4 4 8 := by
    rw [square, run, Structure.substitute, Structure.multiplication, Structure.projection]
    let z : DualNumber (DualNumber (DualNumber ℝ)) := ones 0
    change z*z = (⟨⟨⟨1,2⟩,⟨2,4⟩⟩,⟨⟨2,4⟩,⟨4,8⟩⟩⟩ : DualNumber (DualNumber (DualNumber ℝ)))
    have hz : z = ⟨⟨⟨1,1⟩,⟨1,1⟩⟩,⟨⟨1,1⟩,⟨1,1⟩⟩⟩ := rfl
    ext <;> simp only [TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_mul,smul_eq_mul,op_smul_eq_mul,
      TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add] <;> rw [hz] <;>
      norm_num [TrivSqZeroExt.fst,TrivSqZeroExt.snd]
  simp only [hsq, square_rule]
  norm_num

end Examples.MixedPartitions
