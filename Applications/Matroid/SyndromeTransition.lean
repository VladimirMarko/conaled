import Applications.Matroid.SyndromeSpan
import Applications.Matroid.CodeTrellis

/-! # Trellis edges in syndrome coordinates -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open Set ColumnReduction CodeTrellis
variable {k E : Type*} [Field k] [Fintype E] {r n : ℕ}
  (v : E → Fin r → k) (S : Set E)

/-- Identify a feasible state by its partial syndrome. -/
def stateValue (a : CodeState (dependencySpace v) S) : Fin r → k :=
  (syndromeEquiv (dependencySpace v) S (columnMap v) rfl a).val

theorem stateValue_injective : Function.Injective (stateValue v S) :=
  fun _ _ h ↦ (syndromeEquiv _ _ _ rfl).injective (Subtype.ext h)

theorem stateValue_codeState (x : dependencySpace v) :
    stateValue v S (codeState (dependencySpace v) S x) = contribution v S x.val :=
  (contribution_eq v S x.val).symm

theorem stateValue_range :
    Set.range (stateValue v S) = ↑(columnSpan v S ⊓ columnSpan v Sᶜ) := by
  rw [← partialSyndrome_range]
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact (syndromeEquiv (dependencySpace v) S (columnMap v) rfl a).property
  intro hz
  let f := syndromeEquiv (dependencySpace v) S (columnMap v) rfl
  exact ⟨f.symm ⟨z,hz⟩,congrArg Subtype.val (f.apply_symm_apply _)⟩

theorem contribution_insert {e : E} (he : e ∉ S) (x : E → k) :
    contribution v (insert e S) x = contribution v S x + x e • v e := by
  classical
  have h : (insert e S : Set E).indicator x = S.indicator x + x e • Pi.single e (1 : k) := by
    funext i
    by_cases hi : i = e
    · subst i; simp [he]
    simp [hi,Pi.single_eq_of_ne,Set.indicator]
  rw [contribution,h,map_add,map_smul,Recovery.columnMap_single]
  rfl

omit [Fintype E] in
theorem beforeCut_succ (e : Fin n ≃ E) (j : Fin n) :
    beforeCut e j.succ = insert (e j) (beforeCut e j.castSucc) := by
  ext a
  change (e.symm a).val < j.val + 1 ↔ a = e j ∨ (e.symm a).val < j.val
  rw [Nat.lt_succ_iff,le_iff_eq_or_lt,← Fin.ext_iff,e.symm_apply_eq]

variable (e : Fin n ≃ E) (j : Fin n)
local notation "C" => dependencySpace v

theorem edge_iff_syndrome (p : (canonical e (dependencySpace v)).State j.castSucc)
    (a : k) (q : (canonical e (dependencySpace v)).State j.succ) :
    (canonical e C).Edge j p a q ↔
      stateValue v (beforeCut e j.succ) q =
        stateValue v (beforeCut e j.castSucc) p + a • v (e j) := by
  have hn : e j ∉ beforeCut e j.castSucc := by simp [beforeCut]
  constructor
  · rintro ⟨x,rfl,rfl,rfl⟩
    rw [stateValue_codeState,stateValue_codeState,beforeCut_succ,contribution_insert v _ hn]
  intro h
  obtain ⟨x,rfl⟩ := codeState_surjective C (beforeCut e j.castSucc) p
  obtain ⟨y,rfl⟩ := codeState_surjective C (beforeCut e j.succ) q
  rw [stateValue_codeState,stateValue_codeState] at h
  classical
  let w := (beforeCut e j.castSucc).indicator x.val +
    (fun i ↦ if i = e j then a else 0) + (beforeCut e j.succ)ᶜ.indicator y.val
  have ha : w (e j) = a := by simp [w,hn,beforeCut_succ]
  have hp : contribution v (beforeCut e j.castSucc) w =
      contribution v (beforeCut e j.castSucc) x.val := by
    apply congrArg (columnMap v)
    apply Set.indicator_congr
    intro i hi
    have hne : i ≠ e j := fun h' ↦ hn (h' ▸ hi)
    simp [w,hi,hne,beforeCut_succ]
  have hq : contribution v (beforeCut e j.succ) w =
      contribution v (beforeCut e j.succ) y.val := by
    rw [h,beforeCut_succ,contribution_insert v _ hn,hp,ha]
  have ht : contribution v (beforeCut e j.succ)ᶜ w =
      contribution v (beforeCut e j.succ)ᶜ y.val := by
    apply congrArg (columnMap v)
    apply Set.indicator_congr
    intro i hi
    rw [beforeCut_succ,mem_compl_iff,mem_insert_iff,not_or] at hi
    simp [w,beforeCut_succ,hi.1,hi.2]
  have hw : w ∈ C := by
    change columnMap v w = 0
    rw [← contribution_add_compl v (beforeCut e j.succ),hq,ht,contribution_add_compl]
    exact y.property
  refine ⟨⟨w,hw⟩,stateValue_injective v _ ?_,ha,stateValue_injective v _ ?_⟩
  · rw [stateValue_codeState,stateValue_codeState]
    exact hp
  rw [stateValue_codeState,stateValue_codeState]
  exact hq

end Applications.Matroid.FieldPlucker
