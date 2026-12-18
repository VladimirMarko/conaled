import Applications.Matroid.SyndromeDecoder
import Applications.Matroid.SyndromeTransition

/-! # Feasible histories in the binary syndrome table -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.SyndromeDecoder
open Set Function ColumnReduction FieldPlucker
variable {E : Type*} [Fintype E] {n r : ℕ} (p : E ≃ Fin n) (v : E → Fin r → Bit)
  (cost : E → Bit → ℤ)

/-- Processed labels are listed most recent first, as in the history. -/
def price (xs : List E) (w : E → Bit) : ℤ := (xs.map fun e ↦ cost e (w e)).sum

def Records (xs : List E) (w : E → Bit) (x : Node E r) : Prop :=
  x.syndrome.get = contribution v (labels xs) w ∧
  x.score = price cost xs w ∧ x.history = xs.map (fun e ↦ (e,w e))

def Sound (xs : List E) (table : List (Node E r)) : Prop :=
  ∀ x ∈ table, ∃ w ∈ dependencySpace v, Records v cost xs w x

theorem records_congr {xs : List E} {w u : E → Bit} (h : EqOn w u (labels xs))
    {x : Node E r} (hx : Records v cost xs w x) : Records v cost xs u x := by
  refine ⟨hx.1.trans (congrArg (columnMap v) (indicator_congr h)),hx.2.1.trans ?_,
    hx.2.2.trans ?_⟩
  · apply congrArg List.sum
    exact List.map_congr_left fun e he ↦ congrArg (cost e) (h he)
  exact List.map_congr_left fun _ he ↦ congrArg _ (h he)

omit [Fintype E] in
theorem advance_syndrome (e : E) (es : List E) (x : Node E r) (b : Bit) :
    (advance cost (layer p v e es) x b).syndrome.get = x.syndrome.get + b • v e := by
  simp only [advance,layer,Recovery.get_ofFn]
  rfl

theorem records_advance {xs : List E} {w : E → Bit} {x : Node E r}
    (hx : Records v cost xs w x) {e : E} (he : e ∉ xs) (es : List E) :
    Records v cost (e :: xs) w (advance cost (layer p v e es) x (w e)) := by
  refine ⟨?_,?_,?_⟩
  · rw [advance_syndrome,hx.1,labels_cons,contribution_insert v _ he]
  · change x.score + cost e (w e) = _
    rw [hx.2.1,price,price,List.map_cons,List.sum_cons,add_comm]
  change (e,w e) :: x.history = _
  rw [hx.2.2,List.map_cons]

/-- A single span test decides whether an arbitrary prefix extends. -/
theorem can_finish (S : Set E) (w : E → Bit) :
    contribution v S w ∈ columnSpan v Sᶜ ↔ ∃ u ∈ dependencySpace v, EqOn w u S := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := (mem_columnSpan v Sᶜ _).mp h
    refine ⟨S.indicator w - y,?_,?_⟩
    · change columnMap v _ = 0
      rw [map_sub,he]
      exact sub_self _
    intro e he
    have hz : y e = 0 := notMem_support.mp (mt (@hy e) (not_not.mpr he))
    simp [he,hz]
  rintro ⟨u,hu,he⟩
  have h := contribution_add_compl v S u
  rw [show columnMap v u = 0 from hu] at h
  rw [show contribution v S w = contribution v S u from
      congrArg (columnMap v) (indicator_congr he),eq_neg_of_add_eq_zero_left h]
  exact Submodule.neg_mem _ (contribution_mem v _ _)

variable {xs es : List E} {e : E} {table : List (Node E r)}

theorem sound_step (he : e ∉ xs) (ht : labels es = (labels (e :: xs))ᶜ)
    (h : Sound v cost xs table) :
    Sound v cost (e :: xs) (step cost table (layer p v e es)) := by
  classical
  intro y hy
  obtain ⟨hm,hf⟩ := List.mem_filter.mp (mem_winners hy)
  obtain ⟨x,hx,ha⟩ := List.mem_flatMap.mp hm
  obtain ⟨w,_,hw⟩ := h x hx
  obtain ⟨b,rfl⟩ : ∃ b, y = advance cost (layer p v e es) x b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    exact ha.elim (fun h ↦ ⟨0,h⟩) (fun h ↦ ⟨1,h⟩)
  let u := update w e b
  have hu : EqOn w u (labels xs) := by
    intro j hj
    exact (update_of_ne (show j ≠ e from fun h ↦ he (h ▸ hj)) _ _).symm
  have hr := records_advance p v cost (records_congr v cost hu hw) he es
  rw [show u e = b from update_self _ _ _] at hr
  rw [feasible_iff,ht,hr.1] at hf
  obtain ⟨z,hz,heq⟩ := (can_finish v _ _).mp hf
  exact ⟨z,hz,records_congr v cost heq hr⟩

/-- For every codeword keep a path no dearer at its current syndrome. -/
def Dominates (xs : List E) (ys : List (Node E r)) : Prop :=
  ∀ w ∈ dependencySpace v, ∃ x ∈ ys, x.syndrome.get = contribution v (labels xs) w ∧
    x.score ≤ price cost xs w

theorem dominates_step (he : e ∉ xs) (ht : labels es = (labels (e :: xs))ᶜ)
    (h : Dominates v cost xs table) :
    Dominates v cost (e :: xs) (step cost table (layer p v e es)) := by
  intro w hw
  obtain ⟨x,hx,hs,hc⟩ := h w hw
  let y := advance cost (layer p v e es) x (w e)
  have hy : y.syndrome.get = contribution v (labels (e :: xs)) w := by
    unfold y
    rw [advance_syndrome,hs,labels_cons,contribution_insert v _ he]
  have hm : y ∈ candidates cost (layer p v e es) table := by
    refine List.mem_flatMap.mpr ⟨x,hx,?_⟩
    have hb : w e = 0 ∨ w e = 1 := by
      generalize w e = b
      fin_cases b
      · exact Or.inl rfl
      exact Or.inr rfl
    rcases hb with hb|hb <;> simp [y,hb]
  have hf : (layer p v e es).feasible y.syndrome = true := by
    rw [feasible_iff,ht,hy]
    exact (can_finish v _ _).mpr ⟨_,hw,fun _ _ ↦ rfl⟩
  have hkeep : y ∈ (candidates cost (layer p v e es) table).filter
      (fun a ↦ (layer p v e es).feasible a.syndrome) := List.mem_filter.mpr ⟨hm,hf⟩
  obtain ⟨z,hz,hez,hcz⟩ := covers_winners hkeep
  refine ⟨z,hz,by rw [hez,hy],hcz.trans ?_⟩
  change x.score + cost e (w e) ≤ _
  rw [price,List.map_cons,List.sum_cons,add_comm]
  exact add_le_add_right hc _

end Applications.Matroid.SyndromeDecoder
