import Applications.Matroid.IntersectionRelations
import Applications.Matroid.LowRankRelations
import Applications.Matroid.WeakFieldChart

/-! # Comparison of normalized cocircuit coordinates by short relations -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCoordinates
open Coefficients Set FieldPlucker
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {n : ℕ} {p : PluckerCoordinates F E (n+1)} {e : E} {u v : Fin n → E}

/-- Compare two tails differing by at most one label. With the new labels
in the old hyperplane, only the first two terms can survive. -/
private theorem ratio_step (hp : p.ThreeTerm)
    (hu : p (Fin.cons e u) ≠ 0) (hv : p (Fin.cons e v) ≠ 0)
    (hz : ∀ a ∈ range v, p (Fin.cons a u) = 0)
    (hd : (range v \ range u).ncard ≤ 1) (f : E) :
    p (Fin.cons f u) / p (Fin.cons e u) = p (Fin.cons f v) / p (Fin.cons e v) := by
  let x : Fin (n+2) → E := Fin.cons f (Fin.cons e v)
  have h : NullFamily (p.relationTerms x u) := by
    apply (p.bounded_three_iff.mpr hp) x u
    have hs : range x \ range u ⊆ insert f (insert e (range v \ range u)) := by
      unfold x
      rw [Fin.range_cons,Fin.range_cons]
      grind
    exact (ncard_le_ncard hs (((finite_range v).sdiff.insert e).insert f)).trans
      ((ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_insert_le _ _).trans
        (Nat.succ_le_succ hd))))
  have he := (Tract.nullFamily_pair_iff (p.relationTerms x u)
    (Fin.succ_ne_zero (0 : Fin (n+1))).symm (by
      intro k hk hk'
      cases k using Fin.cases with
      | zero => exact (hk rfl).elim
      | succ k =>
        cases k using Fin.cases with
        | zero => exact (hk' rfl).elim
        | succ i => simp [relationTerms,x,hz _ (mem_range_self i)])).mp h
  have h0 : x ∘ (0 : Fin (n+2)).succAbove = Fin.cons e v := by
    funext i
    simp [x]
  have h1 : x ∘ (0 : Fin (n+1)).succ.succAbove = Fin.cons f v := by
    funext i
    cases i using Fin.cases <;> simp [x]
  rw [div_eq_div_iff hu hv,mul_comm]
  simp only [relationTerms,h0,h1,Fin.val_succ,Fin.val_zero,Nat.reduceAdd,pow_one,pow_two,
    Tract.epsilon_mul_self,one_mul,← mul_assoc] at he
  exact he.symm

/-- The normalized coordinates agree if the second tail lies in the
hyperplane of the first. Exchange toward the second tail keeps the pivot,
and each step transports all the zeros needed for the next step. -/
theorem ratio_eq_of_tail {u : Fin n → E} (hp : p.Weak)
    (hu : p (Fin.cons e u) ≠ 0) (hv : p (Fin.cons e v) ≠ 0)
    (hz : ∀ a ∈ range v, p (Fin.cons a u) = 0) (f : E) :
    p (Fin.cons f u) / p (Fin.cons e u) = p (Fin.cons f v) / p (Fin.cons e v) := by
  have hi := Fin.cons_injective_iff.mp (p.injective_of_ne_zero hu)
  have hj := Fin.cons_injective_iff.mp (p.injective_of_ne_zero hv)
  by_cases h : range u ⊆ range v
  · have he := eq_of_subset_of_ncard_le h (by
      rw [ncard_range_of_injective hj.2,ncard_range_of_injective hi.2]) (finite_range v)
    exact ratio_step hp.2 hu hv hz (by simp [he]) f
  obtain ⟨a,ha,han⟩ := not_subset.mp h
  have hB := (p.isBase_range _).mpr hu
  have hD := (p.isBase_range _).mpr hv
  rw [Fin.range_cons] at hB hD
  have hae : a ≠ e := fun he ↦ hi.1 (he ▸ ha)
  obtain ⟨b,hb,hw⟩ := hp.1 _ _ hB hD a ⟨Or.inr ha,by simp [hae,han]⟩
  have hy : b ∈ range v \ range u :=
    ⟨hb.1.resolve_left (fun he ↦ hb.2 (Or.inl he)),fun h' ↦ hb.2 (Or.inr h')⟩
  let W := insert b (range u \ {a})
  have hW : p.IsBase (insert e W) := by
    rwa [show insert e W = insert b (insert e (range u) \ {a}) by unfold W; grind]
  obtain ⟨t,ht,htp⟩ := hW
  obtain ⟨i,hi'⟩ : e ∈ range t := ht.symm ▸ mem_insert e W
  let w := t ∘ i.succAbove
  have hew : range w = W := by
    rw [show w = t ∘ i.succAbove from rfl,range_delete (p.injective_of_ne_zero htp),hi',ht,
      insert_sdiff_self_of_notMem]
    unfold W
    grind
  have hn : p (Fin.cons e w) ≠ 0 := by
    rw [← p.isBase_range,Fin.range_cons,hew,← ht,p.isBase_range]
    exact htp
  have hwz (z) (hz' : z ∈ range w) : p (Fin.cons z u) = 0 := by
    rw [hew] at hz'
    rcases hz' with rfl | hzu
    · exact hz _ hy.1
    by_contra hne
    exact (Fin.cons_injective_iff.mp (p.injective_of_ne_zero hne)).1 hzu.1
  have hd : (range w \ range u).ncard ≤ 1 := by
    rw [hew]
    exact (ncard_le_ncard (show W \ range u ⊆ {b} by unfold W; grind)).trans (ncard_singleton b).le
  have step := ratio_step hp.2 hu hn hwz hd
  have hz' (z) (hzv : z ∈ range v) : p (Fin.cons z w) = 0 := by
    have he := (step z).symm
    rw [hz z hzv,zero_div,div_eq_zero_iff] at he
    exact he.resolve_right hn
  exact (step f).trans (ratio_eq_of_tail hp hn hv hz' f)
termination_by (range v \ range u).ncard
decreasing_by
  rw [hew]
  exact gap_decreases (finite_range v) ⟨ha,han⟩ hy

/-- Bring the replaced position to the front. Both signs cancel in the ratio. -/
theorem replacementChart_eq_cons (p : PluckerCoordinates F E (n+1))
    (b : Fin (n+1) → E) (i : Fin (n+1)) (f : E) :
    replacementChart p b f i =
      p (Fin.cons f (b ∘ i.succAbove)) / p (Fin.cons (b i) (b ∘ i.succAbove)) := by
  have h := p.cons_delete (Function.update b i f) i
  have he : Function.update b i f ∘ i.succAbove = b ∘ i.succAbove := by
    funext j
    simp [Fin.succAbove_ne]
  rw [Function.update_self,he] at h
  rw [h,p.cons_delete,mul_div_mul_left _ _ (pow_ne_zero _ Tract.epsilon_ne_zero)]
  rfl

variable {r : ℕ} {q : PluckerCoordinates F E r} {b : Fin r → E}

/-- The nonzero entries are exactly the labels that can replace the pivot. -/
theorem replacementChart_support_of_bases {M : _root_.Matroid E} (hg : M.E = univ)
    (hs : ∀ A, M.IsBase A ↔ q.IsBase A) (hb : q b ≠ 0) (i : Fin r) :
    Function.support (fun f ↦ replacementChart q b f i) =
      M.fundCocircuit (b i) (range b) := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hB : M.IsBase (range b) := by rwa [hs,isBase_range]
    ext f
    by_cases he : f = b i
    · subst f
      exact iff_of_true (by simp [Function.mem_support,replacementChart_basis q hb])
        (M.mem_fundCocircuit _ _)
    by_cases hf : f ∈ range b
    · obtain ⟨j,rfl⟩ := hf
      have hji : j ≠ i := fun h ↦ he (congrArg b h)
      exact iff_of_false (by simp [Function.mem_support,replacementChart_basis q hb,hji])
        (fun h ↦ (M.fundCocircuit_subset_insert_compl _ _ h |>.resolve_left he).2
          (mem_range_self j))
    have hc : f ∈ M.closure (range b) := by rw [hB.closure_eq,hg]; trivial
    have hn := mul_ne_zero (pow_ne_zero i.val (Tract.epsilon_ne_zero (F := F))) hb
    rw [Function.mem_support,replacementChart_eq_cons,q.cons_delete,div_ne_zero_iff,
      and_iff_left hn,← q.isBase_range,Fin.range_cons,range_delete (q.injective_of_ne_zero hb),
      insert_sdiff_singleton_comm he,← hs,hB.mem_fundCocircuit_iff_mem_fundCircuit,
      hB.indep.mem_fundCircuit_iff hc hf]
    exact ⟨fun h ↦ h.indep,hB.exchange_isBase_of_indep' (mem_range_self i) hf⟩

theorem replacementChart_support [Finite E] (hq : q.Weak) (hb : q b ≠ 0) (i : Fin r) :
    Function.support (fun f ↦ replacementChart q b f i) =
      (q.native hq).fundCocircuit (b i) (range b) :=
  replacementChart_support_of_bases (q.native_ground hq) (q.native_isBase hq) hb i

end Applications.Matroid.PluckerCoordinates
