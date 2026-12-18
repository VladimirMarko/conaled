import Applications.Matroid.TrellisCloud

/-! # Recovering the enlarged planes from a cover by two subspaces -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder.Cloud
open SyndromeDecoder Module Submodule Set Planes

variable (r t : ℕ)

/-- An additional direction in B outside A, for positive r. -/
def last : Vec r := Pi.single (Fin.last r) 1 + Pi.single 0 1

theorem last_in : last r ∈ B r := by
  rw [B,LinearMap.mem_ker,last,map_add,parity_single,parity_single]
  exact CharTwo.add_self_eq_zero _

theorem last_out (hr : 0 < r) : last r ∉ A r := by
  have h : A r ≤ LinearMap.ker (LinearMap.proj (R := Bit) (φ := fun _ : Fin (r+1) => Bit)
      (Fin.last r)) := by
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    change axis r x (Fin.last r) = 0
    simp [axis,Pi.basisFun_apply,Ne.symm (Fin.castSucc_ne_last x)]
  have hn : Fin.last r ≠ 0 := fun he => by
    have := congrArg Fin.val he
    simp at this
    omega
  intro hx
  have he : last r (Fin.last r) = 0 := h hx
  simp [last,hn] at he

variable {r t}

theorem generated (hr : 0 < r) {U : Space (r+t)}
    (ha : ∀ i, through t (axis r i) ≤ U) : hull t (A r) ≤ U := by
  rw [hull_eq]
  apply sup_le _ ((extra_le _ _).trans (ha ⟨0,hr⟩))
  rw [base,A,Submodule.map_span]
  apply span_le.mpr
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact ha i (section_mem _ _)

theorem generates_all (hr : 0 < r) {U : Space (r+t)}
    (ha : ∀ i, through t (axis r i) ≤ U) (hb : through t (last r) ≤ U) : U = ⊤ := by
  by_contra hu
  have he := plane_maximal (show finrank Bit (hull t (A r)) = r+t by rw [rank_hull,rank_A])
    hu (generated hr ha)
  have hm : sectionMap r t (last r) ∈ U := hb (section_mem _ _)
  rw [he] at hm
  exact last_out r hr (by
    change proj r t (sectionMap r t (last r)) ∈ A r at hm
    rwa [project] at hm)

variable {E : Type*} {v : E → Vec (r+t)}

/-- Covering the labels by two subspaces puts each listed space entirely
in one of them. A full punctured space suffices, but is not required. -/
def Forces (v : E → Vec (r+t)) (X : Space (r+t)) :=
  ∀ U W : Space (r+t), range v ⊆ (U : Set _) ∪ W → X ≤ U ∨ X ≤ W

structure LocalCover (r t : ℕ) (v : E → Vec (r+t)) : Prop where
  a : Forces v (base t (A r))
  b : Forces v (base t (B r))
  axes : ∀ i, Forces v (through t (axis r i))
  endAxis : Forces v (through t (last r))

private theorem both_extra (hr : 0 < r) (h : LocalCover r t v)
    {U W : Space (r+t)} (hw : W ≠ ⊤)
    (hc : range v ⊆ (U : Set _) ∪ W) : extra r t ≤ U := by
  by_contra he
  have hh (x : Vec r) (hf : Forces v (through t x)) : through t x ≤ W :=
    (hf U W hc).resolve_left (fun hu => he ((extra_le t _).trans hu))
  exact hw (generates_all hr (fun i => hh _ (h.axes i)) (hh _ h.endAxis))

theorem LocalCover.rigid (hr : 0 < r) (h : LocalCover r t v) :
    RigidCover v (hull t (A r)) (hull t (B r)) := by
  have hs : hull t (A r) ⊔ hull t (B r) = ⊤ := by rw [← hull_sup,full _ hr,hull_top]
  have ha : finrank Bit (hull t (A r)) = r+t := by rw [rank_hull,rank_A]
  have hb : finrank Bit (hull t (B r)) = r+t := by rw [rank_hull,rank_B]
  refine ⟨ha,hb,hs,?_,?_⟩
  · have hx : range v ⊆ (span Bit (range v) : Set _) ∪ span Bit (range v) :=
      fun _ hz => Or.inl (subset_span hz)
    exact generates_all hr (fun i => (h.axes i _ _ hx).elim id id) ((h.endAxis _ _ hx).elim id id)
  intro U W hu hw hc
  have hU := both_extra hr h hw hc
  have hW := both_extra hr h hu (show range v ⊆ (W : Set _) ∪ U by rwa [union_comm])
  have pick (X : Space r) (hx : Forces v (base t X)) : hull t X ≤ U ∨ hull t X ≤ W := by
    rw [hull_eq]
    exact (hx U W hc).imp (fun h => sup_le h hU) (fun h => sup_le h hW)
  rcases pick _ h.a with a|a <;> rcases pick _ h.b with b|b
  · exact (hu (top_unique (hs ▸ sup_le a b))).elim
  · exact Or.inl ⟨plane_maximal ha hu a,plane_maximal hb hw b⟩
  · exact Or.inr ⟨plane_maximal hb hu b,plane_maximal ha hw a⟩
  exact (hw (top_unique (hs ▸ sup_le a b))).elim

end Applications.Matroid.TrellisOrder.Cloud
