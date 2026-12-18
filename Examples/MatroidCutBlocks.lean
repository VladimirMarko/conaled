import Applications.Matroid.TrellisBlocks

/-! # A repetition block alongside a single parity check -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidCutBlocks
open Applications.Matroid.TrellisOrder Applications.Matroid.FieldPlucker

abbrev Label := Fin 3 ⊕ Fin 3

def tag : Label → Bool := Sum.elim (fun _ => false) (fun _ => true)

def parts : Bool → List Label
  | false => (List.finRange 3).map Sum.inl
  | true => (List.finRange 3).map Sum.inr

variable (k : Type*) [Field k]

def code : Submodule k (Label → k) where
  carrier := {w | (∀ i j, w (.inl i) = w (.inl j)) ∧ ∑ i, w (.inr i) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,sx⟩ ⟨hy,sy⟩
    exact ⟨fun i j => congrArg₂ (· + ·) (hx i j) (hy i j),
      by simp [Finset.sum_add_distrib,sx,sy]⟩
  smul_mem' := by
    rintro a x ⟨hx,sx⟩
    exact ⟨fun i j => congrArg (a • ·) (hx i j),by simp [← Finset.mul_sum,sx]⟩

theorem mixed : Mixed (code k) tag := by
  intro b
  cases b
  · left
    intro x y hx hy
    apply closure_of_equal
    intro w hw
    cases x <;> cases y <;> simp [tag] at hx hy
    exact hw.1 _ _
  right
  rw [← coordinateMatroid_codeDual]
  intro x y hx hy
  apply closure_of_equal
  intro w hw
  cases x <;> cases y <;> simp [tag] at hx hy
  rename_i i j
  let v : Label → k := Pi.single (.inr j) 1 - Pi.single (.inr i) 1
  have hv : v ∈ code k := by
    constructor
    · simp [v]
    simp [v,Pi.single_apply,Finset.sum_sub_distrib]
  have hz : v ⬝ᵥ w = 0 := hw v hv
  simpa [v,sub_dotProduct,single_dotProduct,sub_eq_zero] using hz

theorem two_blocks (xs : List Label) (hn : xs.Nodup) (ha : ∀ x, x ∈ xs) :
    ∃ bs : List Bool, bs.Nodup ∧ (∀ b, b ∈ bs) ∧ (bs.flatMap parts).Perm xs ∧
      ∀ o, price (code k) o (bs.flatMap parts) ≤ price (code k) o xs := by
  have hd (b) : (parts b).Nodup := by
    cases b
    · exact (List.nodup_finRange 3).map Sum.inl_injective
    exact (List.nodup_finRange 3).map Sum.inr_injective
  have hf (b e) : e ∈ parts b ↔ tag e = b := by
    cases b <;> cases e <;> simp [parts,tag]
  obtain ⟨bs,hb,hm,hp,hle⟩ := group_le _ _ (mixed k) parts hd hf xs hn ha
  refine ⟨bs,hb,fun b => (hm b).mpr ?_,hp,hle⟩
  cases b
  · exact ⟨.inl 0,rfl⟩
  exact ⟨.inr 0,rfl⟩

end Examples.MatroidCutBlocks
