import Applications.Matroid.TractMinors
import Applications.Matroid.Sign

/-! # Parallel signs, a loop and the last label -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidTractMinors
open Applications.Matroid PluckerCoordinates Coefficients StrongCoefficientMatroid

def signs (s : SignType) : Fin 3 → SignType := ![1,s,0]

def point (s : SignType) : StrongCoefficientMatroid SignType (Fin 3) 1 :=
  mk _ (rankOne_strong (signs s) ⟨0,one_ne_zero⟩)

theorem loop (s : SignType) : (point s).native.IsLoop 2 :=
  (rankOne_native_isLoop (signs s) ⟨0,one_ne_zero⟩ 2).mpr rfl

/-- Exactly the two parallel nonloops can be bases by themselves. -/
theorem bases (s : SignType) (hs : s ≠ 0) (B : Set (Fin 3)) :
    (point s).native.IsBase B ↔ B = {0} ∨ B = {1} := by
  rw [point,native_mk,PluckerCoordinates.native_isBase,rankOne_isBase]
  simp [Fin.exists_fin_succ,signs,hs]

theorem first (s : SignType) : (point s).native.IsNonloop 0 := by
  rw [← _root_.Matroid.not_isLoop_iff (by simp)]
  exact fun h ↦ one_ne_zero ((rankOne_native_isLoop (signs s) ⟨0,one_ne_zero⟩ 0).mp h)

theorem not_coloop (s : SignType) (hs : s ≠ 0) : ¬ (point s).native.IsColoop 0 :=
  fun h ↦ (show (0 : Fin 3) ∉ ({1} : Set (Fin 3)) by decide)
    (h.mem_of_isBase ((bases s hs _).mpr (.inr rfl)))

def pair (s : SignType) := (point s).contractLoop 2 (loop s)

theorem same_support : (pair 1).native = (pair (-1)).native := by
  have h : (point 1).native = (point (-1)).native := by
    apply _root_.Matroid.ext_isBase (by simp)
    intro B _
    rw [bases _ one_ne_zero,bases _ (by decide)]
  rw [pair,pair,native_contractLoop,native_contractLoop,h]

theorem different_sign : pair 1 ≠ pair (-1) := by
  intro h
  simp only [pair,contractLoop,point,delete_mk,mk_eq_mk] at h
  obtain ⟨u,hu⟩ := h
  have e (x : remaining (2 : Fin 3)) :=
    congrArg (fun p : PluckerCoordinates SignType (remaining (2 : Fin 3)) 1 ↦ p ![x]) hu
  have h₀ := e ⟨0,show (0 : Fin 3) ≠ 2 by decide⟩
  have h₁ := e ⟨1,show (1 : Fin 3) ≠ 2 by decide⟩
  simp [rankOne,signs] at h₀ h₁
  rw [← h₀] at h₁
  exact absurd h₁ (by decide)

theorem lower_rank : (point 1).contract 0 (first 1) = (point (-1)).contract 0 (first (-1)) := by
  simp only [point,contract_mk]
  rfl

theorem keep_rank :
    ((point 1).delete 0 (not_coloop 1 one_ne_zero)).native =
      onRemaining 0 ((point 1).native.delete {0}) :=
  native_delete _ _

/-- In the dual example, contraction of the coloop keeps the sign
distinction at rank one. -/
def dualPair (s : SignType) :=
  ((point s).dualAt (s := 2) (by decide)).contract 2 (by
    rw [native_dualAt,← _root_.Matroid.not_isLoop_iff (by simp),
      _root_.Matroid.dual_isLoop_iff_isColoop]
    exact (loop s).not_isColoop)

theorem pair_duality (s : SignType) : (pair s).dualAt (s := 1) (by decide) = dualPair s :=
  (point s).dual_delete (loop s).not_isColoop (by decide)

theorem contraction_sign : dualPair 1 ≠ dualPair (-1) := by
  rw [← pair_duality,← pair_duality]
  intro h
  apply different_sign
  have hd := congrArg (fun p : StrongCoefficientMatroid SignType (remaining (2 : Fin 3)) 1 ↦
    p.dualAt (s := 1) (by decide)) h
  simpa only [dualAt_twice] using hd

def last : StrongCoefficientMatroid SignType (Fin 1) 1 :=
  mk _ (rankOne_strong (fun _ : Fin 1 ↦ (1 : SignType)) ⟨0,one_ne_zero⟩)

theorem coloop : last.native.IsColoop 0 := by
  rw [_root_.Matroid.isColoop_iff_forall_mem_isBase]
  intro B hb
  rw [last,native_mk,PluckerCoordinates.native_isBase,rankOne_isBase] at hb
  obtain ⟨b,_,rfl⟩ := hb
  exact Set.mem_singleton_iff.mpr (Subsingleton.elim _ b)

theorem last_empty : IsEmpty (remaining (0 : Fin 1)) :=
  ⟨fun i ↦ i.property (Subsingleton.elim _ _)⟩

theorem dual_loop : (last.dualAt (s := 0) (by decide)).native.IsLoop 0 := by
  rw [native_dualAt,_root_.Matroid.dual_isLoop_iff_isColoop]
  exact coloop

/-- On the empty ground the two rank-zero points agree after duality. -/
theorem last_duality :
    (last.deleteColoop 0 coloop).dualAt (s := 0) (by decide) =
      (last.dualAt (s := 0) (by decide)).contractLoop 0 dual_loop :=
  last.dual_contract coloop.isNonloop (by decide)

end Examples.MatroidTractMinors
