import Applications.Matroid.SignatureRescaling

/-! # Transport on primitive modular circuit families -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.ModularCircuits
open Coefficients PluckerCoordinates Set Function
variable {F G H E D L : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]
  [CommGroupWithZero H] [NullRelation H] [Tract H]
  [Fintype E] [Fintype D] [Fintype L] {r s m : ℕ}

theorem rank_le_card (S : ModularCircuits F E r) : r ≤ Fintype.card E := by
  obtain ⟨B,hb⟩ := S.toWeak.matroid.exists_isBase
  rw [← S.toWeak.rank,← hb.encard_eq_eRank,← ncard_def]
  simpa using ncard_le_ncard (subset_univ B)

private def ordering (h : r ≤ Fintype.card E) : (Fin r ⊕ Fin (Fintype.card E - r)) ≃ E :=
  Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le h])

/-- No ordering, corank or rank bound is needed as input. Both sides
are empty in excessive rank. -/
def projective : WeakCoefficientMatroid F E r ≃ ModularCircuits F E r where
  toFun P := weak (ordering P.rank_le_card) P
  invFun S := (weak (ordering S.rank_le_card)).symm S
  left_inv P := Equiv.symm_apply_apply (weak (ordering P.rank_le_card)) P
  right_inv S := Equiv.apply_symm_apply (weak (ordering S.rank_le_card)) S

theorem projective_eq (a : (Fin r ⊕ Fin s) ≃ E) : projective (F := F) = weak a := by
  have hs : s = Fintype.card E - r := by
    have h := Fintype.card_congr a
    simp only [Fintype.card_sum,Fintype.card_fin] at h
    omega
  subst s
  apply Equiv.ext
  intro P
  unfold projective weak WeakCircuits.weak
  simp only [Equiv.coe_fn_mk,WeakSignatures.weak_change (ordering P.rank_le_card) a]

theorem projective_circuits (a : (Fin r ⊕ Fin s) ≃ E) (p : PluckerCoordinates F E r) (hp : p.Weak) :
    (projective (WeakCoefficientMatroid.mk p hp)).circuits = p.circuitVectors a := by
  rw [projective_eq a,weak_circuits]

variable (S : ModularCircuits F E r) (g : Hom F G) (t : E → Fˣ) (e : E ≃ D)

def map (g : Hom F G) (S : ModularCircuits F E r) : ModularCircuits G E r :=
  projective (WeakCoefficientMatroid.map g (projective.symm S))

def relabel (e : E ≃ D) (S : ModularCircuits F E r) : ModularCircuits F D r :=
  projective (WeakCoefficientMatroid.relabel e (projective.symm S))

def rescale (t : E → Fˣ) (S : ModularCircuits F E r) : ModularCircuits F E r :=
  projective (t • projective.symm S)

/-- Reduce an assertion on primitive circuits to their values on weak coordinates. -/
@[elab_as_elim] theorem inductionOn {motive : ModularCircuits F E r → Prop}
    (S : ModularCircuits F E r)
    (caseMk : ∀ (p : PluckerCoordinates F E r) (hp : p.Weak),
      motive (projective (WeakCoefficientMatroid.mk p hp))) : motive S := by
  obtain ⟨P,rfl⟩ := projective.surjective S
  induction P using Quotient.inductionOn with
  | _ p => exact caseMk p.val p.property

theorem native (P : WeakCoefficientMatroid F E r) :
    (projective P).toWeak.matroid = P.native := by
  let a := ordering P.rank_le_card
  have h : (projective P).toWeak = WeakCircuits.weak a P := by
    rw [projective_eq a]
    exact forget.symm_apply_apply _
  rw [h]
  induction P using Quotient.inductionOn with
  | _ p => rfl

theorem map_projective (P : WeakCoefficientMatroid F E r) :
    (projective P).map g = projective (WeakCoefficientMatroid.map g P) := by
  rw [map,Equiv.symm_apply_apply]

theorem relabel_projective (P : WeakCoefficientMatroid F E r) :
    (projective P).relabel e = projective (WeakCoefficientMatroid.relabel e P) := by
  rw [relabel,Equiv.symm_apply_apply]

theorem rescale_projective (P : WeakCoefficientMatroid F E r) :
    (projective P).rescale t = projective (t • P) := by
  rw [rescale,Equiv.symm_apply_apply]

theorem mem_map (z : E → G) :
    z ∈ (S.map g).circuits ↔ ∃ x ∈ S.circuits, ∃ a : Gˣ, z = fun i => a.val * g (x i) := by
  induction S using inductionOn with
  | caseMk p hp =>
    let a := ordering p.rank_le_card
    rw [map_projective,WeakCoefficientMatroid.map_mk,projective_circuits a,
      projective_circuits a,circuitVectors_map]

theorem mem_relabel (z : D → F) :
    z ∈ (S.relabel e).circuits ↔ z ∘ e ∈ S.circuits := by
  induction S using inductionOn with
  | caseMk p hp =>
    let a := ordering p.rank_le_card
    rw [relabel_projective,WeakCoefficientMatroid.relabel_mk,projective_circuits (a.trans e),
      projective_circuits a,circuitVectors_relabel]

theorem circuits_rescale : (S.rescale t).circuits = diagonal t⁻¹ '' S.circuits := by
  induction S using inductionOn with
  | caseMk p hp =>
    let a := ordering p.rank_le_card
    rw [rescale_projective,WeakCoefficientMatroid.smul_mk,projective_circuits a,
      projective_circuits a,circuitVectors_rescale t p a hp]

@[simp] theorem map_id : S.map (Hom.id F) = S := by
  simp [map]

theorem map_comp (h : Hom G H) : S.map (h.comp g) = (S.map g).map h := by
  simp [map,WeakCoefficientMatroid.map_comp]

@[simp] theorem relabel_refl : S.relabel (Equiv.refl E) = S := by
  ext z
  exact S.mem_relabel _ _

theorem relabel_trans (d : D ≃ L) : (S.relabel e).relabel d = S.relabel (e.trans d) := by
  ext z
  rw [mem_relabel,mem_relabel,mem_relabel]
  rfl

theorem map_relabel : (S.relabel e).map g = (S.map g).relabel e := by
  ext z
  rw [mem_relabel,mem_map,mem_map]
  constructor
  · rintro ⟨x,hx,a,rfl⟩
    exact ⟨_,(S.mem_relabel e x).mp hx,a,rfl⟩
  rintro ⟨x,hx,a,he⟩
  refine ⟨x ∘ e.symm,(S.mem_relabel e _).mpr (by simpa [comp_assoc]),a,?_⟩
  funext i
  simpa using congrFun he (e.symm i)

@[simp] theorem rescale_one : S.rescale 1 = S := by simp [rescale]

theorem rescale_mul (u : E → Fˣ) : S.rescale (t * u) = (S.rescale u).rescale t := by
  simp [rescale,mul_smul]

theorem map_rescale : (S.rescale t).map g =
    (S.map g).rescale (fun i => Units.map g.toMonoidWithZeroHom.toMonoidHom (t i)) := by
  simp [rescale,map,WeakCoefficientMatroid.map_smul]

theorem relabel_rescale : (S.rescale t).relabel e = (S.relabel e).rescale (t ∘ e.symm) := by
  simp [rescale,relabel,WeakCoefficientMatroid.relabel_smul]

theorem modular_map (h : ModularElimination S.circuits m) :
    ModularElimination (S.map g).circuits m := by
  induction S using inductionOn with
  | caseMk p hp =>
    let a := ordering p.rank_le_card
    rw [map_projective,WeakCoefficientMatroid.map_mk,projective_circuits a]
    rw [projective_circuits a] at h
    exact PluckerCoordinates.modular_map hp a g h

theorem modular_rescale_iff :
    ModularElimination (S.rescale t).circuits m ↔ ModularElimination S.circuits m := by
  induction S using inductionOn with
  | caseMk p hp =>
    let a := ordering p.rank_le_card
    rw [rescale_projective,WeakCoefficientMatroid.smul_mk,projective_circuits a,
      projective_circuits a]
    exact PluckerCoordinates.modular_rescale_iff t hp a

theorem modular_relabel (h : ModularElimination S.circuits m) :
    ModularElimination (S.relabel e).circuits m := by
  induction S using inductionOn with
  | caseMk p hp =>
    let a := ordering p.rank_le_card
    rw [relabel_projective,WeakCoefficientMatroid.relabel_mk,projective_circuits (a.trans e),
      modular_iff_bounded (hp.relabel e)]
    rw [projective_circuits a,modular_iff_bounded hp a] at h
    exact h.relabel e

theorem modular_relabel_iff :
    ModularElimination (S.relabel e).circuits m ↔ ModularElimination S.circuits m := by
  refine ⟨fun h => ?_,S.modular_relabel e⟩
  simpa [relabel_trans] using (S.relabel e).modular_relabel e.symm h

end Applications.Matroid.ModularCircuits
