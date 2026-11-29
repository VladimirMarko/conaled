import SquareKit.Lawvere.Quotients
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases

/-! Native subgroup and normal-subgroup specializations of the general correspondence theorems. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.Lawvere.Groups
open Operations CategoryTheory
universe w

/-- Group words supply all operations, with substitution given by the free-group universal property. -/
def operations : Operations where
  Op n := FreeGroup (Fin n)
  var := FreeGroup.of
  subst t σ := FreeGroup.lift σ t
  var_subst _ _ := FreeGroup.lift_apply_of
  subst_var := FreeGroup.lift_of_apply
  subst_assoc _ σ τ :=
    FreeGroup.lift_unique ((FreeGroup.lift τ).comp (FreeGroup.lift σ)) (by simp)

abbrev algebra (G : Type w) [Group G] : operations.Algebra where
  Carrier := G
  act t x := FreeGroup.lift x t
  var_act _ _ := FreeGroup.lift_apply_of
  subst_act _ σ x :=
    FreeGroup.lift_unique ((FreeGroup.lift x).comp (FreeGroup.lift σ))
      (fun i => congrArg (FreeGroup.lift x) (FreeGroup.lift_apply_of (x := i)))

def action (G : Type w) [Group G] : Action operations G := (algebra G).action

variable {G H : Type w} [Group G] [Group H]

def ofSubgroup (H : Subgroup G) : (action G).Subalgebra :=
  Action.Subalgebra.ofClosed H (fun _ _ hx =>
    FreeGroup.range_lift_le (fun _ ⟨i, hi⟩ => hi ▸ hx i) ⟨_, rfl⟩)

def toSubgroup (S : (action G).Subalgebra) : Subgroup G where
  carrier := S
  one_mem' := by
    change (1 : G) ∈ S
    have h := Action.Subalgebra.constant_mem S (1 : FreeGroup (Fin 0))
    change FreeGroup.lift (Fin.elim0 : Fin 0 → G) 1 ∈ S at h
    simpa only [map_one] using h
  inv_mem' {x} hx := by
    change x⁻¹ ∈ S
    have h := Action.Subalgebra.act_mem S ((FreeGroup.of (0 : Fin 1))⁻¹ : FreeGroup (Fin 1))
      (fun _ => x) (fun _ => hx)
    change FreeGroup.lift (fun _ : Fin 1 => x) (FreeGroup.of 0)⁻¹ ∈ S at h
    simpa only [map_inv, FreeGroup.lift_apply_of] using h
  mul_mem' {x y} hx hy := by
    change x * y ∈ S
    have h := Action.Subalgebra.act_mem S (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1)
      ![x, y] (by intro i; fin_cases i <;> assumption)
    change FreeGroup.lift ![x, y] (FreeGroup.of 0 * FreeGroup.of 1) ∈ S at h
    simpa only [map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h

def subalgebraEquivSubgroup (G : Type w) [Group G] :
    (action G).Subalgebra ≃o Subgroup G where
  toFun := toSubgroup
  invFun := ofSubgroup
  left_inv _ := SetLike.ext (fun _ => Iff.rfl)
  right_inv _ := SetLike.ext (fun _ => Iff.rfl)
  map_rel_iff' := Iff.rfl

def ofCon (c : Con G) : Algebra.Congruence (algebra G) where
  toSetoid := c.toSetoid
  compatible t x y h := by
    change c (FreeGroup.lift x t) (FreeGroup.lift y t)
    induction t using FreeGroup.induction_on with
    | one => simpa only [map_one] using c.refl 1
    | of i =>
      rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      exact h i
    | inv_of i hi => simpa only [map_inv] using c.inv hi
    | mul a b ha hb => simpa only [map_mul] using c.mul ha hb

def toCon (c : Algebra.Congruence (algebra G)) : Con G where
  toSetoid := c.toSetoid
  mul' {a b x y} h h' := by
    have hc := c.compatible (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1)
      ![a, x] ![b, y] (by intro i; fin_cases i <;> assumption)
    change c.r (FreeGroup.lift ![a, x] (FreeGroup.of 0 * FreeGroup.of 1))
      (FreeGroup.lift ![b, y] (FreeGroup.of 0 * FreeGroup.of 1)) at hc
    simpa only [map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hc

def congruenceEquivCon (G : Type w) [Group G] : Algebra.Congruence (algebra G) ≃o Con G where
  toFun := toCon
  invFun := ofCon
  left_inv _ := Algebra.Congruence.toSetoid_injective rfl
  right_inv _ := Con.toSetoid_injective rfl
  map_rel_iff' := Iff.rfl

def congruenceEquivNormalSubgroup (G : Type w) [Group G] :
    Algebra.Congruence (algebra G) ≃o {N : Subgroup G // N.Normal} :=
  (congruenceEquivCon G).trans Subgroup.orderIsoCon.symm

def hom (f : G →* H) : algebra G ⟶ algebra H where
  toFun := f
  map_act _ x := FreeGroup.lift_unique (f.comp (FreeGroup.lift x))
    (fun i => congrArg f (FreeGroup.lift_apply_of (x := i)))

/-- This comparison uses the general quotient lift. -/
def quotientToNative (c : Con G) : (ofCon c).quotient ⟶ algebra c.Quotient :=
  (ofCon c).lift (hom c.mk') (fun _ _ h => c.eq.mpr h)

@[simp] theorem quotientToNative_mk (c : Con G) (x : G) :
    (quotientToNative c).toFun ((ofCon c).mkHom.toFun x) = c.mk' x := rfl

theorem quotientToNative_apply (c : Con G) (x : Quotient c.toSetoid) :
    (quotientToNative c).toFun x = (show c.Quotient from x) :=
  Quotient.inductionOn x (fun _ => rfl)

noncomputable def quotientIso (c : Con G) : (ofCon c).quotient ≅ algebra c.Quotient :=
  (quotientToNative c).isoOfBijective
    ⟨fun x y h => by simpa only [quotientToNative_apply] using h,
      fun y => ⟨y, quotientToNative_apply c y⟩⟩

@[simp] theorem quotientIso_mk (c : Con G) (x : G) :
    (quotientIso c).hom.toFun ((ofCon c).mkHom.toFun x) = c.mk' x := rfl

theorem native_quotient_evaluation (c : Con G) {n} (t : operations.Op n) (x : Fin n → G) :
    (quotientIso c).hom.toFun
      ((ofCon c).quotient.act t (fun i => (ofCon c).mkHom.toFun (x i))) =
      c.mk' ((action G).act t x) := by
  rw [Algebra.Congruence.quotient_act_mk, quotientIso_mk]
  rfl

/-- For groups, saturation means containing the congruence class of the identity. -/
theorem saturated_iff (c : Con G) (H : Subgroup G) :
    (ofCon c).Saturated (ofSubgroup H) ↔ c.subgroup ≤ H := by
  constructor
  · intro hs x hx
    exact hs (c.symm hx) H.one_mem
  · intro hN x y hxy hx
    have hclass : c (x⁻¹ * y) 1 := by
      simpa only [inv_mul_cancel] using c.mul (c.refl x⁻¹) (c.symm hxy)
    have hy := H.mul_mem hx (hN hclass)
    change y ∈ H
    simpa only [mul_inv_cancel_left] using hy

def saturatedSubgroupOrderIso (c : Con G) :
    (ofCon c).SaturatedSubalgebra ≃o Set.Ici c.subgroup where
  toFun S := ⟨toSubgroup S.val, (saturated_iff c _).1 S.property⟩
  invFun H := ⟨ofSubgroup H.val, (saturated_iff c _).2 H.property⟩
  left_inv _ := Subtype.ext (SetLike.ext (fun _ => Iff.rfl))
  right_inv _ := Subtype.ext (SetLike.ext (fun _ => Iff.rfl))
  map_rel_iff' := Iff.rfl

/-- The subgroup correspondence, obtained from the general saturated-subalgebra theorem. -/
noncomputable def subgroupCorrespondence (c : Con G) :
    Subgroup c.Quotient ≃o Set.Ici c.subgroup :=
  (subalgebraEquivSubgroup c.Quotient).symm |>.trans
    (Algebra.Subalgebra.orderIso (quotientIso c).symm) |>.trans
    (Algebra.Congruence.subalgebraCorrespondence (ofCon c)) |>.trans
    (saturatedSubgroupOrderIso c)

@[simp] theorem mem_subgroupCorrespondence (c : Con G) (H : Subgroup c.Quotient) (x : G) :
    x ∈ (subgroupCorrespondence c H).val ↔ c.mk' x ∈ H := Iff.rfl

/-- Agreement with Mathlib's familiar quotient-group lattice theorem. -/
theorem subgroupCorrespondence_eq_native (N : Subgroup G) [N.Normal] (H : Subgroup (G ⧸ N)) :
    (subgroupCorrespondence (QuotientGroup.con N) H).val =
      (QuotientGroup.comapMk'OrderIso N H).val :=
  SetLike.ext (fun _ => Iff.rfl)

def congruenceIntervalIso (c : Con G) : Set.Ici (ofCon c) ≃o Set.Ici c where
  toFun d := ⟨toCon d.val, d.property⟩
  invFun d := ⟨ofCon d.val, d.property⟩
  left_inv _ := Subtype.ext (Algebra.Congruence.toSetoid_injective rfl)
  right_inv _ := Subtype.ext (Con.toSetoid_injective rfl)
  map_rel_iff' := Iff.rfl

/-- Native congruence correspondence through the general congruence interval theorem. -/
noncomputable def congruenceCorrespondence (c : Con G) : Con c.Quotient ≃o Set.Ici c :=
  (congruenceEquivCon c.Quotient).symm |>.trans
    (Algebra.Congruence.orderIso (quotientIso c).symm) |>.trans
    (Algebra.Congruence.congruenceCorrespondence (ofCon c)) |>.trans
    (congruenceIntervalIso c)

theorem congruenceCorrespondence_eq_native (c : Con G) :
    congruenceCorrespondence c = (Con.correspondence (c := c)).symm := by
  apply DFunLike.ext
  intro d
  apply Subtype.ext
  exact Con.ext (fun _ _ => Iff.rfl)

def normalIntervalIso (c : Con G) :
    Set.Ici c ≃o {N : Subgroup G // N.Normal ∧ c.subgroup ≤ N} where
  toFun d := ⟨d.val.subgroup, inferInstance, fun _ hx => d.property hx⟩
  invFun N := ⟨Subgroup.orderIsoCon ⟨N.val, N.property.1⟩,
    (Subgroup.orderIsoCon.symm.le_iff_le).1 (by
      rw [OrderIso.symm_apply_apply]
      exact N.property.2)⟩
  left_inv d := Subtype.ext (Subgroup.orderIsoCon.apply_symm_apply d.val)
  right_inv N := Subtype.ext
    (congrArg (fun K : {N : Subgroup G // N.Normal} => K.val)
      (Subgroup.orderIsoCon.symm_apply_apply ⟨N.val, N.property.1⟩))
  map_rel_iff' := by
    intro d e
    exact Subgroup.orderIsoCon.symm.le_iff_le

/-- The second group specialization classifies normal subgroups above the kernel. -/
noncomputable def normalSubgroupCorrespondence (c : Con G) :
    {H : Subgroup c.Quotient // H.Normal} ≃o
      {N : Subgroup G // N.Normal ∧ c.subgroup ≤ N} :=
  Subgroup.orderIsoCon.trans ((congruenceCorrespondence c).trans (normalIntervalIso c))

theorem normalSubgroupCorrespondence_coe (c : Con G) (H : Subgroup c.Quotient) [H.Normal] :
    (normalSubgroupCorrespondence c ⟨H, inferInstance⟩).val = H.comap c.mk' := by
  apply SetLike.ext
  intro x
  change (QuotientGroup.con H) (c.mk' x) (c.mk' 1) ↔ c.mk' x ∈ H
  rw [map_one, ← Con.mem_subgroup_iff, Con.subgroup_quotientGroupCon]

/-- The normal-subgroup interval on the native quotient carrier and group instance. -/
noncomputable def normalQuotientCorrespondence (N : Subgroup G) [N.Normal] :
    {H : Subgroup (G ⧸ N) // H.Normal} ≃o
      {K : Subgroup G // K.Normal ∧ N ≤ K} :=
  (normalSubgroupCorrespondence (QuotientGroup.con N)).trans
    { toFun K := ⟨K.val, K.property.1, by
        simpa only [Con.subgroup_quotientGroupCon] using K.property.2⟩
      invFun K := ⟨K.val, K.property.1, by
        simpa only [Con.subgroup_quotientGroupCon] using K.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }

theorem normalQuotientCorrespondence_coe (N : Subgroup G) [N.Normal]
    (H : Subgroup (G ⧸ N)) [H.Normal] :
    (normalQuotientCorrespondence N ⟨H, inferInstance⟩).val =
      H.comap (QuotientGroup.mk' N) :=
  normalSubgroupCorrespondence_coe (QuotientGroup.con N) H

end SquareKit.Lawvere.Groups
