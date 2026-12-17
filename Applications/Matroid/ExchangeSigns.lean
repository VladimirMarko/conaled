import Applications.Matroid.SignatureRatios

/-! # Permutation signs for ordered basis exchanges -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Function Set Equiv Coefficients

/-- One tuple per basis. Values on nonbases are immaterial. -/
structure BasisListing {E : Type*} (M : _root_.Matroid E) (r : ℕ) where
  tuple : Set E → Fin r → E
  injective : ∀ {A}, M.IsBase A → Injective (tuple A)
  image : ∀ {A}, M.IsBase A → range (tuple A) = A

namespace BasisListing
variable {E : Type*} {M : _root_.Matroid E} {r : ℕ} {A B C D : Set E}
  {x y z t : E} (L : BasisListing M r)

theorem exists_listing (M : _root_.Matroid E) [M.Finite] :
    Nonempty (BasisListing M M.eRank.toNat) := by
  classical
  obtain ⟨R,hR⟩ := M.exists_isBase
  have ex (A : Set E) : ∃ b : Fin M.eRank.toNat → E, M.IsBase A →
      Injective b ∧ range b = A := by
    by_cases ha : M.IsBase A
    · obtain ⟨b,hb⟩ := KrasnerRecovery.base_tuple M ha
      exact ⟨b,fun _ => hb⟩
    exact ⟨(KrasnerRecovery.base_tuple M hR).choose,fun h => (ha h).elim⟩
  choose b hb using ex
  exact ⟨b,fun h => (hb _ h).1,fun h => (hb _ h).2⟩

/-- Reindex any injective presentation of the same basis. -/
theorem reindex (ha : M.IsBase A) {v : Fin r → E} (hv : Injective v) (h : range v = A) :
    ∃ σ : Perm (Fin r), L.tuple A ∘ σ = v := by
  refine ⟨((ofInjective v hv).trans (Set.equivOfEq (h.trans (L.image ha).symm))).trans
    (ofInjective _ (L.injective ha)).symm,?_⟩
  funext i
  exact apply_ofInjective_symm (L.injective ha) _

theorem mem (ha : M.IsBase A) (i : Fin r) : L.tuple A i ∈ A :=
  (L.image ha).subset (mem_range_self i)

theorem perm_eq (ha : M.IsBase A) {σ τ : Perm (Fin r)}
    (h : ∀ i, L.tuple A (σ i) = L.tuple A (τ i)) : σ = τ :=
  Equiv.ext fun i => L.injective ha (h i)

open Classical in
theorem exchange_perm (e : Exchange M A B x y) :
    ∃ σ : Perm (Fin r), L.tuple B ∘ σ = swap x y ∘ L.tuple A := by
  apply L.reindex e.target ((swap x y).injective.comp (L.injective e.source))
  rw [Set.range_comp, L.image e.source, e.eq]
  ext i
  rw [mem_image_equiv, symm_swap, swap_apply_def]
  have := e.out
  have := e.fresh
  grind

def perm (e : Exchange M A B x y) := (L.exchange_perm e).choose

open Classical in
theorem perm_apply (e : Exchange M A B x y) (i : Fin r) :
    L.tuple B (L.perm e i) = swap x y (L.tuple A i) :=
  congrFun (L.exchange_perm e).choose_spec i

variable (F : Type*) [CommGroupWithZero F] [NullRelation F] [Tract F]

def sign (e : Exchange M A B x y) : F := InitialTract.signMap (Perm.sign (L.perm e))

theorem sign_ne_zero (e : Exchange M A B x y) : L.sign F e ≠ 0 :=
  (Group.isUnit _ |>.map InitialTract.signMap).ne_zero

theorem sign_reverse (e : Exchange M A B x y) :
    L.sign F e * L.sign F e.reverse = 1 := by
  classical
  have h : L.perm e.reverse * L.perm e = 1 := by
    apply L.perm_eq e.source
    intro i
    rw [Perm.mul_apply, L.perm_apply, L.perm_apply, swap_comm y x, swap_apply_self]
    rfl
  rw [mul_comm, sign, sign, ← map_mul, ← Perm.sign_mul, h, map_one, map_one]

/-- With a common tail, both paths replace the same slot. -/
theorem sign_tail (e : Exchange M A B x y) (f : Exchange M B C y t)
    (g : Exchange M A C x t) : L.sign F e * L.sign F f = L.sign F g := by
  classical
  have h : L.perm f * L.perm e = L.perm g := by
    apply L.perm_eq g.target
    intro i
    rw [Perm.mul_apply, L.perm_apply, L.perm_apply, L.perm_apply]
    have := L.mem e.source i
    have := e.fresh
    have := g.fresh
    simp only [swap_apply_def]
    grind
  rw [mul_comm, sign, sign, ← map_mul, ← Perm.sign_mul, h, sign]

/-- With a common union the two paths differ by transposing the two
original basis elements. This cancels the extra circuit sign. -/
theorem sign_union (e : Exchange M A B x y) (f : Exchange M B C z x)
    (g : Exchange M A C z y) :
    L.sign F e * L.sign F f = L.sign F g * Tract.epsilon := by
  classical
  obtain ⟨i,rfl⟩ := (L.image e.source).symm.subset e.out
  obtain ⟨j,rfl⟩ := (L.image g.source).symm.subset g.out
  have hne : i ≠ j := fun h => f.ne (congrArg _ h.symm)
  have h : L.perm f * L.perm e = L.perm g * swap i j := by
    apply L.perm_eq g.target
    intro k
    rw [Perm.mul_apply, Perm.mul_apply, L.perm_apply, L.perm_apply, L.perm_apply,
      ← (L.injective e.source).swap_apply]
    have := e.ne
    have := g.ne
    have := f.ne
    simp only [swap_apply_def]
    grind
  rw [mul_comm, sign, sign, ← map_mul, ← Perm.sign_mul, h, Perm.sign_mul,
    Perm.sign_swap hne, map_mul, show InitialTract.signMap (F := F) (-1) = Tract.epsilon from InitialTract.evaluateMonoid_epsilon, sign]

/-- Independent replacements at distinct slots commute. -/
theorem sign_square (e : Exchange M A B x y) (f : Exchange M B C z t)
    (g : Exchange M A D z t) (k : Exchange M D C x y) :
    L.sign F e * L.sign F f = L.sign F g * L.sign F k := by
  classical
  have h : L.perm f * L.perm e = L.perm k * L.perm g := by
    apply L.perm_eq f.target
    intro i
    simp only [Perm.mul_apply, L.perm_apply]
    have := e.out
    have := e.fresh
    have := e.reverse.out
    have := e.reverse.fresh
    have := f.out
    have := f.fresh
    have := g.out
    have := g.fresh
    simp only [swap_apply_def]
    grind
  unfold sign
  rw [mul_comm, ← map_mul, ← Perm.sign_mul, h, Perm.sign_mul, map_mul, mul_comm]

/-- Changing both listings conjugates the position permutation by the
two reindexings. -/
theorem change (L' : BasisListing M r) (e : Exchange M A B x y)
    {σ τ : Perm (Fin r)} (ha : L.tuple A ∘ σ = L'.tuple A)
    (hb : L.tuple B ∘ τ = L'.tuple B) :
    InitialTract.signMap (Perm.sign τ) * L'.sign F e =
      L.sign F e * InitialTract.signMap (Perm.sign σ) := by
  classical
  have h : τ * L'.perm e = L.perm e * σ := by
    apply L.perm_eq e.target
    intro i
    rw [Perm.mul_apply, Perm.mul_apply, L.perm_apply]
    change (L.tuple B ∘ τ) _ = Equiv.swap _ _ ((L.tuple A ∘ σ) _)
    rw [ha,hb,L'.perm_apply]
  unfold sign
  rw [← map_mul, ← Perm.sign_mul, h, Perm.sign_mul, map_mul]

end BasisListing
end Applications.Matroid
