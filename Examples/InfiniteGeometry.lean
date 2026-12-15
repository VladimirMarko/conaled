import Examples.FinitaryGeometry

/-! # A complete atomistic upper-semimodular lattice with no matroid realization -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.InfiniteGeometry
open Set Applications.Matroid

open scoped Classical in
/-- Any infinite subset generates the entire ground. -/
noncomputable def close (X : Set ℕ) : Set ℕ := if X.Finite then X else univ

theorem subset_close (X : Set ℕ) : X ⊆ close X := by
  unfold close
  split <;> simp

noncomputable def obstruction : ExchangeClosure ℕ where
  ground := univ
  cl := close
  subset_ground _ := subset_univ _
  inter_ground _ := by rw [inter_univ]
  extensive X := inter_subset_left.trans (subset_close X)
  mono := by
    intro X Y h
    by_cases hy : Y.Finite
    · simpa [close, hy, hy.subset h] using h
    · simp [close, hy]
  idempotent X := by
    by_cases h : X.Finite
    · rw [show close X = X by simp [close, h]]
      simp [close, h]
    · rw [show close X = univ by simp [close, h]]
      exact (subset_univ _).antisymm (subset_close _)
  exchange := by
    intro X x y hx
    by_cases h : X.Finite
    · simp [close, h] at hx
      rw [hx.1.resolve_right hx.2]
      exact subset_close _ (mem_insert _ _)
    · simp [close, h] at hx

theorem indep_iff (X : Set ℕ) : obstruction.Indep X ↔ X.Finite := by
  constructor
  · intro hi
    by_contra h
    obtain ⟨x, hx⟩ := Set.Infinite.nonempty h
    apply hi.2 x hx
    change x ∈ close (X \ {x})
    simp [close, Set.Infinite.sdiff h (finite_singleton x)]
  · intro hf
    refine ⟨subset_univ _, fun x _ ↦ ?_⟩
    change x ∉ close (X \ {x})
    simp [close, hf.sdiff]

theorem no_extension : ¬ Matroid.ExistsMaximalSubsetProperty obstruction.Indep univ := by
  intro h
  obtain ⟨J, _, hJ⟩ := h ∅ obstruction.indep_empty (empty_subset _)
  have hf := (indep_iff J).mp hJ.1.1
  obtain ⟨n, hn⟩ := hf.exists_notMem
  exact hn (hJ.2 ⟨(indep_iff _).mpr (hf.insert n), subset_univ _⟩
    (subset_insert n J) (mem_insert _ _))

theorem no_matroid : ¬ ∃ M : Matroid ℕ, M.E = univ ∧ M.closure = close :=
  fun h ↦ no_extension (obstruction.maximalExtension_iff.mpr h univ (subset_univ _))

/-- The closed sets are the finite sets and top. -/
noncomputable def op : ClosureOperator (Set ℕ) where
  toFun := close
  monotone' := obstruction.mono
  le_closure' := subset_close
  idempotent' := obstruction.idempotent
  IsClosed X := X.Finite ∨ X = univ
  isClosed_iff := by
    intro X
    by_cases hf : X.Finite
    · simp [close, hf]
    · simp [close, hf, eq_comm]

abbrev Closed := op.Closeds

noncomputable instance : CompleteLattice Closed := op.gi.liftCompleteLattice

theorem sup_val (A B : Closed) : (A ⊔ B).val = A.val ∪ B.val := by
  have hc : op.IsClosed (A.val ∪ B.val) := by
    rcases A.property with ha | ha
    · rcases B.property with hb | hb
      · exact Or.inl (ha.union hb)
      · exact Or.inr (by rw [hb, union_univ])
    · exact Or.inr (by rw [ha, univ_union])
  exact Subset.antisymm
    (show A ⊔ B ≤ (⟨_, hc⟩ : Closed) from sup_le subset_union_left subset_union_right)
    (union_subset (show A ≤ A ⊔ B from le_sup_left) (show B ≤ A ⊔ B from le_sup_right))

noncomputable instance : DistribLattice Closed where
  le_sup_inf A B C := by
    change (A ⊔ B).val ∩ (A ⊔ C).val ⊆ (A ⊔ B ⊓ C).val
    rw [sup_val, sup_val, sup_val, ← union_inter_distrib_left]
    exact Subset.rfl

def point (n : ℕ) : Closed := ⟨{n}, Or.inl (finite_singleton _)⟩

theorem point_le (n : ℕ) (F : Closed) : point n ≤ F ↔ n ∈ F.val :=
  singleton_subset_iff

theorem point_atom (n : ℕ) : IsAtom (point n) := by
  have hb : (⊥ : Closed).val = ∅ :=
    subset_empty_iff.mp (show (⊥ : Closed) ≤ ⟨∅, Or.inl finite_empty⟩ from bot_le)
  refine ⟨fun h ↦ ?_, fun F h ↦ ?_⟩
  · have hn := (point_le n _).mp h.le
    simp [hb] at hn
  · apply Subtype.ext
    rw [hb]
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    exact h.not_ge ((point_le n F).mpr ((show m = n from h.le hm) ▸ hm))

def atom (n : ℕ) : Geometric.Atom Closed := ⟨point n, point_atom n⟩

theorem join_points (X : Set ℕ) : Geometric.joinAtoms Closed (atom '' X) = op.toCloseds X := by
  apply le_antisymm
  · apply (Geometric.join_le_iff _ _ _).mpr
    rintro _ ⟨n, hn, rfl⟩
    exact (point_le n _).mpr (subset_close X hn)
  · apply (op.gi.gc _ _).mpr
    intro n hn
    exact (point_le n _).mp (le_sSup ⟨atom n, mem_image_of_mem _ hn, rfl⟩)

instance : IsAtomistic Closed := by
  apply CompleteLattice.isAtomistic_iff.mpr
  intro F
  refine ⟨Subtype.val '' (atom '' F.val), ?_, ?_⟩
  · exact ((join_points F.val).trans (op.gi.l_u_eq F)).symm
  · rintro _ ⟨a, _, rfl⟩
    exact a.property

example : IsUpperModularLattice Closed := inferInstance

/-- The abstract order itself obstructs every realization, in any universe. -/
theorem no_realization {α : Type*} (M : Matroid α) (e : Closed ≃o Flat M) : False := by
  obtain ⟨r, hg, hc⟩ := Geometric.exists_representatives e
  refine no_matroid ⟨(M.comap r).comap atom, by rw [Matroid.comap_ground_eq, hg, preimage_univ], ?_⟩
  funext X
  rw [Matroid.comap_closure_eq, hc, join_points]
  ext n
  exact point_le n (op.toCloseds X)

example : ¬ (Geometric.exchangeClosure Closed).MaximalExtension := by
  intro h
  obtain ⟨α, M, ⟨e⟩⟩ := (Geometric.maximalExtension_iff_flats _).mp h
  exact no_realization M e

open Examples.FinitaryGeometry

/-- The infinite circuit supplies maximal extension despite failing finite character. -/
theorem circuit_extension : (Geometric.exchangeClosure (Flat infiniteCircuit)).MaximalExtension :=
  Geometric.maximalExtension_of_flats _ (OrderIso.refl _)

example : Geometric.ofMaximal (Flat infiniteCircuit) circuit_extension =
    (infiniteCircuit.comap (Subtype.val : infiniteCircuit.E → ℕ)).mapEquiv
      (Flat.groundEquivAtoms infiniteCircuit) :=
  Flat.reconstruct_of_maximalExtension _ _

example (e : Flat infiniteCircuit ≃o Flat infiniteCircuit) :
    ∃! g : GroundIso (Geometric.ofMaximal (Flat infiniteCircuit) circuit_extension) infiniteCircuit,
      g.flats = (Geometric.maximalIncidenceIso _ circuit_extension).symm.trans e :=
  Geometric.unique_maximal_incidence_lift _ _ e

end Examples.InfiniteGeometry
