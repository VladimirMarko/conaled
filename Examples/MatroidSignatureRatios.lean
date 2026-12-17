import Examples.MatroidSignedComplement
import Applications.Matroid.SignaturePotential
import Examples.MatroidBicycleDimension

/-! # Exchange signs on a four-point line and two parallel pairs -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidSignatureRatios
open Applications.Matroid FieldPlucker MatroidBicycleDimension

private def points : Fin 4 → Fin 2 → ZMod 3 := ![![1,0],![0,1],![1,1],![1,2]]

private theorem spans : ∃ f, minor points f ≠ 0 := by
  refine ⟨![0,1],?_⟩
  change (Matrix.of (fun i j : Fin 2 => points (![0,1] i) j)).det ≠ 0
  rw [Matrix.det_fin_two]
  decide

def line := (StrongCoefficientMatroid.mk (maximalMinors points spans)
  (maximalMinors_strong points spans)).native

private theorem base (a b : Fin 4) (h : a ≠ b) : line.IsBase {a,b} := by
  refine ⟨![a,b],by ext x; simp [eq_comm, or_comm],?_⟩
  change (Matrix.of (fun i j : Fin 2 => points (![a,b] i) j)).det ≠ 0
  rw [Matrix.det_fin_two]
  exact (by decide : ∀ a b : Fin 4, a ≠ b →
    points a 0 * points b 1 - points a 1 * points b 0 ≠ 0) a b h

private theorem edge {M : Matroid (Fin 4)} {i j k : Fin 4}
    (a : M.IsBase {i,k}) (b : M.IsBase {j,k}) (h : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    Exchange M {i,k} {j,k} i j :=
  ⟨a,b,by simp,by grind,by ext; grind⟩

variable {r : ℕ}

/-- Both triangles start with the same replacement. Only the second
permutes the two positions around its boundary. -/
theorem triangles (L : BasisListing line r) :
    ∃ (e : Exchange line {0,1} {2,1} 0 2)
      (f : Exchange line {2,1} {3,1} 2 3) (g : Exchange line {0,1} {3,1} 0 3)
      (h : Exchange line {2,1} {0,2} 1 0) (k : Exchange line {0,1} {0,2} 1 2),
      L.sign ℚ e * L.sign ℚ f = L.sign ℚ g ∧
      L.sign ℚ e * L.sign ℚ h = -L.sign ℚ k := by
  have a := base 0 1 (by decide)
  have b := base 2 1 (by decide)
  have c := base 3 1 (by decide)
  have d := base 0 2 (by decide)
  have e := edge a b (by decide)
  have f := edge b c (by decide)
  have g := edge a c (by decide)
  have h : Exchange line {2,1} {0,2} 1 0 :=
    ⟨b,d,by decide,by decide,by ext i; fin_cases i <;> decide⟩
  have k : Exchange line {0,1} {0,2} 1 2 :=
    ⟨a,d,by decide,by decide,by ext i; fin_cases i <;> decide⟩
  exact ⟨e,f,g,h,k,L.sign_tail ℚ e f g,by simpa using L.sign_union ℚ e h k⟩

private theorem pair_base (a b : Fin 4)
    (h : pairs a 0 * pairs b 1 - pairs a 1 * pairs b 0 ≠ 0) :
    parallelPairs.native.IsBase {a,b} := by
  refine ⟨![a,b],by ext x; simp [eq_comm, or_comm],?_⟩
  change (Matrix.of (fun i j : Fin 2 => pairs (![a,b] i) j)).det ≠ 0
  rw [Matrix.det_fin_two]
  exact h

theorem square (L : BasisListing parallelPairs.native r) :
    ∃ (e : Exchange parallelPairs.native {0,2} {1,2} 0 1)
      (f : Exchange parallelPairs.native {1,2} {1,3} 2 3)
      (g : Exchange parallelPairs.native {0,2} {0,3} 2 3)
      (k : Exchange parallelPairs.native {0,3} {1,3} 0 1),
      L.sign ℚ e * L.sign ℚ f = L.sign ℚ g * L.sign ℚ k := by
  have a := pair_base 0 2 (by decide)
  have b := pair_base 1 2 (by decide)
  have c := pair_base 1 3 (by decide)
  have d := pair_base 0 3 (by decide)
  have e := edge a b (by decide)
  have k := edge d c (by decide)
  have f : Exchange parallelPairs.native {1,2} {1,3} 2 3 :=
    ⟨b,c,by decide,by decide,by ext i; fin_cases i <;> decide⟩
  have g : Exchange parallelPairs.native {0,2} {0,3} 2 3 :=
    ⟨a,d,by decide,by decide,by ext i; fin_cases i <;> decide⟩
  exact ⟨e,f,g,k,L.sign_square ℚ e f g k⟩

open Equiv Coefficients

theorem flip_source (L : BasisListing line r) :
    ∃ (e : Exchange line {0,1} {2,1} 0 2) (L' : BasisListing line r),
      L'.sign ℚ e = -L.sign ℚ e := by
  classical
  obtain ⟨e,_⟩ := triangles L
  obtain ⟨i,hi⟩ := (L.image e.source).symm.subset e.out
  obtain ⟨j,hj⟩ := (L.image e.source).symm.subset (show (1 : Fin 4) ∈ {0,1} by decide)
  have hij : i ≠ j := by intro h; subst j; rw [hi] at hj; contradiction
  let s (A : Set (Fin 4)) := if A = {0,1} then swap i j else (1 : Perm (Fin r))
  let L' : BasisListing line r :=
    ⟨fun A => L.tuple A ∘ s A,fun {A} h => (L.injective h).comp (s A).injective,
      fun {A} h => by rw [(s A).surjective.range_comp,L.image h]⟩
  refine ⟨e,L',?_⟩
  have h := L.change ℚ L' e (σ := s {0,1}) (τ := s {2,1}) rfl rfl
  have hne := e.adj.ne.symm
  simp only [s, ite_eq_right hne, ite_true, map_one, one_mul, Perm.sign_swap hij,
    show InitialTract.signMap (F := ℚ) (-1) = Tract.epsilon from
      InitialTract.evaluateMonoid_epsilon] at h
  simpa using h

theorem empty (M : Matroid Empty) (L : BasisListing M r) (Y : Set (Empty → ℚ)) :
    IsPotential L Y (fun _ => 1) :=
  fun _ _ x _ _ => x.elim

open MatroidSignedComplement PluckerCoordinates FieldPlucker

theorem parallel_weak : parallel.Weak :=
  (rankOne_strong (fun _ => 1) ⟨Sum.inl 0,one_ne_zero⟩).weak

/-- Both singleton bases recover the same value, regardless of the
choice of potential made by integration. -/
theorem equal_parallel_values :
    ∃ (L : BasisListing (parallel.native parallel_weak) (parallel.native parallel_weak).eRank.toNat)
      (q : Set Pair → ℚˣ), IsPotential L parallel.cocircuitVectors q ∧
        q {Sum.inl 0} = q {Sum.inr 0} := by
  have p := signaturePair (Equiv.refl Pair) parallel_weak
  obtain ⟨L⟩ := BasisListing.exists_listing (parallel.native parallel_weak)
  obtain ⟨q,hq⟩ := p.exists_potential L
  refine ⟨L,q,hq,?_⟩
  have single (x : Pair) : (parallel.native parallel_weak).IsBase {x} := by
    rw [native_isBase]
    exact ⟨fun _ => x,Set.range_const,one_ne_zero⟩
  have e : Exchange (parallel.native parallel_weak) {Sum.inl 0} {Sum.inr 0}
      (Sum.inl 0) (Sum.inr 0) :=
    ⟨single _,single _,by simp,by simp,by simp⟩
  have hperm : L.perm e = 1 := by
    apply Equiv.ext; intro i
    apply L.injective e.source
    exact (Set.mem_singleton_iff.mp (L.mem e.source _)).trans
      (Set.mem_singleton_iff.mp (L.mem e.source _)).symm
  obtain ⟨hv,hk⟩ := p.cocircuits.spec e.cocircuit
  have hr := p.ratio_cocircuit e hv hk
  obtain ⟨b,hb,i,a,ha⟩ := hv
  rw [ha] at hr
  apply Units.ext
  rw [hq e,BasisListing.sign,hperm,map_one,map_one,hr]
  simp [replacementChart,parallel,rankOne,a.ne_zero]

end Examples.MatroidSignatureRatios
