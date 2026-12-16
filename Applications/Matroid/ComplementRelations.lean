import Applications.Matroid.ComplementTerms
import Applications.Matroid.UniformCoordinates

/-! # Bounded, three-term, weak and strong relations under signed complementation -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Coefficients
variable {F : Type*} [Zero F] [NullRelation F] [NullLaws F]

/-- Padding a family by an arbitrary finite block of zeros preserves
and reflects nullity using only the pointed null laws. -/
theorem nullFamily_pad {I J : Type*} [Fintype I] [Fintype J] (f : I → F) :
    NullFamily (Sum.elim f (fun _ : J => 0)) ↔ NullFamily f := by
  unfold NullFamily
  rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, Multiset.map_const']
  rw [add_comm]
  generalize (Finset.univ : Finset J).val.card = n
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ,Multiset.cons_add,null_zero_cons,ih]

end Applications.Matroid.Coefficients

namespace Applications.Matroid.PluckerCoordinates
open Coefficients SignedComplement Set
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r s m : ℕ}

/-- Reindex on the whole label set. Both families vanish off the common
difference, so only the terms on that difference need to match. -/
theorem null_of_complementary_relation
    (p : PluckerCoordinates F E (r+1)) (a : (Fin (r+1) ⊕ Fin (s+1)) ≃ E)
    (d : (Fin r ⊕ Fin (s+2)) ≃ E) (e : (Fin (r+2) ⊕ Fin s) ≃ E)
    (h : NullFamily (p.relationTerms (e ∘ Sum.inl) (d ∘ Sum.inl))) :
    NullFamily ((p.signedComplement a).relationTerms (d ∘ Sum.inr) (e ∘ Sum.inr)) := by
  obtain ⟨u,hu⟩ := matching_terms p a d e
  let f := Sum.elim (p.relationTerms (e ∘ Sum.inl) (d ∘ Sum.inl)) (fun _ : Fin s => 0)
  let g := Sum.elim ((p.signedComplement a).relationTerms (d ∘ Sum.inr) (e ∘ Sum.inr))
    (fun _ : Fin r => 0)
  let b := (Equiv.sumComm _ _).trans d
  have he : ∀ i j, b i = e j → g i = u.val * f j := by
    rintro (i|i) (j|j) hij
    · exact hu i j hij
    · exact ((p.signedComplement a).relationTerms_zero_of_mem (d ∘ Sum.inr) (e ∘ Sum.inr) i
        ⟨j,hij.symm⟩).trans (mul_zero _).symm
    · change 0 = _ * p.relationTerms _ _ j
      rw [p.relationTerms_zero_of_mem _ _ _ ⟨i,hij⟩, mul_zero]
    · exact (mul_zero _).symm
  have hp : NullFamily f := (nullFamily_pad _).mpr h
  have hg : g = (fun j => u.val * f j) ∘ (b.trans e.symm) :=
    funext fun i => he _ _ (e.apply_symm_apply (b i)).symm
  apply (nullFamily_pad (J := Fin r) _).mp
  change NullFamily g
  rw [hg,nullFamily_reindex]
  simpa only [NullFamily,Multiset.map_map,Function.comp_def] using Tract.scale u hp

variable {p : PluckerCoordinates F E r} (a : (Fin r ⊕ Fin s) ≃ E)

theorem FullSupport.signedComplement (hp : p.FullSupport) :
    (p.signedComplement a).FullSupport := by
  intro c hc
  obtain ⟨d,rfl⟩ := complete_right a hc
  rw [signedComplement_apply]
  exact mul_ne_zero (orientation_ne_zero a d) (hp _ (d.injective.comp Sum.inl_injective))

theorem Bounded.signedComplement (hp : p.Bounded m) : (p.signedComplement a).Bounded m := by
  cases s with
  | zero => trivial
  | succ s =>
    intro x y hxy
    by_cases hx : Function.Injective x
    · by_cases hy : Function.Injective y
      · cases r with
        | zero =>
          have hi := Fintype.card_le_of_injective _ (a.symm.injective.comp hx)
          simp at hi
        | succ r =>
          obtain ⟨d,rfl⟩ := complete_right ((shift r (s+1)).symm.trans a) hx
          obtain ⟨e,rfl⟩ := complete_right ((shift (r+1) s).trans a) hy
          apply null_of_complementary_relation p a d e
          apply hp
          rwa [range_left, range_left, show (range (e ∘ Sum.inr))ᶜ \
              (range (d ∘ Sum.inr))ᶜ = range (d ∘ Sum.inr) \ range (e ∘ Sum.inr) by
            ext; simp; tauto]
      · exact (p.signedComplement a).null_of_repeated_tail x hy
    · exact (p.signedComplement a).null_of_repeated_long hx y

theorem ThreeTerm.signedComplement (hp : p.ThreeTerm) : (p.signedComplement a).ThreeTerm :=
  ((p.bounded_three_iff.mpr hp).signedComplement a).threeTerm le_rfl

theorem Strong.signedComplement (hp : p.Strong) : (p.signedComplement a).Strong :=
  (p.signedComplement a).bounded_rank_succ_iff.mp ((hp.bounded _).signedComplement a)

theorem Weak.signedComplement (hp : p.Weak) : (p.signedComplement a).Weak := by
  let := Fintype.ofEquiv _ a
  refine ⟨?_,hp.2.signedComplement a⟩
  have h : (p.signedComplement a).IsBase = (p.native hp)✶.IsBase := by
    funext B
    apply propext
    rw [_root_.Matroid.dual_isBase_iff (by simp),native_ground,native_isBase,
      signedComplement_isBase]
    rw [show (univ : Set E) \ B = Bᶜ by ext; simp]
  rw [h]
  exact _root_.Matroid.isBase_exchange _

end Applications.Matroid.PluckerCoordinates
