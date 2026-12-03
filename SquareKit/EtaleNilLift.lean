import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Lifting through arbitrary nil ideals by finite polynomial presentations.
The relation errors form a finitely generated nilpotent ideal; uniqueness only
needs finite algebra generation. No Noetherian hypothesis is used. -/
set_option autoImplicit false
open Algebra MvPolynomial
universe u v w
namespace Algebra.FormallySmooth
variable {R : Type u} {A : Type v} {B : Type w}
  [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [FinitePresentation R A] [FormallySmooth R A]

/-- A finitely presented formally smooth algebra lifts through every nil ideal. -/
theorem exists_lift_nil (I : Ideal B) (hI : I ≤ nilradical B)
    (g : A →ₐ[R] B ⧸ I) :
    ∃ l : A →ₐ[R] B, (Ideal.Quotient.mkₐ R I).comp l = g := by
  classical
  obtain ⟨n, p, hp, hker⟩ := FinitePresentation.out (R := R) (A := A)
  choose b hb using fun i : Fin n ↦ Ideal.Quotient.mk_surjective (g (p (X i)))
  let e : MvPolynomial (Fin n) R →ₐ[R] B := aeval b
  have he : (Ideal.Quotient.mkₐ R I).comp e = g.comp p := by
    ext i
    simpa [e] using hb i
  let J : Ideal B := (RingHom.ker p.toRingHom).map e.toRingHom
  have hJI : J ≤ I := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change e x ∈ I
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hx' : p x = 0 := hx
    have := DFunLike.congr_fun he x
    simpa [hx'] using this
  have hJ : IsNilpotent J := (hker.map e.toRingHom).isNilpotent_iff_le_nilradical.mpr
    (hJI.trans hI)
  let q : MvPolynomial (Fin n) R →ₐ[R] B ⧸ J := (Ideal.Quotient.mkₐ R J).comp e
  have hq : RingHom.ker p.toRingHom ≤ RingHom.ker q.toRingHom := by
    intro x hx
    change Ideal.Quotient.mk J (e x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  let a : A →ₐ[R] B ⧸ J := p.liftOfSurjective hp q hq
  obtain ⟨l, hl⟩ := FormallySmooth.exists_lift J hJ a
  refine ⟨l, ?_⟩
  ext x
  obtain ⟨z, rfl⟩ := hp x
  have hz : l (p z) - e z ∈ J := by
    rw [← Ideal.Quotient.eq]
    have hz := DFunLike.congr_fun hl (p z)
    simpa [a, q] using hz
  have hzI := hJI hz
  rw [← Ideal.Quotient.eq] at hzI
  exact hzI.trans (DFunLike.congr_fun he z)
end Algebra.FormallySmooth

namespace Algebra.FormallyUnramified
variable {R : Type u} {A : Type v} {B : Type w}
  [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [FiniteType R A] [FormallyUnramified R A]

/-- Finite-type formally unramified algebras have unique lifts through nil ideals. -/
theorem lift_unique_nil (I : Ideal B) (hI : I ≤ nilradical B)
    (g₁ g₂ : A →ₐ[R] B)
    (h : (Ideal.Quotient.mkₐ R I).comp g₁ = (Ideal.Quotient.mkₐ R I).comp g₂) :
    g₁ = g₂ := by
  classical
  obtain ⟨n, p, hp⟩ := (FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := A)).mp
    (inferInstance : FiniteType R A)
  let d : Fin n → B := fun i ↦ g₁ (p (X i)) - g₂ (p (X i))
  let J : Ideal B := Ideal.span (Set.range d)
  have hJI : J ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Ideal.Quotient.eq.mp
    exact DFunLike.congr_fun h (p (X i))
  have hfg : J.FG := Submodule.fg_span (Set.finite_range d)
  have hJ : IsNilpotent J := hfg.isNilpotent_iff_le_nilradical.mpr (hJI.trans hI)
  apply FormallyUnramified.lift_unique J hJ
  have he : ((Ideal.Quotient.mkₐ R J).comp g₁).comp p =
      ((Ideal.Quotient.mkₐ R J).comp g₂).comp p := by
    ext i
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span ⟨i, rfl⟩
  ext x
  obtain ⟨z, rfl⟩ := hp x
  exact DFunLike.congr_fun he z
end Algebra.FormallyUnramified


namespace Algebra.FormallyEtale
variable {R : Type u} {A : Type v} {B : Type w}
  [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [FinitePresentation R A] [FormallyEtale R A]

/-- A finitely presented formally étale algebra lifts uniquely through every nil ideal. -/
theorem existsUnique_lift_nil (I : Ideal B) (hI : I ≤ nilradical B)
    (g : A →ₐ[R] B ⧸ I) :
    ∃! l : A →ₐ[R] B, (Ideal.Quotient.mkₐ R I).comp l = g := by
  obtain ⟨l, hl⟩ := FormallySmooth.exists_lift_nil I hI g
  exact ⟨l, hl, fun m hm ↦ FormallyUnramified.lift_unique_nil I hI m l (hm.trans hl.symm)⟩
end Algebra.FormallyEtale
