import SquareKit.FormalOpen
import SquareKit.SmoothNilpotent
import Mathlib.RingTheory.FinitePresentation

/-! From a polynomial presentation of a real algebra with nilpotent augmentation
to a finite smooth presentation. Coordinates on formal points are independent
of the choice of generators and relations up to the displayed equivalences. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.SmoothAlgebra.Nilpotent.Augmentation
open SmoothPresentationSite
variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (a : Augmentation A)

/-- A smooth target needs no residue map. Use the image of the source's nil ideal. -/
def toSmooth [Structure A] [Structure B] (φ : A →ₐ[ℝ] B) : Hom A B where
  toFun := φ
  map_act f z := by
    have h : (Ideal.map φ (RingHom.ker a.residue)) ^ (a.order + 1) = ⊥ := by
      rw [← Ideal.map_pow, a.nilpotent, Ideal.map_bot]
    have eq := Nilpotent.ext _ h (a.residue ∘ z)
      (φ.comp (evaluate z).toAlgHom) (evaluate (φ ∘ z)).toAlgHom
      (by intro i; exact (congrArg φ (evaluate_generator z i)).trans (evaluate_generator (φ ∘ z) i).symm) (by
        intro i
        have t := Ideal.mem_map_of_mem φ (a.displacement (z i))
        change φ (evaluate z (generator i)) - _ ∈ _
        rw [evaluate_generator]
        simpa using t)
    exact DFunLike.congr_fun eq (show freeAlgebra _ from f)

open MvPolynomial
variable {n m : ℕ} [Structure A]
abbrev polynomial (n : ℕ) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] freeAlgebra n :=
  aeval generator

theorem polynomial_eval (f : MvPolynomial (Fin n) ℝ →ₐ[ℝ] A) :
    (evaluate (fun i => f (X i))).toAlgHom.comp (polynomial n) = f := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, polynomial, aeval_X]
  exact evaluate_generator _ _

variable (f : MvPolynomial (Fin n) ℝ →ₐ[ℝ] A) (r : Fin m → MvPolynomial (Fin n) ℝ)
    (hr : Ideal.span (Set.range r) = RingHom.ker f.toRingHom)
    (hf : Function.Surjective f)

def equations := polynomial n ∘ r

include hr in
theorem vanish : ∀ p ∈ Presentation.ideal (equations r), evaluate (fun i => f (X i)) p = 0 := by
  change Presentation.ideal (equations r) ≤ RingHom.ker (evaluate (fun i => f (X i))).toAlgHom
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change ((evaluate (fun i => f (X i))).toAlgHom.comp (polynomial n)) (r i) = 0
  rw [polynomial_eval]
  exact (show r i ∈ RingHom.ker f.toRingHom from hr ▸ Ideal.subset_span (Set.mem_range_self i))

include hr in
omit [Structure A] in
theorem ker_le : RingHom.ker f.toRingHom ≤
    RingHom.ker (((Presentation.projection (equations r)).toAlgHom.comp (polynomial n)).toRingHom) := by
  rw [← hr]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Presentation.relation_zero (equations r) i

def decode : Hom (Presentation.Carrier (equations r)) A :=
  Quotient.lift _ _ (vanish f r hr)

def encode : Hom A (Presentation.Carrier (equations r)) :=
  a.toSmooth (f.liftOfSurjective hf _ (ker_le f r hr))

theorem encode_apply (p : MvPolynomial (Fin n) ℝ) :
    encode a f r hr hf (f p) = Presentation.projection (equations r) (polynomial n p) :=
  AlgHom.liftOfSurjective_apply f hf _ (ker_le f r hr) p

theorem decode_encode (x : A) : decode f r hr (encode a f r hr hf x) = x := by
  obtain ⟨p,rfl⟩ := hf x
  rw [encode_apply]
  exact DFunLike.congr_fun (polynomial_eval f) p

theorem encode_decode (x : Presentation.Carrier (equations r)) :
    encode a f r hr hf (decode f r hr x) = x := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : Hom.comp (encode a f r hr hf) (evaluate (fun i => f (X i))) =
      Presentation.projection (equations r) := by
    apply hom_ext_generators
    intro i
    change encode a f r hr hf (evaluate _ (generator i)) = _
    rw [evaluate_generator, encode_apply, polynomial, aeval_X]
  exact congrArg (fun k => k p) h

/-- The original generators and relations suffice after extending to smooth functions. -/
def equivalence : Presentation.Carrier (equations r) ≃ₐ[ℝ] A :=
  AlgEquiv.ofAlgHom (decode f r hr).toAlgHom (encode a f r hr hf).toAlgHom
    (AlgHom.ext (decode_encode a f r hr hf)) (AlgHom.ext (encode_decode a f r hr hf))

omit [Structure A] in
theorem exists_code [Algebra.FinitePresentation ℝ A] (a : Augmentation A) :
    ∃ P : Code, Nonempty (Carrier P ≃ₐ[ℝ] A) := by
  let := a.smooth
  obtain ⟨n, f, hf, hfg⟩ := Algebra.FinitePresentation.out (R := ℝ) (A := A)
  obtain ⟨m, r, hr⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  exact ⟨⟨n,m,equations r⟩, ⟨equivalence a f r hr hf⟩⟩

end SquareKit.SmoothAlgebra.Nilpotent.Augmentation

namespace SquareKit.FormalOpen
open CategoryTheory Opposite SmoothAlgebra Nilpotent SmoothPresentationSite EuclideanOpen
variable {A : Type} [CommRing A] [Algebra ℝ A] (a : Augmentation A)

/-- Transfer the augmentation along the chosen algebra equivalence. -/
def transfer {P : Code} (e : Carrier P ≃ₐ[ℝ] A) : Augmentation (Carrier P) where
  residue := a.residue.comp e.toAlgHom
  order := a.order
  nilpotent := by
    apply bot_unique
    refine (Ideal.le_comap_pow e (K := RingHom.ker a.residue) (a.order + 1)).trans ?_
    rw [a.nilpotent]
    intro x hx
    exact e.injective ((Ideal.mem_bot.mp (show e x ∈ (⊥ : Ideal A) from hx)).trans (map_zero e).symm)

def toPoint (P : Code) : code (full 0) ⟶ P :=
  (fullHomEquiv 0 P).symm Fin.elim0

/-- A finitely presented smooth thickening of the ordinary point. -/
def probe (P : Code) (b : Augmentation (Carrier P)) : Formal := show Chart from
  { base := full 0
    algebra := P
    augment := b.toSmooth ((Algebra.ofId ℝ (Carrier (code (full 0)))).comp b.residue)
    lift := toPoint P
    split := by
      apply (fullHomEquiv 0 (code (full 0))).injective
      exact Subsingleton.elim _ _
    nil := by
      intro x
      have t := Ideal.pow_mem_pow (b.displacement x) (b.order+1)
      rw [b.nilpotent] at t
      change IsNilpotent (x - smoothMap (toPoint P) (algebraMap ℝ _ (b.residue x)))
      rw [Hom.map_scalar]
      exact ⟨_, Ideal.mem_bot.mp t⟩ }

/-- A choice of coordinates. The chart and its smooth maps will be derived. -/
structure Coordinates (A : Type) [CommRing A] [Algebra ℝ A] where
  presentation : Code
  equiv : Carrier presentation ≃ₐ[ℝ] A

namespace Coordinates

/-- Finite dimension supplies some presentation. Explicit coordinates can be used instead. -/
def choose [Module.Finite ℝ A] (a : Augmentation A) : Coordinates A := by
  let : Algebra.FinitePresentation ℝ A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨a.exists_code.choose, a.exists_code.choose_spec.some⟩

variable {B C : Type} [CommRing B] [Algebra ℝ B] [CommRing C] [Algebra ℝ C]
  (p : Coordinates A) (q : Coordinates B) (r : Coordinates C)
  (b : Augmentation B) (c : Augmentation C)

abbrev chart : Formal := probe p.presentation (transfer a p.equiv)

def pull (φ : A →ₐ[ℝ] B) : q.chart b ⟶ p.chart a :=
  InducedCategory.homMk (show p.presentation ⟶ q.presentation from
    (transfer a p.equiv).toSmooth
      (q.equiv.symm.toAlgHom.comp (φ.comp p.equiv.toAlgHom))).op

def read (f : q.chart b ⟶ p.chart a) : A →ₐ[ℝ] B :=
  q.equiv.toAlgHom.comp ((smoothMap (underlying.map f).unop).toAlgHom.comp p.equiv.symm.toAlgHom)

/-- All algebra maps between the original algebras, contravariantly. -/
def arrows : (A →ₐ[ℝ] B) ≃ (q.chart b ⟶ p.chart a) where
  toFun := p.pull a q b
  invFun := p.read a q b
  left_inv φ := by
    ext x
    change q.equiv (q.equiv.symm (φ (p.equiv (p.equiv.symm x)))) = φ x
    simp
  right_inv f := by
    apply InducedCategory.homEquiv.injective
    apply Quiver.Hom.unop_inj
    apply Hom.ext
    intro x
    change q.equiv.symm (q.equiv (smoothMap (underlying.map f).unop
      (p.equiv.symm (p.equiv x)))) = _
    erw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
    rfl

theorem pull_id : p.pull a p a (AlgHom.id ℝ A) = 𝟙 (p.chart a) := by
  apply InducedCategory.homEquiv.injective
  apply Quiver.Hom.unop_inj
  apply Hom.ext
  intro x
  exact p.equiv.symm_apply_apply x

theorem pull_comp (φ : A →ₐ[ℝ] B) (ψ : B →ₐ[ℝ] C) :
    p.pull a r c (ψ.comp φ) = q.pull b r c ψ ≫ p.pull a q b φ := by
  apply InducedCategory.homEquiv.injective
  apply Quiver.Hom.unop_inj
  apply Hom.ext
  intro x
  change r.equiv.symm (ψ (φ (p.equiv x))) =
    r.equiv.symm (ψ (q.equiv (q.equiv.symm (φ (p.equiv x)))))
  rw [AlgEquiv.apply_symm_apply]

/-- The represented line on a chosen thickening recovers the original algebra. -/
def points : (p.chart a ⟶ ordinary.obj (full 1)) ≃ A :=
  (lineEquiv _).trans p.equiv.toEquiv

theorem points_pull (φ : A →ₐ[ℝ] B) (x : p.chart a ⟶ ordinary.obj (full 1)) :
    q.points b (p.pull a q b φ ≫ x) = φ (p.points a x) :=
  q.equiv.apply_symm_apply _

end Coordinates
end SquareKit.FormalOpen
