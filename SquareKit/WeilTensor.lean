import SquareKit.SmoothCoproduct
import SquareKit.WeilPresentation
import SquareKit.TensorPullback

/-! The ordinary tensor comparison for a smooth parameter and a Weil factor. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.WeilTensor
open SmoothAlgebra SmoothPresentationSite TensorProduct

private theorem approximate {R : Type} [CommRing R] [Algebra ℝ R] [Structure R]
    {P : Type} [CommRing P] [Algebra ℝ P] [Structure P]
    (S : Subalgebra ℝ R) (I : Ideal R) (h : Hom P R) (hh : ∀ t, h t ∈ S)
    (k : ℕ) {n : ℕ} (f : Operation n) (x : Fin n → R) (y : Fin n → P)
    (hx : ∀ i, x i ∈ S) (hy : ∀ i, x i - h (y i) ∈ I) :
    ∃ z ∈ S, act f x - z ∈ I ^ k := by
  induction k generalizing n with
  | zero => exact ⟨0,S.zero_mem,by simp⟩
  | succ k ih =>
    let a := fun i => h (y i)
    have ha : ∀ i, a i ∈ S := fun i => hh _
    have hb : ∀ i, Fin.append x a i ∈ S := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact hx j
      · rw [Fin.append_right]; exact ha j
    have hc : ∀ i, Fin.append x a i - h (Fin.append y y i) ∈ I := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left,Fin.append_left]; exact hy j
      · rw [Fin.append_right,Fin.append_right,show a j = h (y j) from rfl,sub_self]; exact I.zero_mem
    choose z hz he using fun i => ih (differenceCoefficient f i) _ _ hb hc
    refine ⟨act f a + ∑ i, (x i - a i) * z i, S.add_mem ?_ ?_,?_⟩
    · exact (h.map_act f y) ▸ hh (act f y)
    · exact S.sum_mem fun i _ => S.mul_mem (S.sub_mem (hx i) (ha i)) (hz i)
    rw [← sub_sub, act_difference,← Finset.sum_sub_distrib,pow_succ']
    apply (I * I ^ k).sum_mem
    intro i _
    rw [← mul_sub]
    exact Ideal.mul_mem_mul (hy i) (he i)

open SumCode
variable (A B : Code)

def compare : Carrier A ⊗[ℝ] Carrier B →ₐ[ℝ] Carrier (sum A B) :=
  Algebra.TensorProduct.lift (inl A B).toAlgHom (inr A B).toAlgHom (fun _ _ => Commute.all _ _)

theorem pure_tensor (x : Carrier A) (y : Carrier B) :
    compare A B (x ⊗ₜ[ℝ] y) = inl A B x * inr A B y :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem left (x : Carrier A) : compare A B (x ⊗ₜ[ℝ] 1) = inl A B x := by
  rw [pure_tensor,show inr A B 1 = 1 from map_one (inr A B).toAlgHom,mul_one]

theorem right (y : Carrier B) : compare A B (1 ⊗ₜ[ℝ] y) = inr A B y := by
  rw [pure_tensor,show inl A B 1 = 1 from map_one (inl A B).toAlgHom,one_mul]

theorem onto (b : Nilpotent.Augmentation (Carrier B)) : Function.Surjective (compare A B) := by
  intro z
  let S := (compare A B).range
  let I := Ideal.map (inr A B).toAlgHom (RingHom.ker b.residue)
  have nil : I ^ (b.order+1) = ⊥ := by
    unfold I
    rw [← Ideal.map_pow,b.nilpotent,Ideal.map_bot]
  have base : ∀ t, inl A B t ∈ S := fun t => ⟨_,left A B t⟩
  let x := fun i => quotient (sum A B) (generator i)
  let y := Fin.append (fun i => quotient A (generator i))
    (fun i => algebraMap ℝ (Carrier A) (b.residue (quotient B (generator i))))
  have xl (i : Fin A.arity) : x (i.castAdd B.arity) = inl A B (quotient A (generator i)) :=
    congrArg (quotient (sum A B)) (evaluate_generator (fun k : Fin A.arity => generator (k.castAdd B.arity)) i).symm
  have xr (i : Fin B.arity) : x (i.natAdd A.arity) = inr A B (quotient B (generator i)) :=
    congrArg (quotient (sum A B)) (evaluate_generator (fun k : Fin B.arity => generator (k.natAdd A.arity)) i).symm
  have hx : ∀ i, x i ∈ S := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [xl]; exact base _
    · rw [xr]; exact ⟨_,right _ _ _⟩
  have hy : ∀ i, x i - inl A B (y i) ∈ I := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [xl,show y _ = quotient A (generator j) from Fin.append_left _ _ _,sub_self]
      exact I.zero_mem
    · rw [xr]
      dsimp only [y]
      rw [Fin.append_right]
      have h := Ideal.mem_map_of_mem (inr A B).toAlgHom (b.displacement (quotient B (generator j)))
      rw [map_sub,AlgHom.commutes] at h
      rw [Hom.map_scalar]
      exact h
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨t,ht,h⟩ := approximate S I (inl A B) base (b.order+1) p x y hx hy
  rw [nil,Ideal.mem_bot,sub_eq_zero] at h
  have eq := congrArg (fun k : Hom (freeAlgebra (sum A B).arity) (Carrier (sum A B)) => k p)
    (evaluate_unique (quotient (sum A B)))
  exact show quotient (sum A B) p ∈ S from eq ▸ (h.symm ▸ ht : act p x ∈ S)

private theorem expand {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ (Carrier B))
    (t : Carrier A ⊗[ℝ] Carrier B) :
    ∃ c : ι → Carrier A, t = ∑ i, c i ⊗ₜ[ℝ] b i := by
  induction t using TensorProduct.inductionOn with
  | tmul a y =>
    refine ⟨fun i => (b.repr y i) • a,?_⟩
    simp_rw [TensorProduct.smul_tmul,← TensorProduct.tmul_sum,b.sum_repr]
  | add x y hx hy =>
    obtain ⟨c,rfl⟩ := hx
    obtain ⟨d,rfl⟩ := hy
    exact ⟨fun i => c i + d i,by simp only [TensorProduct.add_tmul,Finset.sum_add_distrib]⟩

/-- Real tests are needed only on the parameter algebra, never on the thickening. -/
theorem injective [Module.Finite ℝ (Carrier B)]
    (sep : ∀ x : Carrier A, (∀ p : Hom (Carrier A) ℝ, p x = 0) → x = 0) :
    Function.Injective (compare A B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  let b := Module.finBasis ℝ (Carrier B)
  obtain ⟨c,rfl⟩ := expand A B b t
  have h (p : Hom (Carrier A) ℝ) : ∑ i, p (c i) • b i = 0 := by
    let u : Hom (Carrier A) (Carrier B) := DualExtension.realHom.comp p
    let v : Hom (Carrier B) (Carrier B) := Hom.ident
    let k := copair u v
    have hl (a : Carrier A) : k.toAlgHom (inl A B a) = algebraMap ℝ (Carrier B) (p a) :=
      congrArg (fun f : Hom (Carrier A) (Carrier B) => f a) (copair_left u v)
    have hr (a : Carrier B) : k.toAlgHom (inr A B a) = a :=
      congrArg (fun f : Hom (Carrier B) (Carrier B) => f a) (copair_right u v)
    have he := congrArg k.toAlgHom ht
    simp only [map_sum,pure_tensor,map_mul,hl,hr,map_zero,← Algebra.smul_def] at he
    exact he
  have zero (i) : c i = 0 := by
    apply sep
    intro p
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => p (c j)) (h p) i
  simp [zero]

open EuclideanOpen

private theorem separates (U : Domain) (x : Carrier (code U))
    (h : ∀ p : Hom (Carrier (code U)) ℝ, p x = 0) : x = 0 := by
  apply (Localization.toOpen_bijective U.defining).injective
  apply OpenFunctions.ext
  intro a
  erw [Localization.toOpen_realPoints,Localization.toOpen_realPoints]
  exact (h _).trans (map_zero ((Localization.realPoints U.defining).symm a).toAlgHom).symm

variable {W : Type} [CommRing W] [Algebra ℝ W] [Module.Finite ℝ W]
    (U : Domain) (b : Nilpotent.Augmentation W) (p : FormalOpen.Coordinates W)

/-- Ordinary scalar extension realizes the actual smooth coproduct over U. -/
def equivalence (U : Domain) (b : Nilpotent.Augmentation W) (p : FormalOpen.Coordinates W) :
    Carrier (code U) ⊗[ℝ] W ≃ₐ[ℝ] Carrier (sum (code U) p.presentation) := by
  letI := Module.Finite.equiv p.equiv.symm.toLinearEquiv
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : Carrier (code U) ≃ₐ[ℝ] Carrier (code U))
    p.equiv.symm).trans (AlgEquiv.ofBijective (compare (code U) p.presentation)
      ⟨injective (code U) p.presentation (separates U),onto (code U) p.presentation (FormalOpen.transfer b p.equiv)⟩)

theorem parameter (x : Carrier (code U)) :
    equivalence U b p (x ⊗ₜ[ℝ] 1) = inl (code U) p.presentation x := by
  change compare (code U) p.presentation (x ⊗ₜ[ℝ] p.equiv.symm 1) = _
  rw [map_one,left]

theorem coefficient (y : W) :
    equivalence U b p (1 ⊗ₜ[ℝ] y) = inr (code U) p.presentation (p.equiv.symm y) :=
  right (code U) p.presentation (p.equiv.symm y)

variable (b' : Nilpotent.Augmentation (Carrier B))

def reduce (b' : Nilpotent.Augmentation (Carrier B)) :
    Hom (Carrier (sum A B)) (Carrier A) :=
  copair Hom.ident (DualExtension.realHom.comp (b'.toSmooth b'.residue))

theorem reduce_left : (reduce A B b').comp (inl A B) = Hom.ident :=
  copair_left _ _

theorem reduce_right (y : Carrier B) :
    reduce A B b' (inr A B y) = algebraMap ℝ (Carrier A) (b'.residue y) :=
  congrArg (fun k : Hom (Carrier B) (Carrier A) => k y)
    (copair_right (Hom.ident : Hom (Carrier A) (Carrier A))
      (DualExtension.realHom.comp (b'.toSmooth b'.residue)))

theorem difference (z : Carrier (sum A B)) :
    IsNilpotent (z - inl A B (reduce A B b' z)) := by
  let I := Ideal.map (inr A B).toAlgHom (RingHom.ker b'.residue)
  let π := SmoothAlgebra.Quotient.projection I
  have h : π = (π.comp (inl A B)).comp (reduce A B b') := by
    symm
    apply Eq.trans _ (unique (π.comp (inl A B)) (π.comp (inr A B)) π rfl rfl).symm
    apply unique
    · rw [← Hom.comp_assoc,reduce_left,Hom.comp_ident]
    · apply Hom.ext
      intro y
      change π (inl A B (reduce A B b' (inr A B y))) = π (inr A B y)
      rw [reduce_right, Hom.map_scalar]
      have hm := Ideal.mem_map_of_mem (inr A B).toAlgHom (b'.displacement y)
      rw [map_sub,AlgHom.commutes] at hm
      symm
      exact Ideal.Quotient.eq.mpr hm
  have hm : z - inl A B (reduce A B b' z) ∈ I :=
    Ideal.Quotient.eq.mp (congrArg (fun k : Hom (Carrier (sum A B)) (_ ⧸ I) => k z) h)
  refine ⟨b'.order+1,Ideal.mem_bot.mp ?_⟩
  have m := Ideal.pow_mem_pow hm (b'.order+1)
  unfold I at m
  rwa [← Ideal.map_pow,b'.nilpotent,Ideal.map_bot] at m

def thickening (U : Domain) (B : Code) (b' : Nilpotent.Augmentation (Carrier B)) :
    FormalOpen.Formal := show FormalOpen.Chart from
  { base := U
    algebra := sum (code U) B
    augment := reduce (code U) B b'
    lift := inl (code U) B
    split := reduce_left _ _ _
    nil := difference _ _ _ }


open CategoryTheory Limits FormalOpen

def toProbe : thickening U B b' ⟶ probe B b' :=
  InducedCategory.homMk (Quiver.Hom.op (show B ⟶ sum (code U) B from inr (code U) B))

section
variable {B : Code} (b : Nilpotent.Augmentation (Carrier B))
abbrev base (U : Domain) : thickening U B b ⟶ ordinary.obj U := projection (thickening U B b)
abbrev fiber (U : Domain) := toProbe B U b

def siteProduct (U : Domain) :
    IsLimit (BinaryFan.mk (underlying.map (base b U)) (underlying.map (fiber b U))) := by
  refine BinaryFan.isLimitMk (fun s => Quiver.Hom.op
    (show sum (code U) B ⟶ s.pt.unop from copair
      (smoothMap s.fst.unop) (smoothMap s.snd.unop))) ?_ ?_ ?_
  · intro s
    apply Quiver.Hom.unop_inj
    exact copair_left (smoothMap s.fst.unop) (smoothMap s.snd.unop)
  · intro s
    apply Quiver.Hom.unop_inj
    exact copair_right (smoothMap s.fst.unop) (smoothMap s.snd.unop)
  · intro s m hl hr
    apply Quiver.Hom.unop_inj
    exact unique (smoothMap s.fst.unop) (smoothMap s.snd.unop) (smoothMap m.unop)
      (congrArg Quiver.Hom.unop hl) (congrArg Quiver.Hom.unop hr)

end

/-- Both legs are tested on every formal source. Neither leg is required
to factor through the reduction of that source. -/
def product : IsLimit (BinaryFan.mk (FormalOpen.projection (thickening U B b'))
    (toProbe B U b')) :=
  isLimitOfReflectsOfMapIsLimit underlying _ _ (siteProduct b' U)

@[instance_reducible] private def along {R S : Type} [CommRing R] [Algebra ℝ R]
    [CommRing S] [Algebra ℝ S] [Structure S] (e : R ≃ₐ[ℝ] S) : Structure R :=
  { act := fun f z => e.symm (act f (fun i => e (z i)))
    projection := by intro n i z; rw [Structure.projection,e.symm_apply_apply]
    substitute := by
      intro m n f g z
      simp only [Structure.substitute,e.apply_symm_apply]
    constant := by intro n r z; rw [Structure.constant,AlgEquiv.commutes]
    addition := by
      intro z
      rw [Structure.addition,map_add,e.symm_apply_apply,e.symm_apply_apply]
    multiplication := by
      intro z
      rw [Structure.multiplication,map_mul,e.symm_apply_apply,e.symm_apply_apply] }

/-- Use this structure locally on the tensor. Its two factor maps are
compared by applying the displayed algebra equivalence. -/
@[instance_reducible] def smooth (U : Domain) (b : Nilpotent.Augmentation W) (p : FormalOpen.Coordinates W) :
    Structure (Carrier (code U) ⊗[ℝ] W) :=
  along (equivalence U b p)

theorem operations {n : ℕ} (f : Operation n) (z : Fin n → Carrier (code U) ⊗[ℝ] W) :
    equivalence U b p ((smooth U b p).act f z) =
      act f (fun i => equivalence U b p (z i)) :=
  (equivalence U b p).apply_symm_apply _

end SquareKit.WeilTensor
