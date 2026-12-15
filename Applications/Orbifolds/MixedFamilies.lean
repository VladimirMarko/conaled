import Applications.Orbifolds.MixedTransport
import SquareKit.WeilRestriction

/-! Families of independent probes and the four coefficient action. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Orbifolds.MixedFamilies
open SquareKit SmoothAlgebra SmoothPresentationSite FormalOpen EuclideanOpen
open MixedProbe MixedTransport
attribute [local instance] DualExtension.smoothStructure

abbrev Double (A : Type) := DualNumber (DualNumber A)
variable {A B : Type} [CommRing A] [Algebra ℝ A] [Structure A]
  [CommRing B] [Algebra ℝ B] [Structure B]

def parameter : Hom A (Double A) := DualExtension.inclusion.comp DualExtension.inclusion
def coefficient : Hom W (Double A) := dual (dual DualExtension.realHom)

theorem coefficient_first : coefficient (A := A) first = DualExtension.inclusion DualNumber.eps := by
  change (⟨⟨algebraMap ℝ A 0,algebraMap ℝ A 1⟩,
    ⟨algebraMap ℝ A 0,algebraMap ℝ A 0⟩⟩ : Double A) = _
  rw [map_zero,map_one]
  rfl

theorem coefficient_second : coefficient (A := A) second = DualNumber.eps := by
  change (⟨⟨algebraMap ℝ A 0,algebraMap ℝ A 0⟩,
    ⟨algebraMap ℝ A 1,algebraMap ℝ A 0⟩⟩ : Double A) = _
  rw [map_zero,map_one]
  rfl

theorem independent (f g : Hom (Double A) B)
    (h : f.comp parameter = g.comp parameter)
    (i : f (coefficient first) = g (coefficient first))
    (j : f (coefficient second) = g (coefficient second)) : f = g := by
  rw [coefficient_first] at i
  rw [coefficient_second] at j
  exact DualExtension.unique _ _ (DualExtension.unique _ _ h i) j

def combine (f : Hom A B) (g : Hom W B) : Hom (Double A) B :=
  DualExtension.lift (DualExtension.lift f (g first)
    (by change g.toAlgHom first * g.toAlgHom first = 0
        rw [← map_mul,show first * first = 0 from by
          apply TrivSqZeroExt.ext <;> simp [first],map_zero]))
    (g second) (by change g.toAlgHom second * g.toAlgHom second = 0
                   rw [← map_mul,second,DualNumber.eps_mul_eps,map_zero])

theorem combine_parameter (f : Hom A B) (g : Hom W B) :
    (combine f g).comp parameter = f := by
  rw [combine,parameter,Hom.comp_assoc,DualExtension.lift_inclusion,DualExtension.lift_inclusion]

theorem combine_coefficient (f : Hom A B) (g : Hom W B) :
    (combine f g).comp coefficient = g := by
  apply DualExtension.unique
  · apply DualExtension.unique
    · exact (DualExtension.realHom_unique _).trans (DualExtension.realHom_unique _).symm
    · change combine f g (coefficient first) = g first
      rw [coefficient_first]
      change ((combine f g).comp DualExtension.inclusion) DualNumber.eps = _
      rw [combine,DualExtension.lift_inclusion,DualExtension.lift_eps]
  · change combine f g (coefficient second) = g second
    rw [coefficient_second,combine,DualExtension.lift_eps]

scoped instance (priority := high) doubleRing (R : Type) [CommRing R] : CommRing (Double R) :=
  inferInstanceAs (CommRing (DualNumber (DualNumber R)))

scoped instance (priority := high) doubleAlg (R : Type) [CommRing R] [Algebra ℝ R] :
    Algebra ℝ (Double R) := inferInstanceAs (Algebra ℝ (DualNumber (DualNumber R)))

scoped instance (priority := high) doubleSmooth (R : Type) [CommRing R] [Algebra ℝ R] [Structure R] :
    Structure (Double R) := DualExtension.smoothStructure

open SumCode
abbrev P := coordinates.presentation
abbrev total (U : Domain) := sum (code U) P
variable (U : Domain)

def decode : Hom (Carrier P) W :=
  (transfer augmentation coordinates.equiv).toSmooth coordinates.equiv.toAlgHom
def encode : Hom W (Carrier P) := augmentation.toSmooth coordinates.equiv.symm.toAlgHom

def forward : Hom (Carrier (total U)) (Double (Carrier (code U))) :=
  copair parameter (coefficient.comp decode)

def backward : Hom (Double (Carrier (code U))) (Carrier (total U)) :=
  combine (inl _ _) ((inr _ _).comp encode)

theorem forward_parameter : (forward U).comp (inl (code U) P) = parameter :=
  copair_left _ _

theorem forward_probe : (forward U).comp (inr (code U) P) = coefficient.comp decode :=
  copair_right _ _

theorem forward_backward : (forward U).comp (backward U) = Hom.ident := by
  have h : ((forward U).comp (backward U)).comp coefficient = coefficient := by
    erw [← Hom.comp_assoc,backward,combine_coefficient,Hom.comp_assoc,forward_probe]
    apply Hom.ext
    intro x
    exact congrArg (fun y => coefficient (A := Carrier (code U)) y)
      (coordinates.equiv.apply_symm_apply x)
  apply independent
  · erw [← Hom.comp_assoc,backward,combine_parameter,forward_parameter]
    rfl
  · exact congrArg (fun k : Hom W (Double (Carrier (code U))) => k first) h
  · exact congrArg (fun k : Hom W (Double (Carrier (code U))) => k second) h

theorem backward_forward : (backward U).comp (forward U) = Hom.ident := by
  refine (SumCode.unique (inl (code U) P) (inr (code U) P) _ ?_ ?_).trans
    (SumCode.unique _ _ Hom.ident rfl rfl).symm
  · erw [← Hom.comp_assoc,forward_parameter,backward,combine_parameter]
  · have eq : (backward U).comp coefficient = (inr (code U) P).comp encode :=
      combine_coefficient _ _
    erw [← Hom.comp_assoc,forward_probe,Hom.comp_assoc,eq]
    apply Hom.ext
    intro x
    exact congrArg (fun y => inr (code U) P y) (coordinates.equiv.symm_apply_apply x)

def equivalence : Carrier (total U) ≃ Double (Carrier (code U)) where
  toFun := (forward U).toFun
  invFun := (backward U).toFun
  left_inv x := congrArg (fun f : Hom (Carrier (total U)) (Carrier (total U)) => f x)
    (backward_forward U)
  right_inv x := congrArg (fun f : Hom (Double (Carrier (code U))) (Double (Carrier (code U))) => f x)
    (forward_backward U)

open CategoryTheory
abbrev family := WeilTensor.over U augmentation coordinates
def line : (family U ⟶ FormalTangents.line) ≃ Double (Carrier (code U)) :=
  (lineEquiv _).trans (equivalence U)

def tuples (n : ℕ) : (Fin n → (family U ⟶ FormalTangents.line)) ≃ Data (Carrier (code U)) n :=
  (Equiv.piCongrRight fun _ => line U).trans packData.symm

theorem substitution {n : ℕ} (f : Operation n) (x : Fin n → (family U ⟶ FormalTangents.line)) :
    line U ((lineEquiv _).symm (act f (fun j => lineEquiv _ (x j)))) =
      act f (fun j => line U (x j)) := by
  refine (congrArg (equivalence U) ((lineEquiv (family U)).apply_symm_apply _)).trans ?_
  exact (forward U).map_act f (fun j => lineEquiv (family U) (x j))

theorem action {G : Type} [Group G] {n : ℕ} (a : Action G n) (g : G)
    (x : Fin n → (family U ⟶ FormalTangents.line)) :
    tuples U n (fun i => (lineEquiv _).symm
      (act (a.coord g i) (fun j => lineEquiv _ (x j)))) = a.move g (tuples U n x) := by
  apply packData.injective
  funext i
  simp only [tuples,Equiv.trans_apply,Equiv.piCongrRight_apply,Equiv.apply_symm_apply,
    Action.move,line,Pi.map]
  refine (congrArg (equivalence U) ((lineEquiv (family U)).apply_symm_apply _)).trans ?_
  exact (forward U).map_act (a.coord g i) (fun j => lineEquiv (family U) (x j))

variable {V : Domain}
abbrev pull (k : V ⟶ U) := smoothMap (toSite.map k).unop
abbrev along (k : V ⟶ U) := WeilTensor.change (transfer augmentation coordinates.equiv) k

private theorem dual_scalar (k : Hom A B) :
    (dual (dual k)).comp coefficient = coefficient := by
  apply Hom.ext
  intro z
  change (⟨⟨k (algebraMap ℝ A z.fst.fst),k (algebraMap ℝ A z.fst.snd)⟩,
    ⟨k (algebraMap ℝ A z.snd.fst),k (algebraMap ℝ A z.snd.snd)⟩⟩ : Double B) = _
  simp only [Hom.map_scalar]
  rfl

theorem restrict (k : V ⟶ U) :
    (forward V).comp (smoothMap (underlying.map (along U k)).unop) =
      (dual (dual (pull U k))).comp (forward U) := by
  let h : Hom (Carrier (total U)) (Carrier (total V)) :=
    smoothMap (underlying.map (along U k)).unop
  have hl : h.comp (inl (code U) P) = (inl (code V) P).comp (pull U k) :=
    congrArg (fun r => smoothMap (underlying.map r).unop)
      (WeilTensor.change_base (transfer augmentation coordinates.equiv) k)
  have hr : h.comp (inr (code U) P) = inr (code V) P :=
    congrArg (fun r => smoothMap (underlying.map r).unop)
      (WeilTensor.change_fiber (transfer augmentation coordinates.equiv) k)
  change (forward V).comp h = _
  refine (SumCode.unique (parameter.comp (pull U k)) (coefficient.comp decode)
    _ ?_ ?_).trans (SumCode.unique _ _ _ ?_ ?_).symm
  · erw [← Hom.comp_assoc,hl,Hom.comp_assoc,forward_parameter]; rfl
  · erw [← Hom.comp_assoc,hr,forward_probe]; rfl
  · erw [← Hom.comp_assoc,forward_parameter]
    apply Hom.ext
    intro x
    change (⟨⟨pull U k x,pull U k 0⟩,⟨pull U k 0,pull U k 0⟩⟩ :
      Double (Carrier (code V))) = _
    have h0 : pull U k 0 = 0 := map_zero (pull U k).toAlgHom
    rw [h0]
    rfl
  · erw [← Hom.comp_assoc,forward_probe,Hom.comp_assoc,dual_scalar]

theorem line_restrict (k : V ⟶ U) (x : family U ⟶ FormalTangents.line) :
    line V (along U k ≫ x) = dual (dual (pull U k)) (line U x) :=
  congrArg (fun h : Hom (Carrier (total U)) (Double (Carrier (code V))) =>
    h (lineEquiv (family U) x)) (restrict U k)

end Orbifolds.MixedFamilies
