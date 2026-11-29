import SquareKit.Lawvere.Congruences
import Mathlib.ModelTheory.Quotients

/-! Quotient algebras, kernels, and the two correspondence theorems. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.Lawvere.Operations
open CategoryTheory
universe u w

namespace Algebra.Congruence
variable {O : Operations.{u}} {A B C : O.Algebra.{u,w}}

@[instance_reducible] def prestructure (c : Congruence A) :
    O.language.Prestructure c.toSetoid where
  toStructure := A.action.languageStructure
  fun_equiv := c.compatible _
  rel_equiv {r} := nomatch r

@[instance_reducible] def quotientStructure (c : Congruence A) :
    O.language.Structure (Quotient c.toSetoid) :=
  @FirstOrder.Language.quotientStructure O.language A.Carrier c.toSetoid c.prestructure

private theorem funMap_mk (c : Congruence A) {n} (t : O.Op n) (x : Fin n → A.Carrier) :
    @FirstOrder.Language.Structure.funMap O.language (Quotient c.toSetoid)
      c.quotientStructure n t (fun i => Quotient.mk _ (x i)) =
      Quotient.mk _ (A.act t x) :=
  @FirstOrder.Language.funMap_quotient_mk' O.language A.Carrier c.toSetoid c.prestructure n t x

/-- All operations descend, without an inhabitance hypothesis or an arity exception. -/
def quotient (c : Congruence A) : O.Algebra.{u,w} where
  Carrier := Quotient c.toSetoid
  act := @FirstOrder.Language.Structure.funMap O.language _ c.quotientStructure
  var_act i x := by
    induction x using Quotient.induction_on_fintype_pi with
    | _ x => rw [funMap_mk, A.var_act]
  subst_act t σ x := by
    induction x using Quotient.induction_on_fintype_pi with
    | _ x => simp only [funMap_mk, A.subst_act]

def mkHom (c : Congruence A) : A ⟶ c.quotient :=
  ⟨Quotient.mk _, fun t x => (funMap_mk c t x).symm⟩

/-- The public evaluation equation, including constants and arbitrary finite tuples. -/
theorem quotient_act_mk (c : Congruence A) {n} (t : O.Op n) (x : Fin n → A.Carrier) :
    c.quotient.act t (fun i => c.mkHom.toFun (x i)) = c.mkHom.toFun (A.act t x) :=
  funMap_mk c t x

@[simp] theorem mk_eq_mk (c : Congruence A) (x y : A.Carrier) :
    c.mkHom.toFun x = c.mkHom.toFun y ↔ c.r x y := Quotient.eq

theorem mk_surjective (c : Congruence A) : Function.Surjective c.mkHom.toFun :=
  Quotient.mk_surjective

@[simp] theorem kernel_mk (c : Congruence A) : kernel c.mkHom = c :=
  ext (fun _ _ => Quotient.eq)

/-- Descent of a homomorphism whose kernel contains the congruence. -/
def lift (c : Congruence A) (f : A ⟶ B) (h : c ≤ kernel f) : c.quotient ⟶ B where
  toFun := Quotient.lift f.toFun (fun _ _ hxy => h hxy)
  map_act t x := by
    induction x using Quotient.induction_on_fintype_pi with
    | _ x =>
      exact (congrArg (Quotient.lift f.toFun (fun _ _ hxy => h hxy))
        (c.quotient_act_mk t x)).trans (f.map_act t x)

@[simp] theorem lift_mk (c : Congruence A) (f : A ⟶ B) (h : c ≤ kernel f) (x : A.Carrier) :
    (c.lift f h).toFun (c.mkHom.toFun x) = f.toFun x := rfl

@[simp] theorem mk_lift (c : Congruence A) (f : A ⟶ B) (h : c ≤ kernel f) :
    c.mkHom ≫ c.lift f h = f := rfl

theorem lift_unique (c : Congruence A) (f : A ⟶ B) (h : c ≤ kernel f)
    (g : c.quotient ⟶ B) (hg : c.mkHom ≫ g = f) : g = c.lift f h := by
  apply Hom.ext
  funext x
  induction x using Quotient.inductionOn with
  | _ x => exact congrArg (fun k => k.toFun x) hg

theorem hom_ext (c : Congruence A) {f g : c.quotient ⟶ B}
    (h : c.mkHom ≫ f = c.mkHom ≫ g) : f = g := by
  apply Hom.ext
  funext x
  obtain ⟨x, rfl⟩ := c.mk_surjective x
  exact congrArg (fun k => k.toFun x) h

/-- Relation inclusion orders quotients from finer to coarser. -/
def factor {c d : Congruence A} (h : c ≤ d) : c.quotient ⟶ d.quotient :=
  c.lift d.mkHom (by rwa [kernel_mk])

@[simp] theorem factor_mk {c d : Congruence A} (h : c ≤ d) (x : A.Carrier) :
    (factor h).toFun (c.mkHom.toFun x) = d.mkHom.toFun x := rfl

theorem le_iff_factor (c d : Congruence A) :
    c ≤ d ↔ ∃ f : c.quotient ⟶ d.quotient, c.mkHom ≫ f = d.mkHom := by
  constructor
  · intro h
    exact ⟨factor h, rfl⟩
  · rintro ⟨f, hf⟩ x y hxy
    apply (d.mk_eq_mk x y).1
    rw [← congrArg (fun k => k.toFun x) hf, ← congrArg (fun k => k.toFun y) hf]
    exact congrArg f.toFun (Quotient.sound hxy)

/-- First isomorphism theorem for a surjective homomorphism. -/
noncomputable def quotientKernelIso (f : A ⟶ B) (hf : Function.Surjective f.toFun) :
    (kernel f).quotient ≅ B :=
  ((kernel f).lift f le_rfl).isoOfBijective
    (Setoid.quotientKerEquivOfSurjective f.toFun hf).bijective

@[simp] theorem quotientKernelIso_mk (f : A ⟶ B) (hf : Function.Surjective f.toFun)
    (x : A.Carrier) :
    (quotientKernelIso f hf).hom.toFun ((kernel f).mkHom.toFun x) = f.toFun x := rfl

theorem quotientKernelIso_inv_comp (f : A ⟶ B) (hf : Function.Surjective f.toFun) :
    f ≫ (quotientKernelIso f hf).inv = (kernel f).mkHom :=
  (congrArg (fun k => k ≫ (quotientKernelIso f hf).inv)
    (show (kernel f).mkHom ≫ (quotientKernelIso f hf).hom = f from rfl).symm).trans (by simp)

/-- A surjective quotient factors through another homomorphism exactly by kernel inclusion. -/
theorem kernel_le_iff_factor (f : A ⟶ B) (hf : Function.Surjective f.toFun) (g : A ⟶ C) :
    kernel f ≤ kernel g ↔ ∃ h : B ⟶ C, f ≫ h = g := by
  constructor
  · intro h
    refine ⟨(quotientKernelIso f hf).inv ≫ (kernel f).lift g h, ?_⟩
    rw [← Category.assoc, quotientKernelIso_inv_comp, mk_lift]
  · rintro ⟨h, he⟩ x y hxy
    change g.toFun x = g.toFun y
    rw [← congrArg (fun k => k.toFun x) he, ← congrArg (fun k => k.toFun y) he]
    exact congrArg h.toFun hxy

/-- First isomorphism theorem for an arbitrary homomorphism, with its actual image. -/
noncomputable def quotientKernelRangeIso (f : A ⟶ B) :
    (kernel f).quotient ≅ Subalgebra.algebra f.range := by
  let g := (kernel f).lift f.toRange (fun _ _ h => Subtype.ext h)
  apply g.isoOfBijective
  constructor
  · intro x y h
    have he (z) : (g.toFun z).1 = Setoid.kerLift f.toFun z :=
      Quotient.inductionOn z (fun _ => rfl)
    apply Setoid.kerLift_injective f.toFun
    rw [← he x, ← he y]
    exact congrArg Subtype.val h
  · intro y
    obtain ⟨x, hx⟩ := (f.mem_range y.1).1 y.property
    exact ⟨(kernel f).mkHom.toFun x, Subtype.ext hx⟩

@[simp] theorem quotientKernelRangeIso_mk (f : A ⟶ B) (x : A.Carrier) :
    ((quotientKernelRangeIso f).hom.toFun ((kernel f).mkHom.toFun x)).1 = f.toFun x := rfl

/-- Surjective quotients with the same kernel are isomorphic over their source. -/
noncomputable def isoOfKernelEq (f : A ⟶ B) (g : A ⟶ C)
    (hf : Function.Surjective f.toFun) (hg : Function.Surjective g.toFun)
    (h : kernel f = kernel g) : B ≅ C :=
  (quotientKernelIso f hf).symm ≪≫
    (eqToIso (congrArg quotient h)) ≪≫ quotientKernelIso g hg

theorem mk_eqToIso {c d : Congruence A} (h : c = d) :
    c.mkHom ≫ (eqToIso (congrArg quotient h)).hom = d.mkHom := by
  cases h
  rfl

theorem isoOfKernelEq_comm (f : A ⟶ B) (g : A ⟶ C)
    (hf : Function.Surjective f.toFun) (hg : Function.Surjective g.toFun)
    (h : kernel f = kernel g) : f ≫ (isoOfKernelEq f g hf hg h).hom = g := by
  have hq := mk_eqToIso h
  have hf' : (kernel f).mkHom ≫ (quotientKernelIso f hf).hom = f := rfl
  have hi : f ≫ (quotientKernelIso f hf).inv = (kernel f).mkHom :=
    (congrArg (fun k => k ≫ (quotientKernelIso f hf).inv) hf'.symm).trans (by simp)
  change f ≫ ((quotientKernelIso f hf).inv ≫
    (eqToIso (congrArg quotient h)).hom ≫ (quotientKernelIso g hg).hom) = g
  rw [← Category.assoc, ← Category.assoc, hi, hq]
  rfl

theorem surjective_hom_ext (f : A ⟶ B) (hf : Function.Surjective f.toFun)
    {g h : B ⟶ C} (e : f ≫ g = f ≫ h) : g = h := by
  apply Hom.ext
  funext y
  obtain ⟨x, rfl⟩ := hf y
  exact congrArg (fun k => k.toFun x) e

theorem kernel_eq_iff_iso (f : A ⟶ B) (g : A ⟶ C)
    (hf : Function.Surjective f.toFun) (hg : Function.Surjective g.toFun) :
    kernel f = kernel g ↔ ∃ e : B ≅ C, f ≫ e.hom = g := by
  constructor
  · intro h
    exact ⟨isoOfKernelEq f g hf hg h, isoOfKernelEq_comm f g hf hg h⟩
  · rintro ⟨e, he⟩
    apply ext
    intro x y
    change f.toFun x = f.toFun y ↔ g.toFun x = g.toFun y
    rw [← congrArg (fun k => k.toFun x) he, ← congrArg (fun k => k.toFun y) he]
    exact (carrierEquiv e).injective.eq_iff.symm

/-- Quotient transport follows the supplied carrier isomorphism on representatives. -/
noncomputable def quotientIso (e : A ≅ B) (c : Congruence A) :
    c.quotient ≅ (orderIso e c).quotient := by
  let d := orderIso e c
  let h : c ≤ kernel (e.hom ≫ d.mkHom) :=
    fun x y hxy => (d.mk_eq_mk _ _).2 ((orderIso_rel e c x y).2 hxy)
  let f := c.lift (e.hom ≫ d.mkHom) h
  apply f.isoOfBijective
  let E : Quotient c.toSetoid ≃ Quotient d.toSetoid :=
    Quotient.congr (carrierEquiv e) (fun x y => (orderIso_rel e c x y).symm)
  have he : f.toFun = E := funext (fun x => Quotient.inductionOn x (fun _ => rfl))
  rw [he]
  exact E.bijective

@[simp] theorem quotientIso_mk (e : A ≅ B) (c : Congruence A) (x : A.Carrier) :
    (quotientIso e c).hom.toFun (c.mkHom.toFun x) =
      (orderIso e c).mkHom.toFun (e.hom.toFun x) := rfl

/-- Saturation is a condition on a subalgebra, distinct from congruence inclusion. -/
def Saturated (c : Congruence A) (S : A.Subalgebra) : Prop :=
  ∀ ⦃x y⦄, c.r x y → x ∈ S → y ∈ S

def saturate (c : Congruence A) (S : A.Subalgebra) : A.Subalgebra :=
  Subalgebra.comap c.mkHom (Subalgebra.map c.mkHom S)

theorem le_saturate (c : Congruence A) (S : A.Subalgebra) : S ≤ c.saturate S :=
  fun _ hx => ⟨_, hx, rfl⟩

theorem saturated_saturate (c : Congruence A) (S : A.Subalgebra) :
    c.Saturated (c.saturate S) := by
  rintro x y hxy ⟨z, hz, he⟩
  exact ⟨z, hz, he.trans (Quotient.sound hxy)⟩

theorem saturated_iff_saturate_eq (c : Congruence A) (S : A.Subalgebra) :
    c.Saturated S ↔ c.saturate S = S := by
  constructor
  · intro hs
    apply le_antisymm
    · rintro y ⟨x, hx, he⟩
      exact hs (Quotient.exact he) hx
    · exact c.le_saturate S
  · intro he x y hxy hx
    have hm : y ∈ c.saturate S := ⟨x, hx, Quotient.sound hxy⟩
    rwa [he] at hm

abbrev SaturatedSubalgebra (c : Congruence A) := {S : A.Subalgebra // c.Saturated S}

/-- Quotient subalgebras correspond to saturated subalgebras by preimage and image. -/
def subalgebraCorrespondence (c : Congruence A) :
    c.quotient.Subalgebra ≃o c.SaturatedSubalgebra where
  toFun S := ⟨Subalgebra.comap c.mkHom S, fun x y h hx => by
    change c.mkHom.toFun y ∈ S
    rw [← (c.mk_eq_mk x y).2 h]
    exact hx⟩
  invFun S := Subalgebra.map c.mkHom S.val
  left_inv S := Action.Subalgebra.map_comap_of_surjective
    (A := A.action) (B := c.quotient.action) c.mkHom c.mk_surjective S
  right_inv S := Subtype.ext ((c.saturated_iff_saturate_eq S.val).1 S.property)
  map_rel_iff' := by
    intro S T
    constructor
    · intro h y hy
      obtain ⟨x, rfl⟩ := c.mk_surjective y
      exact h hy
    · exact fun h _ hx => h hx

@[simp] theorem mem_subalgebraCorrespondence (c : Congruence A)
    (S : c.quotient.Subalgebra) (x : A.Carrier) :
    x ∈ (c.subalgebraCorrespondence S).val ↔ c.mkHom.toFun x ∈ S := Iff.rfl

/-- Saturation is a closure operation; its fixed points inherit a complete lattice. -/
def saturationInsertion (c : Congruence A) :
    GaloisInsertion (fun S => (⟨c.saturate S, c.saturated_saturate S⟩ :
      c.SaturatedSubalgebra)) Subtype.val where
  choice S h := ⟨S, (c.saturated_iff_saturate_eq S).2 (le_antisymm h (c.le_saturate S))⟩
  gc S T := by
    constructor
    · exact fun h => (c.le_saturate S).trans h
    · intro h y hy
      obtain ⟨x, hx, he⟩ := hy
      exact T.property (Quotient.exact he) (h hx)
  le_l_u S := c.le_saturate S.val
  choice_eq S h := Subtype.ext (le_antisymm h (c.le_saturate S)).symm

instance (c : Congruence A) : CompleteLattice c.SaturatedSubalgebra :=
  c.saturationInsertion.liftCompleteLattice

/-- Saturated joins close the ambient generated join under the congruence as well. -/
theorem saturated_sSup_val (c : Congruence A) (S : Set c.SaturatedSubalgebra) :
    (sSup S).val = c.saturate (sSup (Subtype.val '' S)) := rfl

theorem saturated_sInf_val (c : Congruence A) (S : Set c.SaturatedSubalgebra) :
    (sInf S).val = sInf (Subtype.val '' S) := rfl

def descend (c d : Congruence A) (h : c ≤ d) : Congruence c.quotient where
  toSetoid := Setoid.correspondence c.toSetoid ⟨d.toSetoid, h⟩
  compatible t x y hxy := by
    induction x using Quotient.induction_on_fintype_pi with
    | _ x =>
      induction y using Quotient.induction_on_fintype_pi with
      | _ y =>
        change (Setoid.correspondence c.toSetoid ⟨d.toSetoid, h⟩).r
          (c.quotient.act t (fun i => c.mkHom.toFun (x i)))
          (c.quotient.act t (fun i => c.mkHom.toFun (y i)))
        rw [c.quotient_act_mk, c.quotient_act_mk]
        exact d.compatible t x y hxy

@[simp] theorem descend_mk (c d : Congruence A) (h : c ≤ d) (x y : A.Carrier) :
    (c.descend d h).r (c.mkHom.toFun x) (c.mkHom.toFun y) ↔ d.r x y := Iff.rfl

/-- Congruences on a quotient correspond to the interval above its kernel. -/
def congruenceCorrespondence (c : Congruence A) :
    Congruence c.quotient ≃o Set.Ici c where
  toFun d := ⟨comap c.mkHom d, fun x y h => by
    change d.r (c.mkHom.toFun x) (c.mkHom.toFun y)
    rw [(c.mk_eq_mk x y).2 h]⟩
  invFun d := c.descend d.val d.property
  left_inv d := ext (fun x y =>
    Quotient.inductionOn₂ x y (fun _ _ => Iff.rfl))
  right_inv d := Subtype.ext (ext (fun _ _ => Iff.rfl))
  map_rel_iff' := by
    intro d e
    constructor
    · intro h x y
      exact Quotient.inductionOn₂ x y (fun _ _ hxy => h hxy)
    · exact fun h _ _ hxy => h hxy

@[simp] theorem congruenceCorrespondence_rel (c : Congruence A)
    (d : Congruence c.quotient) (x y : A.Carrier) :
    (c.congruenceCorrespondence d).val.r x y ↔
      d.r (c.mkHom.toFun x) (c.mkHom.toFun y) := Iff.rfl

end Algebra.Congruence

namespace Action.Congruence
variable {O : Operations.{u}} {X : Type w} {A : Action O X}

def quotientAction (c : A.Congruence) : Action O (Quotient (setoid c)) := c.quotient.action
def quotientMap (c : A.Congruence) : X → Quotient (setoid c) := c.mkHom.toFun

def Saturated (c : A.Congruence) (S : A.Subalgebra) : Prop :=
  ∀ ⦃x y : X⦄, rel c x y → x ∈ S → y ∈ S

/-- Forward the shared saturation lattice through the carrier-typed predicate. -/
instance (c : A.Congruence) :
    CompleteLattice {S : A.Subalgebra // Saturated c S} :=
  inferInstanceAs (CompleteLattice (Algebra.Congruence.SaturatedSubalgebra c))

def subalgebraCorrespondence (c : A.Congruence) :
    (quotientAction c).Subalgebra ≃o {S : A.Subalgebra // Saturated c S} :=
  Algebra.Congruence.subalgebraCorrespondence c

def congruenceCorrespondence (c : A.Congruence) :
    (quotientAction c).Congruence ≃o Set.Ici c := Algebra.Congruence.congruenceCorrespondence c

@[simp] theorem quotientMap_eq (c : A.Congruence) (x y : X) :
    quotientMap c x = quotientMap c y ↔ rel c x y := c.mk_eq_mk x y

theorem quotient_evaluation (c : A.Congruence) {n} (t : O.Op n) (x : Fin n → X) :
    (quotientAction c).act t (fun i => quotientMap c (x i)) =
      quotientMap c (A.act t x) := c.quotient_act_mk t x

end Action.Congruence
end SquareKit.Lawvere.Operations
