import SquareKit.Lawvere.Recovery
import Mathlib.ModelTheory.Substructures

/-! Subalgebras on a specified carrier, using Mathlib's generated-substructure lattice. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.Lawvere.Operations
open CategoryTheory
universe u w

/-- The relation-free language containing every operation of the clone. -/
def language (O : Operations.{u}) : FirstOrder.Language.{u, 0} where
  Functions := O.Op
  Relations _ := Empty

namespace Action
variable {O : Operations.{u}} {X Y : Type w}

/-- The carrier is exposed here so ordinary scalar instances remain inferable. -/
@[instance_reducible] def languageStructure (A : Action O X) : O.language.Structure X where
  funMap := A.act
  RelMap r := nomatch r

/-- A subset closed under every operation, including constants. -/
abbrev Subalgebra (A : Action O X) :=
  @FirstOrder.Language.Substructure O.language X A.languageStructure

namespace Subalgebra
variable {A : Action O X} {B : Action O Y}

def ofClosed (s : Set X)
    (h : ∀ {n} (t : O.Op n) (x : Fin n → X), (∀ i, x i ∈ s) → A.act t x ∈ s) :
    A.Subalgebra := by
  letI := A.languageStructure
  exact ⟨s, h⟩

theorem act_mem (S : A.Subalgebra) {n} (t : O.Op n)
    (x : Fin n → X) (hx : ∀ i, x i ∈ S) : A.act t x ∈ S := by
  let := A.languageStructure
  exact S.fun_mem t x hx

theorem constant_mem (S : A.Subalgebra) (t : O.Op 0) :
    A.act t Fin.elim0 ∈ S :=
  act_mem S t _ (fun i => i.elim0)

/-- The smallest subalgebra containing the given subset. -/
def closure (A : Action O X) (s : Set X) : A.Subalgebra :=
  @FirstOrder.Language.Substructure.closure O.language X A.languageStructure s

theorem subset_closure (s : Set X) : s ⊆ closure A s := by
  let := A.languageStructure
  exact FirstOrder.Language.Substructure.subset_closure

@[simp] theorem closure_le (s : Set X) (S : A.Subalgebra) :
    closure A s ≤ S ↔ s ⊆ S := by
  let := A.languageStructure
  exact FirstOrder.Language.Substructure.closure_le

@[simp] theorem closure_coe (S : A.Subalgebra) : closure A (S : Set X) = S := by
  let := A.languageStructure
  exact FirstOrder.Language.Substructure.closure_eq S

@[simp] theorem closure_empty : closure A ∅ = ⊥ := by
  let := A.languageStructure
  exact FirstOrder.Language.Substructure.closure_empty

@[simp] theorem mem_sInf (C : Set A.Subalgebra) (x : X) :
    x ∈ sInf C ↔ ∀ S ∈ C, x ∈ S := by
  let := A.languageStructure
  exact FirstOrder.Language.Substructure.mem_sInf

theorem iSup_eq_closure {ι : Sort*} (S : ι → A.Subalgebra) :
    ⨆ i, S i = closure A (⋃ i, (S i : Set X)) := by
  let := A.languageStructure
  exact FirstOrder.Language.Substructure.iSup_eq_closure S

theorem sSup_eq_closure (S : Set A.Subalgebra) :
    sSup S = closure A (⋃ s ∈ S, (s : Set X)) := by
  rw [sSup_eq_iSup']
  simpa only [Set.iUnion_subtype] using iSup_eq_closure (fun s : S => s.val)

/-- Homomorphism adapter; clients need no first-order instances. -/
def languageHom (f : A.algebra ⟶ B.algebra) :
    @FirstOrder.Language.Hom O.language X Y A.languageStructure B.languageStructure := by
  letI := A.languageStructure
  letI := B.languageStructure
  exact ⟨f.toFun, f.map_act, fun r => nomatch r⟩

def map (f : A.algebra ⟶ B.algebra) (S : A.Subalgebra) : B.Subalgebra :=
  @FirstOrder.Language.Substructure.map O.language X Y A.languageStructure B.languageStructure
    (languageHom f) S

def comap (f : A.algebra ⟶ B.algebra) (S : B.Subalgebra) : A.Subalgebra :=
  @FirstOrder.Language.Substructure.comap O.language X Y A.languageStructure B.languageStructure
    (languageHom f) S

@[simp] theorem mem_map (f : A.algebra ⟶ B.algebra) (S : A.Subalgebra) (y : Y) :
    y ∈ map f S ↔ ∃ x ∈ S, f.toFun x = y := Iff.rfl

@[simp] theorem mem_comap (f : A.algebra ⟶ B.algebra) (S : B.Subalgebra) (x : X) :
    x ∈ comap f S ↔ f.toFun x ∈ S := Iff.rfl

theorem gc_map_comap (f : A.algebra ⟶ B.algebra) :
    GaloisConnection (map f) (comap f) := by
  let := A.languageStructure
  let := B.languageStructure
  exact FirstOrder.Language.Substructure.gc_map_comap (languageHom f)

theorem map_comap_of_surjective (f : A.algebra ⟶ B.algebra)
    (hf : Function.Surjective f.toFun) (S : B.Subalgebra) :
    map f (comap f S) = S := by
  let := A.languageStructure
  let := B.languageStructure
  exact FirstOrder.Language.Substructure.map_comap_eq_of_surjective
    (f := languageHom f) hf S

theorem comap_map_of_injective (f : A.algebra ⟶ B.algebra)
    (hf : Function.Injective f.toFun) (S : A.Subalgebra) :
    comap f (map f S) = S := by
  let := A.languageStructure
  let := B.languageStructure
  exact FirstOrder.Language.Substructure.comap_map_eq_of_injective
    (f := languageHom f) hf S

def algebra (S : A.Subalgebra) : O.Algebra.{u,w} where
  Carrier := S
  act t x := ⟨A.act t (fun i => x i), act_mem S t _ (fun i => (x i).property)⟩
  var_act i x := Subtype.ext (A.var_act i (fun j => x j))
  subst_act t σ x := Subtype.ext (A.subst_act t σ (fun j => x j))

def subtype (S : A.Subalgebra) : algebra S ⟶ A.algebra :=
  ⟨Subtype.val, fun _ _ => rfl⟩

def inclusion {S T : A.Subalgebra} (h : S ≤ T) : algebra S ⟶ algebra T :=
  ⟨fun x => ⟨x.1, h x.property⟩, fun _ _ => rfl⟩

/-- Algebra isomorphisms transport the actual subsets. -/
def orderIso (e : A.algebra ≅ B.algebra) : A.Subalgebra ≃o B.Subalgebra where
  toFun := comap e.inv
  invFun := comap e.hom
  left_inv S := by
    apply SetLike.ext
    intro x
    change e.inv.toFun (e.hom.toFun x) ∈ S ↔ x ∈ S
    rw [show e.inv.toFun (e.hom.toFun x) = x from
      congrArg (fun f => f.toFun x) e.hom_inv_id]
  right_inv S := by
    apply SetLike.ext
    intro x
    change e.hom.toFun (e.inv.toFun x) ∈ S ↔ x ∈ S
    rw [show e.hom.toFun (e.inv.toFun x) = x from
      congrArg (fun f => f.toFun x) e.inv_hom_id]
  map_rel_iff' := by
    intro S T
    change comap e.inv S ≤ comap e.inv T ↔ S ≤ T
    constructor
    · intro h x hx
      have he : e.inv.toFun (e.hom.toFun x) = x :=
        congrArg (fun f => f.toFun x) e.hom_inv_id
      have hx' : e.inv.toFun (e.hom.toFun x) ∈ S := he.symm ▸ hx
      have hy := h (x := e.hom.toFun x) hx'
      change e.inv.toFun (e.hom.toFun x) ∈ T at hy
      exact he ▸ hy
    · intro h
      exact (gc_map_comap e.inv).monotone_u h

@[simp] theorem mem_orderIso (e : A.algebra ≅ B.algebra) (S : A.Subalgebra) (x : X) :
    e.hom.toFun x ∈ orderIso e S ↔ x ∈ S := by
  change e.inv.toFun (e.hom.toFun x) ∈ S ↔ x ∈ S
  rw [show e.inv.toFun (e.hom.toFun x) = x from
    congrArg (fun f => f.toFun x) e.hom_inv_id]

@[simp] theorem orderIso_refl (S : A.Subalgebra) :
    orderIso (Iso.refl A.algebra) S = S :=
  SetLike.ext (fun _ => Iff.rfl)

theorem orderIso_trans {Z : Type w} {C : Action O Z}
    (e : A.algebra ≅ B.algebra) (f : B.algebra ≅ C.algebra) (S : A.Subalgebra) :
    orderIso (e ≪≫ f) S = orderIso f (orderIso e S) :=
  SetLike.ext (fun _ => Iff.rfl)

end Subalgebra
end Action

namespace Algebra
variable {O : Operations.{u}} {A B C : O.Algebra.{u,w}}

@[simp] theorem Hom.comp_apply (f : A ⟶ B) (g : B ⟶ C) (x : A.Carrier) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

@[simp] theorem Hom.id_apply (x : A.Carrier) : (𝟙 A : A ⟶ A).toFun x = x := rfl

/-- The carrier equivalence of an algebra isomorphism. -/
def carrierEquiv (e : A ≅ B) : A.Carrier ≃ B.Carrier where
  toFun := e.hom.toFun
  invFun := e.inv.toFun
  left_inv x := congrArg (fun f => f.toFun x) e.hom_inv_id
  right_inv x := congrArg (fun f => f.toFun x) e.inv_hom_id

@[simp] theorem carrierEquiv_apply (e : A ≅ B) (x : A.Carrier) :
    carrierEquiv e x = e.hom.toFun x := rfl

abbrev Subalgebra (A : O.Algebra.{u,w}) := A.action.Subalgebra

namespace Subalgebra
abbrev map (f : A ⟶ B) (S : A.Subalgebra) : B.Subalgebra :=
  Action.Subalgebra.map (A := A.action) (B := B.action) f S
abbrev comap (f : A ⟶ B) (S : B.Subalgebra) : A.Subalgebra :=
  Action.Subalgebra.comap (A := A.action) (B := B.action) f S
abbrev closure (A : O.Algebra.{u,w}) (s : Set A.Carrier) : A.Subalgebra :=
  Action.Subalgebra.closure A.action s
abbrev algebra (S : A.Subalgebra) : O.Algebra.{u,w} :=
  Action.Subalgebra.algebra (A := A.action) S
abbrev subtype (S : A.Subalgebra) : S.algebra ⟶ A :=
  Action.Subalgebra.subtype (A := A.action) S
abbrev orderIso (e : A ≅ B) : A.Subalgebra ≃o B.Subalgebra :=
  Action.Subalgebra.orderIso (A := A.action) (B := B.action) e

def transport {X : Type w} (e : A.Carrier ≃ X) :
    A.Subalgebra ≃o (A.transport e).Subalgebra :=
  orderIso (A.transportIso e)

@[simp] theorem mem_transport {X : Type w} (e : A.Carrier ≃ X)
    (S : A.Subalgebra) (x : A.Carrier) :
    e x ∈ transport e S ↔ x ∈ S :=
  Action.Subalgebra.mem_orderIso (A := A.action) (B := (A.transport e).action)
    (A.transportIso e) S x

@[simp] theorem transport_refl (S : A.Subalgebra) : transport (Equiv.refl _) S = S :=
  SetLike.ext (fun _ => Iff.rfl)

theorem transport_trans {X Y : Type w} (e : A.Carrier ≃ X) (f : X ≃ Y)
    (S : A.Subalgebra) : transport f (transport e S) = transport (e.trans f) S :=
  SetLike.ext (fun _ => Iff.rfl)
end Subalgebra

/-- The range is a subalgebra, even for an empty domain. -/
def Hom.range (f : A ⟶ B) : B.Subalgebra :=
  Action.Subalgebra.map (A := A.action) (B := B.action) f ⊤

@[simp] theorem Hom.mem_range (f : A ⟶ B) (y : B.Carrier) :
    y ∈ f.range ↔ ∃ x, f.toFun x = y := by
  change (∃ x, x ∈ (⊤ : A.Subalgebra) ∧ f.toFun x = y) ↔ _
  simp

def Hom.toRange (f : A ⟶ B) : A ⟶ Action.Subalgebra.algebra f.range where
  toFun x := ⟨f.toFun x, (f.mem_range _).2 ⟨x, rfl⟩⟩
  map_act t x := Subtype.ext (f.map_act t x)

/-- A bijective operation homomorphism has an operation-preserving inverse. -/
noncomputable def Hom.isoOfBijective (f : A ⟶ B) (hf : Function.Bijective f.toFun) :
    A ≅ B := by
  let e := Equiv.ofBijective f.toFun hf
  let g : B ⟶ A :=
    { toFun := e.symm
      map_act t x := by
        apply hf.1
        change e (e.symm (B.act t x)) = f.toFun (A.act t (fun i => e.symm (x i)))
        rw [e.apply_symm_apply, f.map_act]
        exact congrArg (B.act t) (funext (fun i => (e.apply_symm_apply (x i)).symm)) }
  exact
    { hom := f
      inv := g
      hom_inv_id := Hom.ext (funext e.symm_apply_apply)
      inv_hom_id := Hom.ext (funext e.apply_symm_apply) }

noncomputable def Hom.rangeIso (f : A ⟶ B) (hf : Function.Injective f.toFun) :
    A ≅ Action.Subalgebra.algebra f.range :=
  f.toRange.isoOfBijective
    ⟨fun _ _ h => hf (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := (f.mem_range y.1).1 y.property
      exact ⟨x, Subtype.ext hx⟩⟩

/-- The product used by relation subalgebras. -/
def product (A B : O.Algebra.{u,w}) : O.Algebra.{u,w} where
  Carrier := A.Carrier × B.Carrier
  act t x := (A.act t (fun i => (x i).1), B.act t (fun i => (x i).2))
  var_act i x := Prod.ext (A.var_act i (fun j => (x j).1)) (B.var_act i (fun j => (x j).2))
  subst_act t σ x :=
    Prod.ext (A.subst_act t σ (fun j => (x j).1)) (B.subst_act t σ (fun j => (x j).2))

def productFst (A B : O.Algebra.{u,w}) : product A B ⟶ A :=
  ⟨Prod.fst, fun _ _ => rfl⟩

def productSnd (A B : O.Algebra.{u,w}) : product A B ⟶ B :=
  ⟨Prod.snd, fun _ _ => rfl⟩

def pair (f : C ⟶ A) (g : C ⟶ B) : C ⟶ product A B :=
  ⟨fun x => (f.toFun x, g.toFun x), fun t x => Prod.ext (f.map_act t x) (g.map_act t x)⟩

end Algebra
end SquareKit.Lawvere.Operations
