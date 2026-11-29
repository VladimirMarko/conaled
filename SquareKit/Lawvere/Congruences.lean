import SquareKit.Lawvere.Subalgebras
import Mathlib.Order.Setoid.Basic

/-! Compatible equivalence relations, their complete lattice and product-subalgebra view. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.Lawvere.Operations
open CategoryTheory
universe u w

namespace Algebra
variable {O : Operations.{u}}

/-- An equivalence relation compatible with every finite-arity operation. -/
structure Congruence (A : O.Algebra.{u,w}) extends Setoid A.Carrier where
  compatible : ∀ {n} (t : O.Op n) (x y : Fin n → A.Carrier),
    (∀ i, r (x i) (y i)) → r (A.act t x) (A.act t y)

namespace Congruence
variable {A B C : O.Algebra.{u,w}}

theorem toSetoid_injective : Function.Injective (toSetoid (A := A)) := by
  intro c d h
  cases c
  cases d
  cases h
  rfl

@[ext] theorem ext {c d : Congruence A}
    (h : ∀ x y, c.r x y ↔ d.r x y) : c = d :=
  toSetoid_injective (Setoid.ext h)

instance : PartialOrder (Congruence A) :=
  PartialOrder.lift toSetoid toSetoid_injective

instance : InfSet (Congruence A) where
  sInf C :=
    { toSetoid := sInf (toSetoid '' C)
      compatible := by
        intro n t x y h c hc
        obtain ⟨c, hc, rfl⟩ := hc
        exact c.compatible t x y (fun i => h i c.toSetoid ⟨c, hc, rfl⟩) }

instance : CompleteLattice (Congruence A) :=
  completeLatticeOfInf _ (fun C =>
    ⟨fun c hc x y h => h c.toSetoid ⟨c, hc, rfl⟩,
      fun c hc x y h s hs => by
        obtain ⟨s, hs, rfl⟩ := hs
        exact hc hs h⟩)

@[simp] theorem sInf_rel (C : Set (Congruence A)) (x y : A.Carrier) :
    (sInf C).r x y ↔ ∀ c ∈ C, c.r x y := by
  constructor
  · intro h c hc
    exact h c.toSetoid ⟨c, hc, rfl⟩
  · rintro h s ⟨c, hc, rfl⟩
    exact h c hc

@[simp] theorem iInf_rel {ι : Sort*} (c : ι → Congruence A) (x y : A.Carrier) :
    (⨅ i, c i).r x y ↔ ∀ i, (c i).r x y := by
  rw [iInf, sInf_rel]
  simp

@[simp] theorem inf_rel (c d : Congruence A) (x y : A.Carrier) :
    (c ⊓ d).r x y ↔ c.r x y ∧ d.r x y := by
  change (sInf {c, d}).r x y ↔ _
  simp

@[simp] theorem top_rel (x y : A.Carrier) : (⊤ : Congruence A).r x y := by
  change (sInf ∅ : Congruence A).r x y
  simp

/-- Equality is compatible with any operation algebra. -/
def diagonal (A : O.Algebra.{u,w}) : Congruence A where
  toSetoid := ⊥
  compatible t _ _ h := congrArg (A.act t) (funext h)

@[simp] theorem bot_rel (x y : A.Carrier) : (⊥ : Congruence A).r x y ↔ x = y :=
  ⟨fun h => (bot_le : (⊥ : Congruence A) ≤ diagonal A) h,
    fun h => h ▸ (⊥ : Congruence A).refl x⟩

/-- The least compatible equivalence relation containing a raw binary relation. -/
def generated (r : A.Carrier → A.Carrier → Prop) : Congruence A :=
  sInf {c | ∀ x y, r x y → c.r x y}

theorem le_generated (r : A.Carrier → A.Carrier → Prop) {x y} (h : r x y) :
    (generated r).r x y :=
  (sInf_rel _ _ _).2 (fun _ hc => hc x y h)

@[simp] theorem generated_le (r : A.Carrier → A.Carrier → Prop) (c : Congruence A) :
    generated r ≤ c ↔ ∀ x y, r x y → c.r x y :=
  ⟨fun h _ _ hr => h (le_generated r hr), fun h => sInf_le h⟩

theorem sSup_eq_generated (C : Set (Congruence A)) :
    sSup C = generated (fun x y => ∃ c ∈ C, c.r x y) := by
  apply le_antisymm
  · exact sSup_le (fun c hc _ _ h => le_generated _ ⟨c, hc, h⟩)
  · exact (generated_le _ _).2 (fun _ _ ⟨c, hc, h⟩ => le_sSup hc h)

/-- Relation preimage along a homomorphism. -/
def comap (f : A ⟶ B) (c : Congruence B) : Congruence A where
  toSetoid := c.toSetoid.comap f.toFun
  compatible t x y h := by
    change c.r (f.toFun (A.act t x)) (f.toFun (A.act t y))
    rw [f.map_act, f.map_act]
    exact c.compatible t _ _ h

@[simp] theorem comap_rel (f : A ⟶ B) (c : Congruence B) (x y : A.Carrier) :
    (comap f c).r x y ↔ c.r (f.toFun x) (f.toFun y) := Iff.rfl

@[simp] theorem comap_id (c : Congruence A) : comap (𝟙 A) c = c := ext (fun _ _ => Iff.rfl)

theorem comap_comp (f : A ⟶ B) (g : B ⟶ C) (c : Congruence C) :
    comap f (comap g c) = comap (f ≫ g) c := ext (fun _ _ => Iff.rfl)

def kernel (f : A ⟶ B) : Congruence A where
  toSetoid := Setoid.ker f.toFun
  compatible t x y h := by
    change f.toFun (A.act t x) = f.toFun (A.act t y)
    rw [f.map_act, f.map_act, funext h]

@[simp] theorem kernel_rel (f : A ⟶ B) (x y : A.Carrier) :
    (kernel f).r x y ↔ f.toFun x = f.toFun y := Iff.rfl

/-- Isomorphisms transport the relation on elements, not just the lattice. -/
def orderIso (e : A ≅ B) : Congruence A ≃o Congruence B where
  toFun := comap e.inv
  invFun := comap e.hom
  left_inv c := by
    rw [comap_comp, e.hom_inv_id, comap_id]
  right_inv c := by
    rw [comap_comp, e.inv_hom_id, comap_id]
  map_rel_iff' := by
    intro c d
    constructor
    · intro h x y hxy
      have hx : e.inv.toFun (e.hom.toFun x) = x :=
        congrArg (fun f => f.toFun x) e.hom_inv_id
      have hy : e.inv.toFun (e.hom.toFun y) = y :=
        congrArg (fun f => f.toFun y) e.hom_inv_id
      have h' : c.r (e.inv.toFun (e.hom.toFun x)) (e.inv.toFun (e.hom.toFun y)) := by
        rwa [hx, hy]
      have := h h'
      change d.r (e.inv.toFun (e.hom.toFun x)) (e.inv.toFun (e.hom.toFun y)) at this
      simpa only [hx, hy] using this
    · exact fun h _ _ hxy => h hxy

@[simp] theorem orderIso_rel (e : A ≅ B) (c : Congruence A) (x y : A.Carrier) :
    (orderIso e c).r (e.hom.toFun x) (e.hom.toFun y) ↔ c.r x y := by
  change c.r (e.inv.toFun (e.hom.toFun x)) (e.inv.toFun (e.hom.toFun y)) ↔ _
  rw [show e.inv.toFun (e.hom.toFun x) = x from congrArg (fun f => f.toFun x) e.hom_inv_id,
    show e.inv.toFun (e.hom.toFun y) = y from congrArg (fun f => f.toFun y) e.hom_inv_id]

@[simp] theorem orderIso_refl (c : Congruence A) : orderIso (Iso.refl A) c = c :=
  ext (fun _ _ => Iff.rfl)

theorem orderIso_trans (e : A ≅ B) (f : B ≅ C) (c : Congruence A) :
    orderIso (e ≪≫ f) c = orderIso f (orderIso e c) :=
  ext (fun _ _ => Iff.rfl)

def transport {X : Type w} (e : A.Carrier ≃ X) :
    Congruence A ≃o Congruence (A.transport e) := orderIso (A.transportIso e)

@[simp] theorem transport_rel {X : Type w} (e : A.Carrier ≃ X)
    (c : Congruence A) (x y : A.Carrier) :
    (transport e c).r (e x) (e y) ↔ c.r x y :=
  orderIso_rel (A.transportIso e) c x y

@[simp] theorem transport_refl (c : Congruence A) : transport (Equiv.refl _) c = c :=
  ext (fun _ _ => Iff.rfl)

theorem transport_trans {X Y : Type w} (e : A.Carrier ≃ X) (f : X ≃ Y)
    (c : Congruence A) : transport f (transport e c) = transport (e.trans f) c :=
  ext (fun _ _ => Iff.rfl)

/-- Compatibility makes the relation itself a subalgebra of the product. -/
def relationSubalgebra (c : Congruence A) : (product A A).Subalgebra :=
  Action.Subalgebra.ofClosed {p | c.r p.1 p.2}
    (fun t _ hx => c.compatible t _ _ hx)

abbrev EquivalenceSubalgebra (A : O.Algebra.{u,w}) :=
  {S : (product A A).Subalgebra // Equivalence (fun x y => (x, y) ∈ S)}

def equivalenceSubalgebraOrderIso (A : O.Algebra.{u,w}) :
    Congruence A ≃o EquivalenceSubalgebra A where
  toFun c := ⟨c.relationSubalgebra, c.iseqv⟩
  invFun S :=
    { r x y := (x, y) ∈ S.val
      iseqv := S.property
      compatible t x y h := Action.Subalgebra.act_mem S.val t (fun i => (x i, y i)) h }
  left_inv c := ext (fun _ _ => Iff.rfl)
  right_inv S := Subtype.ext (SetLike.ext (fun _ => Iff.rfl))
  map_rel_iff' := by
    intro c d
    constructor
    · intro h x y hxy
      exact @h (x, y) hxy
    · intro h p hp
      exact @h p.1 p.2 hp

@[simp] theorem mem_relationSubalgebra (c : Congruence A) (x y : A.Carrier) :
    (x, y) ∈ c.relationSubalgebra ↔ c.r x y := Iff.rfl

end Congruence
end Algebra

namespace Action
variable {O : Operations.{u}} {X Y : Type w}

abbrev Congruence (A : Action O X) := Algebra.Congruence A.algebra
abbrev Hom (A : Action O X) (B : Action O Y) := A.algebra ⟶ B.algebra

namespace Congruence
variable {A : Action O X}

/-- Typed relation access keeps numeral and carrier instances visible. -/
def rel (c : A.Congruence) : X → X → Prop := c.r
def setoid (c : A.Congruence) : Setoid X := c.toSetoid

def ofSetoid (s : Setoid X)
    (h : ∀ {n} (t : O.Op n) (x y : Fin n → X),
      (∀ i, s (x i) (y i)) → s (A.act t x) (A.act t y)) : A.Congruence :=
  ⟨s, h⟩

@[simp] theorem rel_refl (c : A.Congruence) (x : X) : rel c x x := c.refl x
end Congruence

namespace Hom
variable {A : Action O X} {B : Action O Y}
def function (f : A.Hom B) : X → Y := f.toFun
def ofFunction (f : X → Y)
    (h : ∀ {n} (t : O.Op n) (x : Fin n → X),
      f (A.act t x) = B.act t (fun i => f (x i))) : A.Hom B := ⟨f, h⟩
end Hom
end Action
end SquareKit.Lawvere.Operations
