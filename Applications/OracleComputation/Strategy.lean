import Applications.OracleComputation.Core
import SquareKit.RelationEvidence

/-! Strategies may branch on answers. Runs record completed logical queries,
including their order and multiplicity. A query may remain undefined.
No claim that arbitrary Lean continuations admit relative code is implicit. -/
namespace OracleComputation

abbrev Log := List (Nat × Nat)

inductive Plan where
  | done (result : Nat)
  | ask (input : Nat) (resume : Nat → Plan)

namespace Plan

variable (o : Nat →. Nat)

inductive Runs : Plan → Log → Nat → Prop
  | done (v) : Runs (.done v) [] v
  | ask {n k a t v} : a ∈ o n → Runs (k a) t v →
      Runs (.ask n k) ((n,a) :: t) v

/-- A result semantics without any bookkeeping. -/
def result : Plan → Part Nat
  | .done v => .some v
  | .ask n k => (o n).bind fun a => result (k a)

theorem adequate (p : Plan) (v : Nat) :
    v ∈ result o p ↔ ∃ t, Runs o p t v := by
  induction p with
  | done a =>
    constructor
    · intro h
      cases Part.mem_some_iff.mp h
      exact ⟨[], .done _⟩
    · rintro ⟨t,h⟩
      cases h
      exact Part.mem_some _
  | ask n k ih =>
    rw [result, Part.mem_bind_iff]
    constructor
    · rintro ⟨a,ha,h⟩
      obtain ⟨t,ht⟩ := (ih a).mp h
      exact ⟨_, .ask ha ht⟩
    · rintro ⟨t,h⟩
      cases h with
      | ask ha ht => exact ⟨_,ha,(ih _).mpr ⟨_,ht⟩⟩

variable {o} {p : Plan} {t u : Log} {v w : Nat}

theorem Runs.unique (h : Runs o p t v) (g : Runs o p u w) :
    t = u ∧ v = w := by
  induction h generalizing u w with
  | done => cases g; exact ⟨rfl,rfl⟩
  | ask ha _ ih =>
    cases g with
    | ask hb h =>
      cases Part.mem_unique ha hb
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

theorem terminates (total : ∀ n, (o n).Dom) (p : Plan) : (result o p).Dom := by
  induction p with
  | done => trivial
  | ask n k ih => exact ⟨total n, ih _⟩

/-- A view may retain the whole run, just the answer, or a measured answer. -/
def Observes {X : Type} (o : Nat →. Nat) (view : Log → Nat → X) (p : Plan) (x : X) :=
  ∃ t v, Runs o p t v ∧ view t v = x

theorem answer (o : Nat →. Nat) (p : Plan) (v : Nat) :
    Observes o (fun _ a => a) p v ↔ v ∈ result o p := by
  simp [Observes, adequate]

theorem observes_map {X Y : Type} (o : Nat →. Nat) (view : Log → Nat → X)
    (f : X → Y) (p : Plan) (y : Y) :
    Observes o (fun t v => f (view t v)) p y ↔ ∃ x, Observes o view p x ∧ f x = y := by
  constructor
  · rintro ⟨t,v,h,rfl⟩
    exact ⟨_, ⟨t,v,h,rfl⟩, rfl⟩
  · rintro ⟨_,⟨t,v,h,rfl⟩,rfl⟩
    exact ⟨t,v,h,rfl⟩

open SquareKit.RelationTransport

/-- Uniform certification over a domain. Progress supplies a witness;
the backward requirement bounds **every** completing run. -/
theorem contract (o : Nat →. Nat) (D : Set Plan) (Q : Set (Log × Nat)) :
    (∀ p ∈ D, ∃ t v, Runs o p t v ∧ (t,v) ∈ Q) ↔
      (∀ p ∈ D, (result o p).Dom) ∧
      D ⊆ requirement (fun p r => Runs o p r.1 r.2) Q := by
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun p hp r g => ?_⟩
    · obtain ⟨t,v,r,_⟩ := h p hp
      exact Part.dom_iff_mem.mpr ⟨v,(adequate o p v).mpr ⟨t,r⟩⟩
    · obtain ⟨t,v,r',hq⟩ := h p hp
      exact (Prod.ext (r'.unique g).1 (r'.unique g).2 : (t,v) = r) ▸ hq
  · rintro ⟨total,safe⟩ p hp
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp (total p hp)
    obtain ⟨t,ht⟩ := (adequate o p v).mp hv
    exact ⟨t,v,ht,safe hp (t,v) ht⟩

end Plan
end OracleComputation

namespace OracleComputation.Plan

variable {X Y : Type} {o : Nat →. Nat} {view : Log → Nat → X}
  {a b c : Plan}

/-- Inclusion of successful observations, for a fixed model and view. -/
def Refines (o : Nat →. Nat) (view : Log → Nat → X) (a b : Plan) :=
  ∀ x, Observes o view a x → Observes o view b x

theorem Refines.refl (a : Plan) : Refines o view a a := fun _ h => h

theorem Refines.trans (h : Refines o view a b) (g : Refines o view b c) :
    Refines o view a c := fun x hx => g x (h x hx)

theorem Refines.map (h : Refines o view a b) (f : X → Y) :
    Refines o (fun t v => f (view t v)) a b := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (observes_map o view f a y).mp hy
  exact (observes_map o view f b _).mpr ⟨x,h x hx,rfl⟩

theorem Runs.observed {t : Log} {v : Nat} (h : Runs o a t v) (f : Log → Nat → X) (x : X) :
    Observes o f a x ↔ f t v = x := by
  constructor
  · rintro ⟨u,w,g,rfl⟩
    obtain ⟨rfl,rfl⟩ := h.unique g
    rfl
  · exact fun e => ⟨t,v,h,e⟩

end OracleComputation.Plan
