import SquareKit.RelationTransport

/-! Evidence through correspondences. Keeping the intermediate object and
both legs permits running dependent continuations without choosing witnesses
from an existential proposition. -/
namespace SquareKit.RelationTransport

universe u
variable {X Y Z : Type u} (r : X → Y → Type u) (s : Y → Z → Type u)
  (A : X → Type u) (B : Y → Type u) (C : Z → Type u)

/-- A reachable output, with a particular origin, route and input datum. -/
abbrev Arrival (y : Y) := Σ x, r x y × A x

/-- Accept any output that arrives along the stated route. -/
abbrev Demand (x : X) := (y : Y) → r x y → B y

/-- Both directions run the same code on the same input and edge. -/
def transpose : ((y : Y) → Arrival r A y → B y) ≃ ((x : X) → A x → Demand r B x) where
  toFun f x a y h := f y ⟨x,h,a⟩
  invFun g y p := g p.1 p.2.2 y p.2.1
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Via (x : X) (z : Z) := Σ y, r x y × s y z

/-- A diagonal carries no extra data. -/
abbrev Same (x y : X) := ULift.{u} (PLift (x = y))

def arriveSame (x : X) : Arrival Same A x ≃ A x where
  toFun p := p.2.1.down.down ▸ p.2.2
  invFun a := ⟨x,⟨⟨rfl⟩⟩,a⟩
  left_inv := by rintro ⟨_,⟨⟨rfl⟩⟩,a⟩; rfl
  right_inv _ := rfl

def demandSame (x : X) : Demand Same A x ≃ A x where
  toFun f := f x ⟨⟨rfl⟩⟩
  invFun a _ h := h.down.down ▸ a
  left_inv := by
    intro f
    funext y h
    obtain ⟨⟨rfl⟩⟩ := h
    rfl
  right_inv _ := rfl

def arriveVia (z : Z) : Arrival (Via r s) A z ≃ Arrival s (Arrival r A) z where
  toFun
    | ⟨x,⟨y,h,k⟩,a⟩ => ⟨y,k,x,h,a⟩
  invFun
    | ⟨y,k,x,h,a⟩ => ⟨x,⟨y,h,k⟩,a⟩
  left_inv _ := rfl
  right_inv _ := rfl

def demandVia (x : X) : Demand (Via r s) C x ≃ Demand r (Demand s C) x where
  toFun f y h z k := f z ⟨y,h,k⟩
  invFun g z p := g p.1 p.2.1 z p.2.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem transpose_via (f : (z : Z) → Arrival s (Arrival r A) z → C z)
    (x : X) (a : A x) :
    demandVia r s C x (transpose (Via r s) A C
      (fun z p => f z (arriveVia r s A z p)) x a) =
    transpose r A (Demand s C) (transpose s (Arrival r A) C f) x a := rfl

/-- Forget route and payload data only after composing them. -/
theorem arrival_nonempty (y : Y) :
    Nonempty (Arrival r A y) ↔ y ∈ image (fun x y => Nonempty (r x y))
      {x | Nonempty (A x)} := by
  constructor
  · rintro ⟨x,h,a⟩
    exact ⟨x,⟨a⟩,⟨h⟩⟩
  · rintro ⟨x,⟨a⟩,⟨h⟩⟩
    exact ⟨x,h,a⟩

/-- Erasure gives a sufficient condition. No choice of payloads is made
from the converse proposition. -/
theorem demand_requirement (x : X) (d : Demand r B x) :
    x ∈ requirement (fun x y => Nonempty (r x y)) {y | Nonempty (B y)} := by
  rintro y ⟨h⟩
  exact ⟨d y h⟩

end SquareKit.RelationTransport
