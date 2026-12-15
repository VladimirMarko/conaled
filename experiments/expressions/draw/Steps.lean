import Tape

namespace SingleDraw
open FirstOrderCompiler SquareKit.Author

abbrev Input (n : Nat) := (Fin n → Command) → Command
abbrev Child (g : Ctx) (n : Nat) := ∀ d : Ctx, Term.Ren g d → (Fin n → Slot d) → Script d

def Good (g : Ctx) (ρ : Store g) (n : Nat) (p : Input n) (q : Child g n) :=
  ∀ d r (τ : Store d), compare.Agrees ρ r τ → ∀ x y,
    (∀ j, compare.Value τ (x j) (y j)) → Fits τ (p x) (q d r y)

def start (g : Ctx) : Script g := fun t => .prim .next t

theorem start_ok (g : Ctx) (ρ : Store g) : Fits ρ draw (start g) := by
  intro t w e
  simp only [start,eval,e]
  rfl

def thenDo (keep : Bool) (n : Nat) (p : Input 0) (q : Input n) : Command :=
  after keep (p Fin.elim0) fun a => q (fun _ => constant a)

def compileThen (g : Ctx) (keep : Bool) (n : Nat) (x : Child g 0) (y : Child g n) : Script g :=
  build keep (x g (fun v => v) Fin.elim0) fun a =>
    y (Packet :: g) (fun v => .there v) (fun _ => a)

theorem then_ok (g : Ctx) (ρ : Store g) (keep : Bool) (n : Nat)
    (p : Input 0) (q : Input n) (x : Child g 0) (y : Child g n)
    (left : Good g ρ 0 p x) (right : Good g ρ n q y) :
    Fits ρ (thenDo keep n p q) (compileThen g keep n x y) := by
  apply build_ok
  · exact left g (fun v => v) ρ (fun _ => rfl) _ _ (fun j => Fin.elim0 j)
  · intro a r
    exact right (Packet :: g) (fun v => .there v) (ρ,(some a,some r)) (fun _ => rfl)
      (fun _ => constant a) (fun _ => .fst (.var .here)) (fun _ => ⟨a,rfl,rfl⟩)

end SingleDraw
