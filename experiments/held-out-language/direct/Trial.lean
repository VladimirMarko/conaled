import Init

namespace DirectWeave

variable {Γ Δ Θ A B C : Type}

abbrev Count (Γ : Type) := Γ → Nat

/-- A fresh variable below a count in the preceding context. -/
abbrev Below (h : Count Γ) := (γ : Γ) × Fin (h γ)

abbrev Places (h : Count Γ) := Below (fun r : Below h => r.2.val + 1)

inductive Crossing (Γ : Type) where
  | fixed (warp : Bool)
  | even (n : Count Γ)

def Crossing.subst (σ : Δ → Γ) : Crossing Γ → Crossing Δ
  | .fixed w => .fixed w
  | .even n => .even (n ∘ σ)

def Crossing.read (m : Bool → A) (γ : Γ) : Crossing Γ → A
  | .fixed w => m w
  | .even n => m (n γ % 2 == 0)

structure Wedge (Γ : Type) where
  height : Count Γ
  body : Crossing (Places height)

def lift (h : Count Γ) (σ : Δ → Γ) (p : Places (h ∘ σ)) : Places h :=
  ⟨⟨σ p.1.1, p.1.2⟩, p.2⟩

def Wedge.subst (d : Wedge Γ) (σ : Δ → Γ) : Wedge Δ :=
  ⟨d.height ∘ σ, d.body.subst (lift d.height σ)⟩

theorem Wedge.subst_id (d : Wedge Γ) : d.subst id = d := by
  rcases d with ⟨h, b⟩
  cases b <;> rfl

theorem Wedge.subst_comp (d : Wedge Γ) (σ : Δ → Γ) (τ : Θ → Δ) :
    (d.subst σ).subst τ = d.subst (σ ∘ τ) := by
  rcases d with ⟨h, b⟩
  cases b <;> rfl

abbrev Cloth (A : Type) (h : Nat) := (i : Fin h) → Fin (i.val + 1) → A

def Wedge.read (d : Wedge Γ) (m : Bool → A) (γ : Γ) : Cloth A (d.height γ) :=
  fun i j => d.body.read m ⟨⟨γ, i⟩, j⟩

theorem Wedge.read_subst (d : Wedge Γ) (σ : Δ → Γ) (m : Bool → A) (δ : Δ) :
    (d.subst σ).read m δ = d.read m (σ δ) := by
  rcases d with ⟨h, b⟩
  cases b <;> rfl

def Preserves (m : Bool → A) (n : Bool → B) (f : A → B) : Prop :=
  ∀ w, f (m w) = n w

variable {m : Bool → A} {n : Bool → B} {o : Bool → C} {f : A → B} {g : B → C}

theorem Preserves.comp (q : Preserves n o g) (p : Preserves m n f) :
    Preserves m o (g ∘ f) :=
  fun w => (congrArg g (p w)).trans (q w)

theorem Preserves.read (p : Preserves m n f) (d : Wedge Γ) (γ : Γ) :
    (fun i j => f (d.read m γ i j)) = d.read n γ := by
  funext i j
  unfold Wedge.read
  cases d.body with
  | fixed w => exact p w
  | even k => exact p (k ⟨⟨γ, i⟩, j⟩ % 2 == 0)

inductive Thread where
  | warp
  | weft

def top (w : Bool) : Thread := if w then .warp else .weft
def liftWarp : Thread → Bool
  | .warp => true
  | .weft => false

inductive Card where
  | hole
  | solid

def punch (w : Bool) : Card := if w then .hole else .solid

theorem loom : Preserves top id liftWarp := by intro w; cases w <;> rfl
theorem card : Preserves id punch punch := fun _ => rfl

def repair : Wedge Nat :=
  ⟨id, .even fun p => p.1.1 + p.1.2.val + p.2.val⟩

def twice (x : Nat) := x + x
def forward := (repair.subst Nat.succ).subst twice
def backward := (repair.subst twice).subst Nat.succ

def rowThree : Fin 3 := ⟨2, by decide⟩
def rowFour : Fin 4 := ⟨2, by decide⟩
def column : Fin 3 := ⟨1, by decide⟩

theorem forward_subst : forward = repair.subst (Nat.succ ∘ twice) :=
  repair.subst_comp _ _

theorem forward_decisions :
    forward.height 1 = 3 ∧ forward.read top 1 rowThree column = .warp ∧
    forward.read id 1 rowThree column = true ∧ forward.read punch 1 rowThree column = .hole :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem backward_decisions :
    backward.height 1 = 4 ∧ backward.read top 1 rowFour column = .weft ∧
    backward.read id 1 rowFour column = false ∧ backward.read punch 1 rowFour column = .solid :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem repair_cards (σ τ : Count Nat) (x : Nat) :
    (fun i j => punch (liftWarp (((repair.subst σ).subst τ).read top x i j))) =
    repair.read punch (σ (τ x)) :=
  ((card.comp loom).read _ _).trans
    (((repair.subst σ).read_subst τ punch x).trans (repair.read_subst σ punch (τ x)))

/-- The symmetric sum in the repair client would miss an exchange of coordinates. -/
theorem ordered_binders :
    let rowTest : Wedge Nat := ⟨id, .even fun p => p.1.2.val⟩
    let colTest : Wedge Nat := ⟨id, .even fun p => p.2.val⟩
    (rowTest.subst Nat.succ).read id 2 rowThree column = true ∧
    (colTest.subst Nat.succ).read id 2 rowThree column = false :=
  ⟨rfl, rfl⟩

theorem no_rows (i : Fin (repair.height 0)) : False := Fin.elim0 i

/-- Keep the complete shape and erase the crossing at each position. -/
def sizeOnly (_ : Bool) : Unit := ()

theorem erase : Preserves id sizeOnly (fun _ => ()) := fun _ => rfl

theorem widths (d : Wedge Γ) (γ : Γ) :
    (fun (i : Fin (d.height γ)) (_ : Fin (i.val + 1)) => ()) = d.read sizeOnly γ :=
  erase.read d γ

theorem no_repair_from_size :
    ¬ ∃ recover : Cloth Unit 3 → Bool, ∀ b : Crossing (Places (fun _ : Nat => 3)),
      let d : Wedge Nat := ⟨fun _ => 3, b⟩
      recover (d.read sizeOnly 1) = d.read id 1 rowThree column := by
  rintro ⟨_, law⟩
  have e := (law (.even fun p => 3 + p.1.2.val + p.2.val)).symm.trans
    (law (.fixed false))
  have bad : true = false := e
  contradiction

end DirectWeave
