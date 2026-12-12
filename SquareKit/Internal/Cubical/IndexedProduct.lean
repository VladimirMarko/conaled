import SquareKit.Internal.Cubical.FillingTransportLaws

/-! Small externally indexed products of cubical families. Project each
open box, fill each projection with the given operation and assemble the
result. Even a noninjective change of index preserves this choice. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf
open CategoryTheory
universe u
namespace IndexedProduct
variable {Γ : Context.{u}} {ι : Type} (A : ι → Family Γ)

def family : Family Γ where
  obj x := ∀ i, (A i).obj x
  map f := TypeCat.ofHom fun a i => (A i).map f (a i)
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro a
    funext i
    exact ConcreteCategory.congr_hom ((A i).map_id x) (a i)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    funext i
    exact ConcreteCategory.congr_hom ((A i).map_comp f g) (a i)

def coord (i : ι) : family A ⟶ A i where
  app _ := TypeCat.ofHom fun a => a i
  naturality _ _ _ := rfl

variable {A}

def tuple (t : ∀ i, Term (A i)) : Term (family A) where
  val x i := (t i).val x
  property f := funext fun i => (t i).property f

/-- Project both the tube and cap before invoking each filler. -/
def filling (F : ∀ i, Filling (A i)) : Filling (family A) where
  fill p φ b := tuple (A := fun i => reindex (A i) p) fun i =>
    (F i).fill p φ (b.map (Functor.whiskerLeft p.mapElements (coord A i)))

theorem lawful (F : ∀ i, Filling (A i)) (h : ∀ i, (F i).Lawful) :
    (filling F).Lawful where
  fills p φ b := by
    have H := fun i => (h i).fills p φ (b.map (Functor.whiskerLeft p.mapElements (coord A i)))
    constructor
    · apply Term.ext
      intro x
      funext i
      exact congrArg (fun t => t.val x) (H i).1
    · intro x hx
      funext i
      exact (H i).2 x hx
  uniform p φ b σ := by
    apply Term.ext
    intro x
    funext i
    exact congrArg (fun t => t.val x)
      ((h i).uniform p φ (b.map (Functor.whiskerLeft p.mapElements (coord A i))) σ)

variable {κ : Type}

def select (A : ι → Family Γ) (s : κ → ι) :
    family A ⟶ family (fun j => A (s j)) where
  app _ := TypeCat.ofHom fun a j => a (s j)
  naturality _ _ _ := rfl

theorem fill_select (F : ∀ i, Filling (A i)) (s : κ → ι)
    {Δ : Context.{u}} (p : total (interval Δ) ⟶ Γ)
    (φ : Cofibration Δ) (b : OpenBox (reindex (family A) p) φ) :
    (filling (A := fun j => A (s j)) (fun j => F (s j))).fill p φ
      (b.map (Functor.whiskerLeft p.mapElements (select A s))) =
      Term.map (Functor.whiskerLeft p.mapElements (select A s)) ((filling F).fill p φ b) := rfl

theorem filling_reindex (F : ∀ i, Filling (A i)) {Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    (filling F).reindex σ = filling (A := fun i => reindex (A i) σ)
      (fun i => (F i).reindex σ) := rfl

def diagonal (ι : Type) (B : Family Γ) : B ⟶ family (fun _ : ι => B) where
  app _ := TypeCat.ofHom fun b _ => b
  naturality _ _ _ := rfl

theorem fill_diagonal {B : Family Γ} (F : Filling B) (i : ι)
    {Δ : Context.{u}} (p : total (interval Δ) ⟶ Γ)
    (φ : Cofibration Δ) (b : OpenBox (reindex B p) φ) :
    Term.map (Functor.whiskerLeft p.mapElements (coord (fun _ : ι => B) i))
      ((filling (A := fun _ : ι => B) (fun _ => F)).fill p φ
        (b.map (Functor.whiskerLeft p.mapElements (diagonal ι B)))) =
      F.fill p φ b := rfl

/-- A diagonal box detects the original chosen operation at any index. -/
theorem filling_injective (i : ι) (B : Family Γ) :
    Function.Injective (fun F : Filling B => filling (A := fun _ : ι => B) (fun _ => F)) := by
  intro F G e
  apply Filling.ext
  intro Δ p φ b
  rw [← fill_diagonal F i p φ b, ← fill_diagonal G i p φ b]
  exact congrArg (fun H : Filling (family (fun _ : ι => B)) =>
    Term.map (Functor.whiskerLeft p.mapElements (coord (fun _ : ι => B) i))
      (H.fill p φ (b.map (Functor.whiskerLeft p.mapElements (diagonal ι B))))) e

end IndexedProduct
end SquareKit.Cubical.Presheaf
