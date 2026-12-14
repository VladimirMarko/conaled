import SquareKit.FirstOrderDisplay
import Mathlib.Logic.Equiv.Fin.Basic

/-! Dependent products of semantic families over finite display extensions.
The bound is typed source syntax. The result at a point can be any type.
An arbitrary semantic function carries no claim of source definability. -/
namespace FirstOrderCompiler.Display
open Term (Sub subst)

universe u v w
variable {P : Ty → Ty → Type}
  {m : {a b : Ty} → P a b → Val Nat a → Val Nat b}
  {Γ Δ : Ctx} {G : Display P Γ} {D : Display P Δ}

abbrev Family (m : {a b : Ty} → P a b → Val Nat a → Val Nat b) (G : Display P Γ) :=
  Point m G → Type u

namespace Family

def extend (A : Term P Γ .base) (x : Point m G) (i : Fin (eval m A x.val)) :
    Point m (G.extend A) := ⟨(x.val, i.val), x.property, i.isLt⟩

def Product (A : Term P Γ .base) (B : Family m (G.extend A)) : Family m G :=
  fun x => (i : Fin (eval m A x.val)) → B (extend A x i)

abbrev Elements (B : Family m G) := ∀ x, B x

variable {A : Term P Γ .base} {B : Family.{u} m (G.extend A)}
  {C : Family.{v} m (G.extend A)} {E : Family.{w} m (G.extend A)}

def curry (f : Elements B) : Elements (Product A B) :=
  fun x i => f (extend A x i)

def uncurry (f : Elements (Product A B)) : Elements B :=
  fun y => f ⟨y.val.1, y.property.1⟩ ⟨y.val.2, y.property.2⟩

theorem apply_curry (f : Elements B) (x : Point m G) (i : Fin (eval m A x.val)) :
    curry f x i = f (extend A x i) := rfl

def abstraction (B : Family m (G.extend A)) : Elements B ≃ Elements (Product A B) :=
  ⟨curry, uncurry, fun _ => rfl, fun _ => rfl⟩

def map (f : ∀ y, B y → C y) (x : Point m G) : Product A B x → Product A C x :=
  fun xs i => f (extend A x i) (xs i)

theorem map_comp (f : ∀ y, B y → C y) (g : ∀ y, C y → E y) (x : Point m G) :
    map (fun y => g y ∘ f y) x = map g x ∘ map f x := rfl

theorem map_curry (f : ∀ y, B y → C y) (p : Elements B) (q : Elements C)
    (h : ∀ y, f y (p y) = q y) (x : Point m G) :
    map f x (curry p x) = curry q x :=
  funext fun i => h (extend A x i)

/-- The finite index itself does not change. Its bound reindexes by
the substitution theorem of the underlying term language. -/
def indices (s : Map m D G) (A : Term P Γ .base) (x : Point m D) :
    Fin (eval m (subst s.raw A) x.val) ≃ Fin (eval m A (s.act x).val) :=
  finCongr (Sub.eval_substitution m s.raw A x.val)

theorem lift_extend (s : Map m D G) (A : Term P Γ .base) (x : Point m D)
    (i : Fin (eval m (subst s.raw A) x.val)) :
    (s.lift A).act (extend _ x i) = extend A (s.act x) (indices s A x i) :=
  Subtype.ext (Sub.pull_lift (a := .base) m s.raw x.val i.val)

/-- Compare the reindexed product with the product of the reindexed family. -/
def change (s : Map m D G) (B : Family m (G.extend A)) (x : Point m D) :
    Product (subst s.raw A) (B ∘ (s.lift A).act) x ≃ Product A B (s.act x) :=
  Equiv.piCongr (indices s A x) (fun i => Equiv.cast (congrArg B (lift_extend s A x i)))

private theorem cast_value {X : Type} {F : X → Type u} (p : ∀ x, F x) {x y : X}
    (h : x = y) : Equiv.cast (congrArg F h) (p x) = p y := by
  subst y
  rfl

theorem curry_reindex (s : Map m D G) (p : Elements B) (x : Point m D) :
    change s B x (curry (B := B ∘ (s.lift A).act) (fun y => p ((s.lift A).act y)) x) =
      curry p (s.act x) := by
  funext j
  obtain ⟨i, rfl⟩ := (indices s A x).surjective j
  unfold change
  erw [Equiv.piCongr_apply_apply]
  exact cast_value p (lift_extend s A x i)

private theorem cast_map {X : Type} {F : X → Type u} {H : X → Type v}
    (f : ∀ x, F x → H x) {x y : X} (h : x = y) (v : F x) :
    Equiv.cast (congrArg H h) (f x v) = f y (Equiv.cast (congrArg F h) v) := by
  subst y
  rfl

theorem change_map (s : Map m D G) (f : ∀ y, B y → C y) (x : Point m D)
    (xs : Product (subst s.raw A) (B ∘ (s.lift A).act) x) :
    change s C x (map (B := B ∘ (s.lift A).act) (C := C ∘ (s.lift A).act)
      (fun y => f ((s.lift A).act y)) x xs) = map f (s.act x) (change s B x xs) := by
  funext j
  obtain ⟨i, rfl⟩ := (indices s A x).surjective j
  unfold change map
  erw [Equiv.piCongr_apply_apply, Equiv.piCongr_apply_apply]
  exact cast_map f (lift_extend s A x i) _

end Family
end FirstOrderCompiler.Display
