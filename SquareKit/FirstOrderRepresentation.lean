import SquareKit.FirstOrderPaired
import SquareKit.FirstOrderInterpretation

/-! Recover first-order implementations from preservation under every map of
small algebras. The syntax carrier stores only base-valued terms. Products
can be projected and rebuilt, so recovery need not preserve the raw tree. -/

namespace FirstOrderCompiler.Representation
open FirstOrderRelations
variable {P : Ty → Ty → Type} {a b : Ty} {Γ : Ctx} {A B : Type}
abbrev Algebra (P : Ty → Ty → Type) (A : Type) := {a b : Ty} → P a b → Val A a → Val A b
abbrev Code (P : Ty → Ty → Type) (Γ : Ctx) := Term P Γ .base

/-- Rebuild products from their components. At base type the carrier itself is code. -/
def assemble : (a : Ty) → Val (Code P Γ) a → Term P Γ a
  | .unit, _ => .unit
  | .base, x => x
  | .prod a b, x => .pair (assemble a x.1) (assemble b x.2)

/-- View a term as a value by projecting out its base-valued leaves. -/
def expose : {a : Ty} → Term P Γ a → Val (Code P Γ) a
  | .unit, _ => ()
  | .base, t => t
  | .prod _ _, t => (expose (.fst t), expose (.snd t))

def syntaxOp : Algebra P (Code P Γ) := fun {_ _} p x => expose (.prim p (assemble _ x))

variable (op : Algebra P A) (ρ : Val A (context Γ))

def read (c : Code P Γ) : A := eval op c ρ

theorem eval_assemble (a : Ty) (x : Val (Code P Γ) a) :
    eval op (assemble a x) ρ = mapVal (read op ρ) a x := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh => exact Prod.ext (ih x.1) (jh x.2)

theorem map_expose (t : Term P Γ a) :
    mapVal (read op ρ) a (expose t) = eval op t ρ := by
  induction a with
  | unit | base => rfl
  | prod a b ih jh => exact Prod.ext (ih (.fst t)) (jh (.snd t))

def Preserves (op : Algebra P A) (other : Algebra P B) (f : A → B) : Prop :=
  ∀ {a b} (p : P a b) x, mapVal f b (op p x) = other p (mapVal f a x)

theorem evaluation : Preserves syntaxOp op (read op ρ) := by
  intro a b p x
  exact (map_expose op ρ (.prim p (assemble a x))).trans
    (congrArg (op p) (eval_assemble op ρ a x))

/-- An operation specified uniformly over the carriers and primitive implementations. -/
abbrev Request (P : Ty → Ty → Type) (a b : Ty) :=
  (A : Type) → Algebra P A → Val A a → Val A b

def Natural (r : Request P a b) : Prop :=
  ∀ (A B : Type) (g : Algebra P A) (h : Algebra P B) (f : A → B), Preserves g h f →
    ∀ x, mapVal f b (r A g x) = r B h (mapVal f a x)

/-- Run a request on syntax with a formal input. Soundness requires naturality. -/
def recover (r : Request P a b) : Term P [a] b :=
  assemble b (r (Code P [a]) syntaxOp (expose (.var .here)))

theorem sound (r : Request P a b) (law : Natural r) (x : Val A a) :
    eval op (recover r) ((),x) = r A op x := by
  refine (eval_assemble op (Γ := [a]) ((),x) b _).trans ?_
  refine (law _ _ _ _ _ (evaluation op (Γ := [a]) ((),x)) _).trans ?_
  exact congrArg (r A op) (map_expose op (Γ := [a]) ((),x) (.var .here))

def graph (f : A → B) : Relational.RelRep := ⟨A,B,fun x y => f x = y⟩

theorem related_iff (f : A → B) (a : Ty) (x : Val A a) (y : Val B a) :
    Related (graph f) a x y ↔ mapVal f a x = y := by
  induction a with
  | unit => exact iff_of_true trivial rfl
  | base => exact Iff.rfl
  | prod a b ih jh =>
    change Related (graph f) a x.1 y.1 ∧ Related (graph f) b x.2 y.2 ↔ _
    rw [ih, jh]
    exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

def realize (t : Term P [a] b) : Request P a b := fun _ g x => eval g t ((),x)

theorem natural_realize (t : Term P [a] b) : Natural (realize t) := by
  intro A B g h f law x
  have compat : Compatible (graph f) g h := by
    intro i j p u v e
    have e := (related_iff f i u v).mp e
    subst v
    exact (related_iff f j _ _).mpr (law p u)
  exact (related_iff f _ _ _).mp
    (eval_related _ _ _ compat t (x := ((),x)) (y := ((),mapVal f a x))
      ((related_iff f (context [a]) _ _).mpr rfl))

/-- Preservation along every homomorphism characterizes definability.
The witness is a term in one argument, which can be a product or unit. -/
theorem representable (r : Request P a b) :
    Natural r ↔ ∃ t : Term P [a] b, realize t = r := by
  constructor
  · intro h
    exact ⟨recover r, by funext A g x; exact sound _ _ h _⟩
  · rintro ⟨t, rfl⟩
    exact natural_realize t

variable {P Q : Ty → Ty → Type}
/-- Supply the source primitives from each target algebra on the same carrier. -/
abbrev Provider (P Q : Ty → Ty → Type) := (A : Type) → Algebra Q A → Algebra P A

def Coherent (d : Provider P Q) : Prop :=
  ∀ (A B : Type) (g : Algebra Q A) (h : Algebra Q B) (f : A → B), Preserves g h f →
    Preserves (d A g) (d B h) f

def image (d : Provider P Q) : Interpretation P Q :=
  fun p => recover (fun A g => d A g p)

theorem pull_image (d : Provider P Q) (law : Coherent d) {A : Type} (g : Algebra Q A) :
    @Eq (Algebra P A) (Interpretation.pull (image d) g) (d A g) := by
  funext a b p x
  exact sound g (fun X k => d X k p) (fun X Y k l f h => law X Y k l f h p) x

/-- A single interpretation implements a provider precisely when every target
homomorphism preserves the supplied source operations. -/
theorem admission (d : Provider P Q) :
    Coherent d ↔ ∃ i : Interpretation P Q, ∀ (A : Type) (g : Algebra Q A),
      @Eq (Algebra P A) (Interpretation.pull i g) (d A g) := by
  constructor
  · exact fun law => ⟨image d, fun _ => pull_image d law⟩
  · rintro ⟨i, h⟩ A B g k f hf
    rw [← h A g, ← h B k]
    intro a b p
    exact natural_realize (i p) A B g k f hf

end FirstOrderCompiler.Representation
