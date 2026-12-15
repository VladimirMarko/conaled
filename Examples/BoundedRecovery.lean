import Examples.BoundedWord
import SquareKit.FirstOrderRepresentation
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Data.Fintype.Prod

/-! A successful bounded test recovers one program for every finite monoid
with a chosen unary operation. The paired image is finite even though
the domain of words is unbounded. -/
namespace BoundedProbe
abbrev Request := (A : Type) → [Monoid A] → [Fintype A] → A → (A → A) → A

def Natural (r : Request) : Prop :=
  ∀ {A B : Type} [Monoid A] [Fintype A] [Monoid B] [Fintype B]
    (f : A →* B) (a : A) (b : A → A) (c : B → B),
    (∀ x, f (b x) = c (f x)) → f (r A a b) = r B (f a) c

def probe (r : Request) (n : Nat) : Cap n :=
  r (Cap n) (Cap.clip n Word.generator) Cap.wrap

variable {A : Type} [Monoid A] (n : Nat) (a : A) (b : A → A)

def pair : Word →* Cap n × A :=
  (Cap.quotient n).prod (Word.interpret a b)

/-- Give the image directly to keep the submonoid independent of classical choice. -/
def reach : Submonoid (Cap n × A) where
  carrier z := ∃ w, pair n a b w = z
  one_mem' := ⟨1,map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x*y,map_mul _ x y⟩

def start : reach n a b := ⟨pair n a b Word.generator,Word.generator,rfl⟩

def step (x : reach n a b) : reach n a b :=
  ⟨(Cap.wrap x.val.1,b x.val.2),by
    rcases x with ⟨_,w,rfl⟩
    refine ⟨w.wrap,Prod.ext (Cap.clip_wrap w) ?_⟩
    change b (Word.read a b w) * 1 = _
    exact mul_one _⟩

theorem represented [Fintype A] (r : Request) (h : Natural r) :
    ∃ y : reach n a b, y.val.1 = probe r n ∧ y.val.2 = r A a b := by
  let : Fintype (reach n a b) := Fintype.ofInjective Subtype.val Subtype.val_injective
  let left := (MonoidHom.fst (Cap n) A).comp (reach n a b).subtype
  let right := (MonoidHom.snd (Cap n) A).comp (reach n a b).subtype
  let y := r (reach n a b) (start n a b) (step n a b)
  have hl : y.val.1 = probe r n := h left (start n a b) (step n a b) Cap.wrap (fun _ => rfl)
  have hr : y.val.2 = r A a b :=
    (h right (start n a b) (step n a b) b (fun _ => rfl)).trans (congrArg (fun u => r A u b) (mul_one a))
  exact ⟨y,hl,hr⟩

/-- A restricted observation on the left must distinguish the selected
word. On the right, only the chosen observation is recovered. -/
theorem observed {L R : Type} (left : Cap n → L) (right : A → R)
    (v : {w : Word // w.size ≤ n})
    (recognize : ∀ u, left u = left (some v) → u = some v)
    (y : reach n a b) (want : R)
    (hl : left y.val.1 = left (some v)) (hr : right y.val.2 = want) :
    right (Word.read a b v.val) = want := by
  obtain ⟨w,hw⟩ := y.property
  have e := (show Cap.clip n w = y.val.1 from congrArg Prod.fst hw).trans (recognize _ hl)
  have he := (show right (Word.read a b w) = right y.val.2 from
    congrArg right (congrArg Prod.snd hw)).trans hr
  rw [← Cap.hit.mp e]
  exact he

theorem certifies [Fintype A] (r : Request) (h : Natural r)
    (v : {w : Word // w.size ≤ n}) (hv : probe r n = some v) :
    Word.read a b v.val = r A a b := by
  obtain ⟨y,hl,hr⟩ := represented n a b r h
  exact observed n a b id id v (fun _ e => e) y _ (hl.trans hv) hr

end BoundedProbe

namespace BoundedProbe
open FirstOrderCompiler

inductive Op : Ty → Ty → Type where
  | point : Op .unit .base
  | join : Op (.prod .base .base) .base
  | body : Op .base .base

abbrev Code := Term Op [.base] .base

variable {A : Type} [Monoid A]

def ops (b : A → A) : Representation.Algebra Op A
  | _, _, .point, _ => 1
  | _, _, .join, x => x.1 * x.2
  | _, _, .body, x => b x

def Word.emit : Word → Code
  | .empty => .prim .point .unit
  | .seed r => .prim .join (.pair (.var .here) r.emit)
  | .call x r => .prim .join (.pair (.prim .body x.emit) r.emit)

theorem Word.correct (a : A) (b : A → A) (w : Word) :
    eval (ops b) w.emit ((),a) = Word.read a b w := by
  induction w with
  | empty => rfl
  | seed r ih => exact congrArg (a * ·) ih
  | call x r ih jh => exact congrArg₂ (· * ·) (congrArg b ih) jh

def Implements (t : Code) (r : Request) : Prop :=
  ∀ (B : Type) [Monoid B] [Fintype B] (a : B) (b : B → B), eval (ops b) t ((),a) = r B a b

def expand (t : Code) : Word := eval (ops Word.wrap) t ((),Word.generator)

theorem on_cap (t : Code) (n : Nat) :
    Cap.clip n (expand t) = eval (ops Cap.wrap) t ((),Cap.clip n Word.generator) := by
  have h : Representation.Preserves (ops Word.wrap) (ops (Cap.wrap (n := n))) (Cap.clip n) := by
    intro i j p x
    cases p
    · rfl
    · exact Cap.clip_cat x.1 x.2
    · exact Cap.clip_wrap x
  exact Representation.natural_realize t _ _ _ _ _ h Word.generator

theorem agrees {t : Code} {r : Request} (law : Implements t r) (n : Nat) :
    Cap.clip n (expand t) = probe r n :=
  (on_cap t n).trans (law _ _ _)

/-- An overflow leaves this search step inconclusive. -/
def discover (r : Request) (n : Nat) : Option Code :=
  (show Option {w : Word // w.size ≤ n} from probe r n).map (fun v => v.val.emit)

theorem sound (r : Request) (h : Natural r) {n : Nat} {t : Code}
    (e : discover r n = some t) : Implements t r := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp e
  intro B _ _ a b
  exact (Word.correct a b _).trans (certifies n a b r h v hv)

theorem criterion (r : Request) (h : Natural r) :
    (∃ t, Implements t r) ↔ ∃ n, ∃ v : {w : Word // w.size ≤ n}, probe r n = some v := by
  constructor
  · rintro ⟨t,law⟩
    exact ⟨(expand t).size,⟨expand t,le_rfl⟩,(agrees law _).symm.trans (dite_eq_left le_rfl)⟩
  · rintro ⟨n,v,e⟩
    exact ⟨v.val.emit,sound r h (n := n) (Option.map_eq_some_iff.mpr ⟨v,e,rfl⟩)⟩

end BoundedProbe
