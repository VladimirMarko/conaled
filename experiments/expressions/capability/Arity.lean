import SquareKit.FirstOrderRepresentation

namespace Capability
open FirstOrderRelations FirstOrderCompiler FirstOrderCompiler.Representation
variable {S A B : Type} {n : S → Nat}

/-- Use one base slot per position. Keep the terminal unit even for a unary call. -/
def inputs : Nat → Ty
  | 0 => .unit
  | k+1 => .prod .base (inputs k)

def pack : (k : Nat) → (Fin k → A) → Val A (inputs k)
  | 0, _ => ()
  | k+1, v => (v 0, pack k (fun i => v i.succ))

def unpack : (k : Nat) → Val A (inputs k) → Fin k → A
  | 0, _ => Fin.elim0
  | k+1, v => Fin.cases v.1 (unpack k v.2)

theorem inverse (k : Nat) (v : Fin k → A) : unpack k (pack k v) = v := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun (ih (fun j => v j.succ)) i

theorem map_pack (f : A → B) (k : Nat) (v : Fin k → A) (w : Fin k → B)
    (h : ∀ i, f (v i) = w i) : mapVal f (inputs k) (pack k v) = pack k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact Prod.ext (h 0) (ih (fun i => v i.succ) (fun i => w i.succ) (fun i => h i.succ))

inductive Prim (n : S → Nat) : Ty → Ty → Type where
  | join : Prim n (.prod .base .base) .base
  | body : Prim n .base .base
  | call (i : S) : Prim n (inputs (n i)) .base

abbrev Ops (n : S → Nat) (A : Type) := (i : S) → (Fin (n i) → A) → A
abbrev Handler (n : S → Nat) := (A : Type) → (A → A → A) → Ops n A → A → (A → A) → A

def Law (h : Handler n) : Prop :=
  ∀ (A B : Type) (f : A → A → A) (g : B → B → B) (d : Ops n A) (e : Ops n B)
    (s : A) (t : B) (b : A → A) (c : B → B) (k : A → B),
    k s = t → (∀ x, k (b x) = c (k x)) → (∀ x y, k (f x y) = g (k x) (k y)) →
    (∀ i x y, (∀ j, k (x j) = y j) → k (d i x) = e i y) →
    k (h A f d s b) = h B g e t c

def request (h : Handler n) : Request (Prim n) .base .base :=
  fun A op s => h A (fun x y => op .join (x,y))
    (fun i v => op (.call i) (pack _ v)) s (op .body)

theorem uniform (h : Handler n) (law : Law h) : Natural (request h) := by
  intro X Y g k f rel x
  apply law X Y (fun a b => g .join (a,b)) (fun a b => k .join (a,b))
    (fun i v => g (.call i) (pack _ v)) (fun i v => k (.call i) (pack _ v))
    x (f x) (g .body) (k .body) f rfl (rel .body) (fun i j => rel .join (i,j))
  intro i v w hw
  exact (rel (.call i) (pack _ v)).trans (congrArg (k (.call i)) (map_pack f _ v w hw))

def meaning (f : A → A → A) (d : Ops n A) (b : A → A) : Algebra (Prim n) A
  | _, _, .join, x => f x.1 x.2
  | _, _, .body, x => b x
  | _, _, .call i, x => d i (unpack _ x)

def install (h : Handler n) : Handler n :=
  fun _ f d s b => eval (meaning f d b) (recover (request h)) ((),s)

theorem exact_install (h : Handler n) (law : Law h) : install h = h := by
  funext A f d s b
  refine (sound (meaning f d b) _ (uniform h law) s).trans ?_
  change h A f (fun i v => d i (unpack _ (pack _ v))) s b = _
  simp only [inverse]

theorem map_unpack (f : A → B) (k : Nat) (x : Val A (inputs k)) (i : Fin k) :
    f (unpack k x i) = unpack k (mapVal f (inputs k) x) i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih x.2 i

/-- A typed implementation open in its seed, with a primitive for the body. -/
abbrev Recipe (n : S → Nat) := Term (Prim n) [.base] .base

def asHandler (p : Recipe n) : Handler n :=
  fun _ f d s b => eval (meaning f d b) p ((), s)

theorem lawful (p : Recipe n) : Law (asHandler p) := by
  intro X Y f g d e s t b c k hs hb hf hd
  subst t
  have ok : Preserves (meaning f d b) (meaning g e c) k := by
    intro a z q x
    cases q with
    | join => exact hf x.1 x.2
    | body => exact hb x
    | call i => exact hd i _ _ (map_unpack k _ x)
  exact natural_realize p X Y _ _ k ok s

/-- For arbitrary interpretations, even a handler with no supplied proof
becomes natural once interpreted through its recovered term. -/
theorem installed_law (h : Handler n) : Law (install h) :=
  lawful (recover (request h))

theorem law_iff (h : Handler n) : Law h ↔ install h = h :=
  ⟨exact_install h, fun e => e ▸ installed_law h⟩

end Capability
