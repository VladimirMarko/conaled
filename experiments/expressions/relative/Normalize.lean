import Install

namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler

abbrev W := Option R × List R

def unitW : W := (none, [])

def atom (x : R) : W := (some x, [])

def combine (x y : W) : W := (x.1, x.2 ++ (y.1.toList ++ y.2))

theorem combine_assoc (x y z : W) : combine (combine x y) z = combine x (combine y z) := by
  simp [combine, List.append_assoc]

theorem combine_right (x : W) : combine x unitW = x := by
  simp [combine, unitW]

def joinR (x y : R) : R := .prim .join (.pair x y)

def quoteW (x : W) : R := x.2.foldl joinR (x.1.getD (.prim (.call red) .unit))

def dW : Ops user_profile W :=
  splitBit (fun i => (Fin (user_profile i) → W) → W)
    (fun _ => unitW)
    (fun v => atom (.prim (.call blue) (.pair (quoteW (v (firstSlot nilIndex))) .unit)))

def bW (x : W) := atom (.prim .body (quoteW x))

def seedW := atom (.var .here)

def chosen : R := quoteW ((lawFamily combine dW combine_assoc combine_right seedW bW).val)

def leftTri : R :=
  let x : R := .var .here
  .prim .body (.prim (.call blue) (.pair (joinR (joinR x x) x) .unit))

example : chosen = leftTri := rfl

example : chosen ≠ tri := by intro h; cases h

variable {A : Type} (f : A → A → A) (d : Ops user_profile A)
    (s : A) (b : A → A)

def interpret (x : W) : A := asHandler (quoteW x) A f d s b

theorem eval_fold (q : R) (l : List R) :
    asHandler (l.foldl joinR q) A f d s b =
      l.foldl (fun y t => f y (asHandler t A f d s b)) (asHandler q A f d s b) := by
  induction l generalizing q with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem interpret_mul (assoc : ∀ x y z, f (f x y) z = f x (f y z))
    (right : ∀ x, f x (d red Fin.elim0) = x) (x y : W) :
    interpret f d s b (combine x y) = f (interpret f d s b x) (interpret f d s b y) := by
  have aux (l : List R) (u v : A) :
      l.foldl (fun a t => f a (asHandler t A f d s b)) (f u v) =
      f u (l.foldl (fun a t => f a (asHandler t A f d s b)) v) := by
    induction l generalizing v with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldl_cons, assoc]; exact ih _
  rcases y with ⟨_ | r, l⟩
  · simp only [interpret, quoteW, combine, Option.toList, List.nil_append, Option.getD]
    rw [eval_fold, eval_fold, eval_fold, List.foldl_append]
    exact (aux l _ (d red Fin.elim0) |>.symm.trans (congrArg (fun a => l.foldl _ a) (right _))).symm
  · simp only [interpret, quoteW, combine, Option.toList,
      List.cons_append, List.nil_append, Option.getD]
    rw [eval_fold, eval_fold, eval_fold, List.foldl_append, List.foldl_cons]
    exact aux _ _ _

abbrev RelH := (X : Type) → (g : X → X → X) → (e : Ops user_profile X) →
    (∀ x y z, g (g x y) z = g x (g y z)) → (∀ x, g x (e red Fin.elim0) = x) →
    X → (X → X) → X

def RelNatural (h : RelH) : Prop :=
  ∀ (X Y : Type) (g : X → X → X) (e : Ops user_profile X)
    (k : Y → Y → Y) (u : Ops user_profile Y) ag rg ak rk
    (x : X) (j : X → X) (l : Y → Y) (m : X → Y),
    (∀ a b, m (g a b) = k (m a) (m b)) → Respects e u m →
    (∀ a, m (j a) = l (m a)) →
    m (h X g e ag rg x j) = h Y k u ak rk (m x) l

def extract (h : RelH) := quoteW (h W combine dW combine_assoc combine_right seedW bW)

theorem realizes (h : RelH) (nat : RelNatural h)
    (assoc : ∀ x y z, f (f x y) z = f x (f y z))
    (right : ∀ x, f x (d red Fin.elim0) = x) :
    asHandler (extract h) A f d s b = h A f d assoc right s b := by
  refine nat W A combine dW f d combine_assoc combine_right assoc right
    seedW bW b (interpret f d s b) (interpret_mul f d s b assoc right) ?_ (fun _ => rfl)
  intro i x y eq
  cases i
  · change d red Fin.elim0 = d red y
    apply congrArg (d red)
    funext a
    exact Fin.elim0 a
  · apply congrArg (d blue)
    funext a
    exact Fin.cases (eq (firstSlot nilIndex)) (fun i => Fin.elim0 i) a

def requestTri : RelH := fun _ g e a r x j => (lawFamily g e a r x j).val

example : extract requestTri = leftTri := rfl

example : extract requestTri ≠ tri := by intro h; cases h

theorem natural_requestTri : RelNatural requestTri := by
  intro X Y g e k u ag rg ak rk x j l m mul ops body
  unfold requestTri
  rw [(lawFamily g e ag rg x j).property.2,
      (lawFamily k u ak rk (m x) l).property.2, body]
  apply congrArg l
  apply ops
  intro i
  rw [mul, mul]

theorem nested_recovered (x y : Word) (tail : Tail) (z : StackOf tail) :
    StackMachine.run (supply (n := user_profile) appendWord user_taggedOps)
      ((compile (StackMachine.target _ (supply (n := user_profile) appendWord user_taggedOps))
        (emit (asHandler (extract requestTri)) user_capture)).code tail)
      (((), x, y), z) = (appendWord (triple y) (triple x), z) :=
  compiled (extract requestTri) appendWord user_taggedOps _
    (fun s b => realizes appendWord user_taggedOps s b requestTri natural_requestTri List.append_assoc List.append_nil)
    x y user_capture tail z
#print axioms nested_recovered

def controls {X : Type} (g : X → X → X) (e x : X) :=
  (g (g (g x x) x) e, g x (g x x))

example : (∀ x y z : Bool, (fun _ b => b) ((fun _ b => b) x y) z =
    (fun _ b => b) x ((fun _ b => b) y z)) ∧
    (∀ x : Bool, (fun _ b => b) false x = x) ∧
    controls (fun _ b => b) false true = (false, true) := by decide

def nonassoc (x y : Fin 3) : Fin 3 :=
  if x = 0 then y else if y = 0 then x else if x = 1 ∧ y = 1 then 2 else x

example : (∀ x, nonassoc 0 x = x ∧ nonassoc x 0 = x) ∧
    controls nonassoc 0 1 = (2, 1) := by decide

def sampleOut (x y : Word) : Word :=
  (StackMachine.run (supply (n := user_profile) appendWord user_taggedOps)
      ((compile (StackMachine.target _ (supply (n := user_profile) appendWord user_taggedOps))
        (emit (asHandler (extract requestTri)) user_capture)).code [])
      (((), x, y), ())).1
#eval sampleOut [red] []
#eval sampleOut [] [red]
end Capability
