import Codec
import Frames

namespace Capability
open AuthorText SquareKit.Author
variable {S A B : Type} {n : S → Nat}

def Relates (R : A → B → Prop) (d : Ops n A) (e : Ops n B) :=
  ∀ i x y, (∀ j, R (x j) (y j)) → R (d i x) (e i y)

/-- The two projections of a relation witness preserve all operations.
Apply the installed author's existing transport theorem to each. -/
theorem related (R : A → B → Prop) (h : Handler n) (law : Law h)
    (f : A → A → A) (g : B → B → B) (d : Ops n A) (e : Ops n B)
    (hf : ∀ a b x y, R a x → R b y → R (f a b) (g x y)) (hd : Relates R d e)
    {x y : A} {u v : B} (hx : R x u) (hy : R y v) (t : user_Term) :
    R (fold (install h) f d x y t) (fold h g e u v t) := by
  let W := (Relational.witness ⟨A,B,R⟩).R
  let l : W → A := fun w => w.val.1
  let r : W → B := fun w => w.val.2
  let op : W → W → W := fun p q =>
    ⟨(f (l p) (l q), g (r p) (r q)),hf _ _ _ _ p.property q.property⟩
  let ops : Ops n W := fun i z =>
    ⟨(d i (l ∘ z), e i (r ∘ z)),hd _ _ _ (fun j => (z j).property)⟩
  let a : W := ⟨(x,u),hx⟩
  let b : W := ⟨(y,v),hy⟩
  have left := transport h law op f ops d l a b t (fun _ _ => rfl)
    (fun i z w eq => congrArg (d i) (funext eq))
  have right := transport h law op g ops e r a b t (fun _ _ => rfl)
    (fun i z w eq => congrArg (e i) (funext eq))
  rw [exact_install h law]
  exact left ▸ right ▸ (fold (install h) op ops a b t).property

end Capability

namespace BitFrame
open Phase SquareKit.Author FirstOrderCompiler AuthorText Capability MissingPoint

variable (d : Word → Option Word)

def Gives (x y : Word) (c : BinaryCode) (w : Word) :=
  Complete d (binaryValue Word appendWord c x y) w

theorem gives_app (x y : Word) (a b : BinaryCode) (u v : Word)
    (l : Gives d x y a u) (r : Gives d x y b v) :
    Gives d x y (op a b) (appendWord u v) := Complete.app l r

/-- Three local goals suffice for every scoped term. Neither input
fragment needs to decode by itself. -/
theorem sufficient (a b x y : Word) (l : Complete d (a ++ a) x)
    (r : Complete d (b ++ b) y) (reset : Complete d (a ++ b) []) (t : user_Term) :
    Gives d a b (Frames.framed t) (user_direct t x y) := by
  exact related (Gives d a b) (n := user_zero) user_active constant op appendWord
    (fun _ _ => op user_X user_Y) user_blankOps
    (gives_app _ _ _) (fun _ _ _ _ => reset)
    (x := op user_X user_X) (y := op user_Y user_Y) (u := x) (v := y) l r t

theorem observed (x y : Word) (t : user_Term) :
    Gives (scan start) (token false x) (token true y) (Frames.framed t) (user_direct t x y) :=
  sufficient _ _ _ x y (pair false false x x) (pair true true y y) (pair false true x y) t

theorem executes (x y : Word) (t : user_Term) (s : Tail) (z : StackOf s) :
    Prod.map (scan start) id
        (binaryRun Word appendWord s (Frames.framed t) (token false x) (token true y) z) =
      (some (user_direct t x y),z) := by
  rw [SquareKit.Author.executes]
  exact Prod.ext (Complete.result (observed x y t) rfl) rfl

end BitFrame

namespace BitFrame
open SquareKit.Author MissingPoint AuthorText Capability Phase

def rawOps : Ops user_profile BinaryCode
  | false, _ => op user_X user_Y
  | true, v => op (v (firstSlot nilIndex)) (v (firstSlot nilIndex))

def doubleOps : Ops user_profile Word
  | false, _ => []
  | true, v => appendWord (v (firstSlot nilIndex)) (v (firstSlot nilIndex))

def doubleCode (t : user_Term) : BinaryCode :=
  lower (n := user_profile) user_taggedHandler op rawOps (op user_X user_X) (op user_Y user_Y) t

theorem encoded_double (x y : Word) (t : user_Term) :
    Gives (scan start) (token false x) (token true y) (doubleCode t)
      (fold (n := user_profile) user_taggedHandler appendWord doubleOps x y t) := by
  apply related (Gives (scan start) (token false x) (token true y))
    (n := user_profile) user_taggedHandler unary op appendWord rawOps doubleOps
    (gives_app _ _ _) _ (x := op user_X user_X) (y := op user_Y user_Y)
    (u := x) (v := y) (pair false false x x) (pair true true y y) t
  intro i a b h
  cases i
  · exact pair false true x y
  · exact gives_app _ _ _ _ _ _ _ (h _) (h _)

theorem capture (x y : Word) (s : Tail) (z : StackOf s) :
    Prod.map (scan start) id
      (binaryRun Word appendWord s (doubleCode user_capture) (token false x) (token true y) z) =
      (some ((y ++ y) ++ (x ++ x)),z) := by
  rw [SquareKit.Author.executes]
  have h := Complete.result (encoded_double x y user_capture) rfl
  exact Prod.ext h rfl

end BitFrame
