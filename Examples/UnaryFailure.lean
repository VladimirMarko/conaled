import Examples.UnaryTable
import Mathlib.Data.List.Basic

namespace UnaryBody
open SquareKit SquareKit.FiniteGeneration SquareKit.Author
variable {I A B : Type}

abbrev Chain (I X : Type) := FinitaryTerm (Option I) (fun _ => 1) X

def decode {X : Type} : Chain I X → List (Option I)
  | .leaf _ => []
  | .node op xs => op :: decode (xs 0)

def product (xs : Enumeration A) (ys : Enumeration B) : Enumeration (A × B) where
  values := xs.values.flatMap fun x => ys.values.map (x,·)
  complete := by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x,xs.complete _,List.mem_map.mpr ⟨y,ys.complete _,rfl⟩⟩

structure Failure (R : A → B → Prop) (a : Model I A) (b : Model I B) where
  context : Type
  left : context → A
  right : context → B
  term : Raw (signature I) context
  related : ∀ v, R (left v) (right v)
  failed : ¬ R (a.eval left term) (b.eval right term)

theorem decode_eq (a : Model I A) (b : Model I B)
    (t : Chain I ↥({(id,id)} : Finset (Pair A B))) :
    (a.run (decode t), b.run (decode t)) = t.fold (step a b) Subtype.val := by
  induction t with
  | leaf x => exact (Finset.mem_singleton.mp x.property).symm
  | node op xs ih =>
    exact congrArg (fun p : Pair A B => (a.step op ∘ p.1, b.step op ∘ p.2)) (ih 0)

variable [Fintype I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def trace (os : Enumeration (Option I)) (a : Model I A) (b : Model I B) (ps : Enumeration (Pair A B))
    (p : ↥(table a b)) : {w // (a.run w,b.run w) = p.val} :=
  let t := explain (arity := fun _ => 1) os ps (step a b) {(id,id)} false p
  ⟨decode t.val,(decode_eq a b t.val).trans t.property⟩

/-- Once a body word fails, only ordinary input values are needed for
a witness. Prefer a closed probe whenever its inspection already fails. -/
def witness (R : A → B → Prop) [DecidableRel R] (a : Model I A) (b : Model I B)
    (xs : Enumeration A) (ys : Enumeration B) (w : List (Option I))
    (hp : ¬ Valid R a b (a.run w) (b.run w)) : Failure R a b := by
  by_cases test : R (a.inspect (a.run w)) (b.inspect (b.run w))
  · let inputs := product xs ys
    let wrong := fun z : A × B => R z.1 z.2 ∧ ¬ R (a.run w z.1) (b.run w z.2)
    have existsPair : ∃ z ∈ inputs.values, wrong z := by
      by_contra hn
      exact hp ⟨fun x y r => of_not_not (fun e => hn ⟨(x,y),inputs.complete _,r,e⟩),test⟩
    obtain ⟨⟨x,y⟩,_,rel,wrong⟩ := List.chooseX wrong inputs.values existsPair
    exact ⟨Unit,fun _ => x,fun _ => y,word w (),fun _ => rel,by simpa only [eval_word] using wrong⟩
  · exact ⟨Empty,Empty.elim,Empty.elim,probe w,fun v => v.elim,by simpa only [eval_probe] using test⟩

def counter (R : A → B → Prop) [DecidableRel R] (a : Model I A) (b : Model I B)
    (os : Enumeration (Option I)) (xs : Enumeration A) (ys : Enumeration B) (ps : Enumeration (Pair A B))
    (h : check R a b = false) : Failure R a b := by
  let bad := fun p : Pair A B => ¬ Valid R a b p.1 p.2
  let rows := ps.restrict (table a b)
  have ex : ∃ p ∈ rows.values, bad p.val := by
    by_contra hn
    have yes : check R a b = true := by
      rw [check, decide_eq_true_eq]
      exact fun p hp => of_not_not (fun e => hn ⟨⟨p,hp⟩,rows.complete _,e⟩)
    simp [yes] at h
  obtain ⟨p,_,hp⟩ := List.chooseX (fun p => bad p.val) rows.values ex
  obtain ⟨w,e⟩ := trace os a b ps p
  rw [← e] at hp
  exact witness R a b xs ys w hp

end UnaryBody
