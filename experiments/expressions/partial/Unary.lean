import Client
import SquareKit.FirstOrderSupport
namespace Capability.Partial
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Representation

def allowed : Support.Policy (Prim user_profile)
  | _, _, .call i => i
  | _, _, _ => true

def old : Recipe user_profile := recover (request (n := user_profile) user_taggedHandler)

def code : Term (Support.Allowed allowed) [.base] .base :=
  .prim ⟨.body,rfl⟩ (.prim ⟨.call blue,rfl⟩ (.pair (.var .here) .unit))

theorem chosen_code : Support.reduce allowed old = some code := rfl

theorem keep_code : Support.literal allowed old = some code := rfl

theorem exact_syntax : Interpretation.translate (Support.includeOp allowed) code = old :=
  (Support.literal_iff allowed old code).mp keep_code

theorem exact_meaning : Support.Implements allowed old code :=
  Support.exact_implementation allowed old code exact_syntax

def profile (_ : Unit) := 1

def narrow : Interpretation (Support.Allowed allowed) (Prim profile)
  | _, _, ⟨.join,_⟩ => .prim .join (.var .here)
  | _, _, ⟨.body,_⟩ => .prim .body (.var .here)
  | _, _, ⟨.call true,_⟩ => .prim (.call ()) (.var .here)
  | _, _, ⟨.call false,h⟩ => by contradiction

/-- Take the exact restricted recipe, with the unary provider indexed by Unit. -/
def smaller : Recipe profile :=
  Interpretation.translate narrow ((Support.literal allowed old).get (by rfl))

def tag : Handler profile := asHandler smaller

def ops (A : Type) (f : A → A) : Ops profile A := fun _ x => f (x ⟨0,Nat.zero_lt_succ _⟩)

theorem apply_tag (A : Type) (j : A → A → A) (u : A → A) (x : A) (b : A → A) :
    tag A j (ops A u) x b = b (u x) := rfl

def widen : Interpretation (Prim profile) (Prim user_profile)
  | _, _, .join => .prim .join (.var .here)
  | _, _, .body => .prim .body (.var .here)
  | _, _, .call _ => .prim (.call blue) (.var .here)

theorem same : Interpretation.translate widen smaller = old := rfl

def unaryOps : Ops profile Word := ops Word (fun w => snoc w blue)

theorem compiled (t : user_Term) (x y : Word) (s : Tail) (z : StackOf s) :
    run (n := profile) tag unaryOps t x y s z = (user_taggedDirect t x y,z) := by
  unfold run
  refine (correct (n := profile) tag (lawful smaller) appendWord unaryOps x y t s z).trans ?_
  rfl

theorem no_point (t : Term (Target profile) [.unit] .base) : False :=
  Empty.elim (eval (supply (n := profile) (fun x _ => x) (ops Empty id)) t ((),()))

theorem no_extension (i : Interpretation (Target user_profile) (Target profile)) : False :=
  no_point (i (.call red))

def needs : Recipe user_profile := .prim .body (.prim (.call red) .unit)

theorem rejects : Support.reduce allowed needs = none := rfl

theorem necessary : ¬ Support.Independent allowed needs := by
  intro h
  have e := (Support.complete allowed needs).mpr h
  rw [rejects] at e
  contradiction

#print axioms compiled
#print axioms Support.check_iff
#print axioms Support.exists_iff

end Capability.Partial
