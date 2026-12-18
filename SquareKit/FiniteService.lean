import Init

/-! Finite command words with explicit residual state. The step and reply
types need not live in the universe of a parser's private state. -/
namespace SquareKit.FiniteService

universe u v w z
variable {S : Type u} {T : Type v} {I : Type w} {O : Type z}

abbrev Step (S : Type u) (I : Type w) (O : Type z) := S → I → O × S

def run (p : Step S I O) (s : S) : List I → List O × S
  | [] => ([], s)
  | i :: is =>
    let (o,t) := p s i
    let (os,u) := run p t is
    (o :: os,u)

def Square (p : Step S I O) (q : Step T I O) (f : S → T) : Prop :=
  ∀ s i, q (f s) i = Prod.map id f (p s i)

variable {p : Step S I O} {q : Step T I O} {f : S → T}

theorem cuts (h : Square p q f) (s : S) (w : List I) :
    run q (f s) w = Prod.map id f (run p s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp only [run, h s a, Prod.map_fst, Prod.map_snd, ih]; rfl

/-- Behaviour after any finite history, including one more answer. -/
abbrev Behavior (I : Type w) (O : Type z) := List I → I → O

def inspect : Step (Behavior I O) I O := fun b i => (b [] i, fun w => b (i :: w))

def unfoldAt (p : Step S I O) (s : S) : Behavior I O :=
  fun w i => (p (run p s w).2 i).1

theorem unfolds (p : Step S I O) : Square p inspect (unfoldAt p) := fun _ _ => rfl

theorem unique (p : Step S I O) (g : S → Behavior I O) (h : Square p inspect g) :
    g = unfoldAt p := by
  funext s w i
  induction w generalizing s with
  | nil => exact congrArg Prod.fst (h s i)
  | cons a w ih =>
    exact (congrFun (congrFun (congrArg Prod.snd (h s a)) w) i).trans (ih _)

theorem coinduct (h : Square p q f) : unfoldAt q ∘ f = unfoldAt p := by
  apply unique
  intro s i
  rw [Function.comp_apply, unfolds q _ i, h]
  rfl

end SquareKit.FiniteService
