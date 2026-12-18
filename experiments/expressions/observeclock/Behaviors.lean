import Bounded

set_option autoImplicit false
set_option warningAsError true

namespace Bounded
variable {I O S T : Type}

/-- Every position has a response for each possible next command. -/
abbrev Behavior (I O : Type) := List I → I → O

def inspect : Step (Behavior I O) I O := fun b i =>
  (b [] i, fun w => b (i :: w))

def unfoldAt (p : Step S I O) (s : S) : Behavior I O :=
  fun w i => (p (run p s w).2 i).1

def Square (p : Step S I O) (q : Step T I O) (f : S → T) : Prop :=
  ∀ s i, q (f s) i = Prod.map id f (p s i)

theorem unfolds (p : Step S I O) : Square p inspect (unfoldAt p) := fun _ _ => rfl

theorem unique (p : Step S I O) (f : S → Behavior I O) (h : Square p inspect f) :
    f = unfoldAt p := by
  funext s w i
  induction w generalizing s with
  | nil => exact congrArg Prod.fst (h s i)
  | cons a w ih =>
    exact (congrFun (congrFun (congrArg Prod.snd (h s a)) w) i).trans (ih _)

/-- Graph bisimulation lifted to all words, including the saved successor. -/
theorem cuts {p : Step S I O} {q : Step T I O} {f : S → T}
    (h : Square p q f) (s : S) (w : List I) :
    run q (f s) w = Prod.map id f (run p s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp only [run,h s a,Prod.map_fst,Prod.map_snd,ih]; rfl

theorem replay {p : Step S I O} (s : S) (w : List I) :
    run inspect (unfoldAt p s) w = Prod.map id (unfoldAt p) (run p s w) :=
  cuts (unfolds p) s w

theorem composite {p : Step S I O} {q : Step T I O} {f : S → T}
    (h : Square p q f) : Square p inspect (unfoldAt q ∘ f) := by
  intro s i
  rw [Function.comp_apply,unfolds q _ i,h]
  rfl

theorem coinduct {p : Step S I O} {q : Step T I O} {f : S → T}
    (h : Square p q f) : unfoldAt q ∘ f = unfoldAt p :=
  unique p _ (composite h)

theorem determines (a b : Behavior I O) :
    a = b ↔ ∀ w i, a w i = b w i :=
  ⟨fun h _ _ => h ▸ rfl, fun h => funext fun w => funext (h w)⟩

theorem serve_square {p : Step S Unit Reply} {q : Step T Unit Reply} {f : S → T}
    (h : Square p q f) : Square (serve p) (serve q) (Option.map f) := by
  rintro (_|s) (_|_) <;> simp [serve,show ∀ s i, q (f s) i = Prod.map id f (p s i) from h,Prod.map]

/-- No fixed maximum history length suffices even for a single command. -/
theorem later (n : Nat) :
    ∃ a b : Behavior Unit Reply, a ≠ b ∧ ∀ w : List Unit, w.length ≤ n → a w () = b w () := by
  refine ⟨fun _ _ => .quiet, fun w _ => if w.length ≤ n then .quiet else .ended, ?_,
    fun _ h => (ite_eq_left h).symm⟩
  intro h
  have clash := congrFun (congrFun h (List.replicate (n+1) ())) ()
  simp at clash

end Bounded
