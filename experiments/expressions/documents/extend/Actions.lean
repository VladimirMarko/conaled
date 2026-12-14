import Vocabulary

namespace EditExtension
open SquareKit.GuardedTheory DocumentEdit
open SquareKit.GuardedTheory.OperationRelation

variable {A B : Type} {s : A → Bool → A} {t : B → Bool → B}

def old (s : A → Bool → A) : (o : Old) → (Fin (arity o) → Arr A) → Arr A
  | .skip, _ => id
  | .add i b, _ => stamp s i b
  | .copy i, _ => copy i
  | .seq, xs => xs (1 : Fin 2) ∘ xs (0 : Fin 2)
  | .scoped, xs => restore (xs (0 : Fin 1))

def basicActions (s : A → Bool → A) : Algebra basic where
  Carrier := Arr A
  operation := old s
  Predicate p := nomatch p

def choose (f g : Arr A) : Arr A := fun p => ((f p).1,(g p).2)

def actions (s : A → Bool → A) : Algebra full := extend (Arr A) (old s) choose

def evalOld (s : A → Bool → A) (e : Base) : Arr A := e.eval (basicActions s) Empty.elim

def eval (s : A → Bool → A) (e : Program) : Arr A := e.eval (actions s) Empty.elim

theorem encode_action (s : A → Bool → A) (p : Edit) : evalOld s (encode p) = act s p := by
  induction p with
  | skip | add _ _ | copy _ => rfl
  | seq p q ih jh =>
    have joined := congrArg₂ (fun f g : Arr A => g ∘ f) ih jh
    exact joined
  | «scoped» p ih => exact congrArg restore ih

theorem restrict (s : A → Bool → A) (p : Base) :
    eval s (p.inl more) = evalOld s p :=
  Term.eval_inl (actions s) p Empty.elim

theorem unchanged (s : A → Bool → A) (p : Edit) : eval s (inc p) = act s p :=
  (restrict s _).trans (encode_action s p)

def Related (f : A → B) (x : Arr A) (y : Arr B) := ∀ a, both f (x a) = y (both f a)

theorem base_cases (f : A → B) (h : ∀ a b, f (s a b) = t (f a) b) :
    Closed (basicActions s) (basicActions t) (Related f) := by
  intro o x y r a
  cases o with
  | skip => rfl
  | add i b => exact simulate f h (.add i b) a
  | copy i => exact simulate f h (.copy i) a
  | seq =>
    have outer := r (1 : Fin 2) (x (0 : Fin 2) a)
    exact outer.trans (congrArg (y (1 : Fin 2)) (r (0 : Fin 2) a))
  | «scoped» =>
    have body := congrArg Prod.snd (r (0 : Fin 1) a)
    exact Prod.ext rfl body

theorem extended (f : A → B) (h : ∀ a b, f (s a b) = t (f a) b) :
    Closed (actions s) (actions t) (Related f) := by
  apply (closed_sum (S := basic) (T := more) (M := actions s) (N := actions t) (Related f)).mpr
  refine ⟨base_cases f h,?_⟩
  intro _ x y r a
  have left := congrArg Prod.fst (r (0 : Fin 2) a)
  have right := congrArg Prod.snd (r (1 : Fin 2) a)
  exact Prod.ext left right

end EditExtension
