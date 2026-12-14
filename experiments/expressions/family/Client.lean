import Project
import Selected

namespace Installed

def Vars : Nat → Type
  | 0 => Bool
  | n+1 => _root_.AuthorText.user_More (Vars n)

def encode : {n : Nat} → _root_.ScopedFamily.Tree n → _root_.AuthorText.user_Expr (Vars n)
  | _, .input i => _root_.AuthorText.user_ref _ i
  | _, .here => _root_.AuthorText.user_here _
  | _, .outer t => _root_.AuthorText.user_outer _ (encode t)
  | _, .cat l r => _root_.AuthorText.user_cat _ (encode l) (encode r)
  | _, .bind p b => _root_.AuthorText.user_local _ (encode p) (encode b)

theorem program : _root_.AuthorText.user_example = encode _root_.selected.program := rfl

variable {A : Type} (f : A → A → A) (a : A)

theorem pair_action (p : _root_.AuthorText.user_Arg A _root_.SquareKit.Author.red) :
    _root_.AuthorText.user_action A f a _root_.SquareKit.Author.red p = f (p
      _root_.AuthorText.user_lhs (_root_.AuthorText.user_ignore A a)) (p
      _root_.AuthorText.user_rhs (_root_.AuthorText.user_ignore A a)) := rfl

theorem local_action (p : _root_.AuthorText.user_Arg A _root_.SquareKit.Author.blue) :
    _root_.AuthorText.user_action A f a _root_.SquareKit.Author.blue p =
      _root_.selected.action.eval f
      (p _root_.AuthorText.user_lhs (_root_.AuthorText.user_ignore A a)) (fun v => p
        _root_.AuthorText.user_rhs (_root_.AuthorText.user_newSlot A v)) := rfl

def interpret (u : V → A) (e : _root_.AuthorText.user_Expr V) :=
  _root_.SquareKit.Author.meaningOf _root_.AuthorText.user_language A
    (_root_.AuthorText.user_action A f a) V u e

theorem weaken (u : V → A) (e : _root_.AuthorText.user_Expr V) (k : Nat) (v : Fin k → A) :
    interpret f a (Sum.elim v u) (_root_.SquareKit.Author.beneath _root_.AuthorText.user_language
      V k e) = interpret f a u e :=
  (_root_.SquareKit.Author.interpretOp _root_.AuthorText.user_language A
    (_root_.AuthorText.user_action A f a)).rename (Sum.elim v u) Sum.inr e

def index : {n : Nat} → _root_.ScopedFamily.Slot n → Vars n
  | 0, i => i
  | _+1, i => Option.elim i (.inl (_root_.SquareKit.Author.firstSlot 0)) (fun x => .inr (index x))

theorem encoding (t : _root_.ScopedFamily.Tree n) (u : Vars n → A) :
    interpret f a u (encode t) = t.read _root_.selected.action f (u ∘ index (n := n)) := by
  induction t with
  | input => rfl
  | here => rfl
  | outer t ih =>
    exact ((_root_.SquareKit.Author.interpretOp _root_.AuthorText.user_language A
      (_root_.AuthorText.user_action A f a)).rename u Sum.inr (encode t)).trans
      (ih (fun i => u (.inr i)))
  | cat l r ih jh =>
    exact congrArg₂ f ((weaken f a u _ 0 (_root_.AuthorText.user_ignore A a)).trans (ih u))
      ((weaken f a u _ 0 (_root_.AuthorText.user_ignore A a)).trans (jh u))
  | bind p b ih jh =>
    let seed := interpret f a (Sum.elim (_root_.AuthorText.user_ignore A a) u)
      (_root_.SquareKit.Author.beneath _root_.AuthorText.user_language _ 0 (encode p))
    let body := fun v => interpret f a (Sum.elim (_root_.AuthorText.user_newSlot A v) u) (encode b)
    change _root_.selected.action.eval f seed body = _
    apply _root_.ScopedFamily.Recipe.related Eq f f (fun h k => congrArg₂ f h k)
    · exact (weaken f a u (encode p) 0 (_root_.AuthorText.user_ignore A a)).trans (ih u)
    · intro x y h
      subst y
      refine (jh (Sum.elim (_root_.AuthorText.user_newSlot A x) u)).trans ?_
      apply congrArg (fun v => b.read _root_.selected.action f v)
      funext i
      change Option _ at i
      cases i <;> rfl

theorem lowering : _root_.AuthorText.user_lower _root_.AuthorText.user_example =
  _root_.selected.code := by
  rw [program]
  have h : _root_.AuthorText.user_targets = fun i : Bool =>
      if i then _root_.SquareKit.Author.secondArg _root_.SquareKit.Author.binarySig else
        _root_.SquareKit.Author.firstArg _root_.SquareKit.Author.binarySig := by
    funext i
    cases i <;> rfl
  unfold _root_.AuthorText.user_lower _root_.AuthorText.user_code
  rw [h]
  exact encoding _root_.AuthorText.user_join _root_.AuthorText.user_X _root_.selected.program _

variable (s : _root_.SquareKit.Author.Tail) (x y : _root_.SquareKit.Author.Word)
  (z : _root_.SquareKit.Author.StackOf s)

theorem direct : _root_.AuthorText.user_direct _root_.AuthorText.user_example x y =
  _root_.selected.value _root_.List.append x y := by
  rw [program]
  have h : _root_.AuthorText.user_values x y = fun i : Bool => if i then y else x := by
    funext i
    cases i <;> rfl
  unfold _root_.AuthorText.user_direct _root_.AuthorText.user_words
  rw [h]
  exact encoding _root_.SquareKit.Author.appendWord x _root_.selected.program _

theorem execution : _root_.AuthorText.user_run _root_.AuthorText.user_example s x y z =
  (_root_.selected.value _root_.List.append x y, z) := by
  unfold _root_.AuthorText.user_run
  rw [lowering]
  exact _root_.selected.executes _root_.SquareKit.Author.appendWord s x y z

theorem correspondence {base live bytes plan}
    (h : _root_.ScopedFamily.check base live bytes = .ok plan) (picked : plan = _root_.selected) :
    ∃ es, _root_.AuthorSource.readFile bytes = some es ∧ _root_.AuthorSource.Corresponds base live
      [] es ∧
      _root_.ScopedFamily.select es = .ok plan ∧ _root_.AuthorText.user_example = encode
        plan.program ∧
      _root_.AuthorText.user_lower _root_.AuthorText.user_example = plan.code ∧
      ∀ (s : _root_.SquareKit.Author.Tail) (x y : _root_.SquareKit.Author.Word)
        (z : _root_.SquareKit.Author.StackOf s),
        _root_.AuthorText.user_direct _root_.AuthorText.user_example x y = plan.value
          _root_.List.append x y ∧
        _root_.AuthorText.user_run _root_.AuthorText.user_example s x y z = (plan.value
          _root_.List.append x y, z) := by
  obtain ⟨es, src, agree, found⟩ := _root_.ScopedFamily.check_sound h
  subst plan
  exact ⟨es, src, agree, found, program, lowering, fun i u v w => ⟨direct u v, execution i u v w⟩⟩

#print axioms correspondence
#eval _root_.AuthorText.user_run _root_.AuthorText.user_example _root_.SquareKit.Author.singleTail
  [false] [true] (_root_.SquareKit.Author.pushTail [true,true])
end Installed
