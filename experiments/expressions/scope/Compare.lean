import Direct
import Project

namespace ScopedWords
open AuthorText SquareKit.Author

def lift (f : V → W) : Option V → user_More W
  | none => recent user_one W (firstSlot 0)
  | some i => earlier user_one W (f i)

def encode : {V W : Type} → (V → W) → Tree V → user_Expr W
  | _, _, f, .var i => user_ref _ (f i)
  | _, _, f, .join l r => user_cat _ (encode f l) (encode f r)
  | _, _, f, .bind p b => user_local _ (encode f p) (encode (lift f) b)

variable (op : A → A → A) (a : A)

def interpret (u : V → A) (p : user_Expr V) : A :=
  meaningOf user_language A (user_action A op a) V u p

theorem weaken (u : V → A) (p : user_Expr V) :
    interpret op a (Sum.elim (user_ignore A a) u) (beneath user_language V 0 p) =
      interpret op a u p :=
  (interpretOp user_language A (user_action A op a)).rename
    (Sum.elim (user_ignore A a) u) Sum.inr p

theorem encoding (p : Tree V) (f : V → W) (u : W → A) :
    interpret op a u (encode f p) = read op (u ∘ f) p := by
  induction p generalizing W with
  | var => rfl
  | join l r ih jh =>
    exact congrArg₂ op ((weaken op a u _).trans (ih f u)) ((weaken op a u _).trans (jh f u))
  | bind p b ih jh =>
    let v := interpret op a (Sum.elim (user_ignore A a) u) (beneath user_language W 0 (encode f p))
    have h : v = read op (u ∘ f) p := (weaken op a u _).trans (ih f u)
    let w := Sum.elim (user_newSlot A v) u
    change interpret op a w (encode (lift f) b) = read op (push (u ∘ f) (read op (u ∘ f) p)) b
    refine (jh (lift f) w).trans ?_
    apply congrArg (fun ρ => read op ρ b)
    funext i
    cases i
    · exact h
    · rfl

theorem same_code (p : Tree Bool) : user_lower (encode id p) = lower p := by
  have h : user_targets = slots := by funext i; cases i <;> rfl
  unfold user_lower user_code
  rw [h]
  exact encoding call user_X p id slots

theorem same_answer (p : Tree Bool) (x y : Word) :
    user_direct (encode id p) x y = direct p x y := by
  have h : user_values x y = input x y := by funext i; cases i <;> rfl
  unfold user_direct user_words
  rw [h]
  exact encoding appendWord x p id (input x y)

theorem same_tree : user_example = encode id sample := rfl

theorem same_machine (p : Tree Bool) (s : Tail) (x y : Word) (z : StackOf s) :
    user_run (encode id p) s x y z = run p s x y z := by
  refine (user_verified (encode id p) s x y z).trans ?_
  rw [verified]
  exact congrArg (fun r => (r,z)) (same_answer p x y)

end ScopedWords

namespace ScopedWords
open SquareKit.Author AuthorText

/-- A legal change of binding. The last reference now selects u twice. -/
def captured : Tree Bool :=
  .bind (.join (.var false) (.var true))
    (.bind (.join (.var none) (.var (some false)))
      (.join (.var none) (.var none)))

theorem hidden : direct sample [] [] = direct captured [] [] := rfl

theorem visible : direct sample [false] [true] ≠ direct captured [false] [true] := by
  change [false,true,false,false,true] ≠ [false,true,false,false,true,false]
  decide

theorem visible_compiled (s : Tail) (z : StackOf s) :
    user_run user_example s [false] [true] z ≠
      user_run (encode id captured) s [false] [true] z := by
  rw [same_tree, same_machine, same_machine, verified, verified]
  exact fun h => visible (congrArg Prod.fst h)

end ScopedWords
