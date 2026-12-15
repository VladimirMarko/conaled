import Starter

namespace Peel

open Starter SquareKit.Author

inductive Op where
  | cat
  | peel

def sig := bindingSignature Op
  (fun | .cat => 2 | .peel => 3)
  (fun | .peel, 2 => 2 | _, _ => 0)

abbrev Term := Raw sig
abbrev Args (V : Type) (s : Op) := ∀ i, Children sig V s i

/-- A big-step semantics. No premise evaluates an unselected branch. -/
inductive Gives : {V : Type} → (V → Word) → Term V → Word → Prop where
  | var {V : Type} {ρ : V → Word} (x : V) : Gives ρ (.var x) (ρ x)
  | cat {V : Type} {ρ : V → Word} {a : Args V .cat} {l r : Word}
      (left : Gives (Sum.elim Fin.elim0 ρ) (a (0 : Fin 2)) l)
      (right : Gives (Sum.elim Fin.elim0 ρ) (a (1 : Fin 2)) r) :
      Gives ρ (.app Op.cat a) (l ++ r)
  | empty {V : Type} {ρ : V → Word} {a : Args V .peel} {out : Word}
      (subject : Gives (Sum.elim Fin.elim0 ρ) (a (0 : Fin 3)) [])
      (branch : Gives (Sum.elim Fin.elim0 ρ) (a (1 : Fin 3)) out) :
      Gives ρ (.app Op.peel a) out
  | cons {V : Type} {ρ : V → Word} {a : Args V .peel} {h : Bool} {t out : Word}
      (subject : Gives (Sum.elim Fin.elim0 ρ) (a (0 : Fin 3)) (h :: t))
      (branch : Gives (Sum.elim (fun i : Fin 2 => if i = 0 then [h] else t) ρ)
        (a (2 : Fin 3)) out) :
      Gives ρ (.app Op.peel a) out

def action : ActionOn sig Word
  | Op.cat, a => a (0 : Fin 2) Fin.elim0 ++ a (1 : Fin 2) Fin.elim0
  | Op.peel, a =>
    match a (0 : Fin 3) Fin.elim0 with
    | [] => a (1 : Fin 3) Fin.elim0
    | h :: t => a (2 : Fin 3) (Fin.cases (motive := fun _ => Word) [h] (fun _ => t))

variable {V W : Type}

def eval (ρ : V → Word) (e : Term V) := meaningOf sig Word action V ρ e

theorem eval_cat (ρ : V → Word) (a : Args V .cat) :
    eval ρ (.app Op.cat a) =
      eval (Sum.elim Fin.elim0 ρ) (a (0 : Fin 2)) ++
      eval (Sum.elim Fin.elim0 ρ) (a (1 : Fin 2)) := rfl

theorem eval_peel (ρ : V → Word) (a : Args V .peel) :
    eval ρ (.app Op.peel a) =
      match eval (Sum.elim Fin.elim0 ρ) (a (0 : Fin 3)) with
      | [] => eval (Sum.elim Fin.elim0 ρ) (a (1 : Fin 3))
      | h :: t => eval (Sum.elim (fun i : Fin 2 => if i = 0 then [h] else t) ρ) (a (2 : Fin 3)) := by
  have eq (h : Bool) (t : Word) :
      (Fin.cases (motive := fun _ => Word) [h] (fun _ : Fin 1 => t) : Fin 2 → Word) =
        fun i => if i = 0 then [h] else t := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp
  change (match eval (Sum.elim Fin.elim0 ρ) (a (0 : Fin 3)) with
    | [] => eval (Sum.elim Fin.elim0 ρ) (a (1 : Fin 3))
    | h :: t => eval
        (Sum.elim (Fin.cases (motive := fun _ => Word) [h] (fun _ : Fin 1 => t)) ρ) (a (2 : Fin 3))) = _
  cases eval (Sum.elim Fin.elim0 ρ) (a (0 : Fin 3)) <;> simp only [eq]

theorem Gives.sound {ρ : V → Word} {e : Term V} {w : Word}
    (d : Gives ρ e w) : eval ρ e = w := by
  induction d with
  | var => rfl
  | cat _ _ l r => rw [eval_cat, l, r]
  | empty _ _ s b =>
    rw [eval_peel, s]
    exact b
  | cons _ _ s b =>
    rw [eval_peel, s]
    exact b

theorem complete (ρ : V → Word) (e : Term V) : Gives ρ e (eval ρ e) := by
  induction e with
  | var x => exact .var x
  | app s a ih =>
    cases s with
    | cat =>
      rw [eval_cat]
      exact .cat (ih _ _) (ih _ _)
    | peel =>
      rw [eval_peel]
      have subj := ih (0 : Fin 3) (Sum.elim Fin.elim0 ρ)
      cases eqn : eval (Sum.elim Fin.elim0 ρ) (a (0 : Fin 3)) with
      | nil => exact .empty (eqn ▸ subj) (ih (1 : Fin 3) (Sum.elim Fin.elim0 ρ))
      | cons h t => exact .cons (eqn ▸ subj) (ih (2 : Fin 3)
          (Sum.elim (fun i : Fin 2 => if i = 0 then [h] else t) ρ))

theorem agreement (ρ : V → Word) (e : Term V) (w : Word) :
    Gives ρ e w ↔ eval ρ e = w :=
  ⟨Gives.sound, fun h => h ▸ complete ρ e⟩

theorem gives_subst (ρ : W → Word) (σ : V → Term W) (e : Term V) (w : Word) :
    Gives ρ (replaceAll sig V W σ e) w ↔ Gives (fun x => eval ρ (σ x)) e w := by
  rw [agreement, agreement]
  unfold eval
  rw [substitution]

def cat (l r : Term V) : Term V :=
  operation sig V Op.cat (moreCases 1 (Children sig V Op.cat)
    (beneath sig V 0 l)
    (moreCases 0 _ (beneath sig V 0 r) (noCases _)))

def peel (x empty : Term V) (success : Term (Extended 2 V)) : Term V :=
  operation sig V Op.peel (moreCases 2 (Children sig V Op.peel)
    (beneath sig V 0 x)
    (moreCases 1 _ (beneath sig V 0 empty)
      (moreCases 0 _ success (noCases _))))

theorem eval_beneath (ρ : V → Word) (e : Term V) :
    eval (Sum.elim Fin.elim0 ρ) (beneath sig V 0 e) = eval ρ e :=
  (interpretOp sig Word action).rename _ Sum.inr e

theorem cat_apply (ρ : V → Word) (l r : Term V) :
    eval ρ (cat l r) = eval ρ l ++ eval ρ r := by
  unfold cat operation
  erw [eval_cat]
  exact congrArg₂ List.append (eval_beneath ρ l) (eval_beneath ρ r)

theorem peel_apply (ρ : V → Word) (x empty : Term V) (s : Term (Extended 2 V)) :
    eval ρ (peel x empty s) =
    match eval ρ x with
    | [] => eval ρ empty
    | h :: t => eval (Sum.elim (fun i : Fin 2 => if i = 0 then [h] else t) ρ) s := by
  unfold peel operation
  erw [eval_peel]
  change (match eval (Sum.elim Fin.elim0 ρ) (beneath sig V 0 x) with
    | [] => eval (Sum.elim Fin.elim0 ρ) (beneath sig V 0 empty)
    | h :: t => eval (Sum.elim (fun i : Fin 2 => if i = 0 then [h] else t) ρ) s) = _
  erw [eval_beneath, eval_beneath]

inductive Free where
  | x
  | y

def selected : Term Free :=
  let h : Extended 2 Free := .inl 0
  let t : Extended 2 Free := .inl 1
  let k : Extended 2 (Extended 2 Free) := .inl 0
  let u : Extended 2 (Extended 2 Free) := .inl 1
  peel (.var Free.x) (cat (.var Free.y) (.var Free.y))
    (peel (.var t) (cat (.var (.inr Free.y)) (.var h))
      (cat (.var u) (cat (.var (.inr h)) (cat (.var k)
        (cat (.var (.inr (.inr Free.y))) (.var (.inr t)))))))

def valuation (p : Word × Word) : Free → Word
  | .x => p.1
  | .y => p.2

def answer : Word → Word → Word
  | [], y => y ++ y
  | [h], y => y ++ [h]
  | h :: k :: u, y => u ++ [h, k] ++ y ++ (k :: u)

def execute (p : Word × Word) := eval (valuation p) selected

def expected (p : Word × Word) (out : Word) := out = answer p.1 p.2

theorem eval_var (ρ : V → Word) (v : V) : eval ρ (.var v) = ρ v := rfl

theorem selected_meaning (p : Word × Word) :
    Gives (valuation p) selected (answer p.1 p.2) := by
  rw [agreement]
  obtain ⟨x,y⟩ := p
  match x with
  | [] | [_] | _ :: _ :: _ =>
    simp [selected, peel_apply, cat_apply, eval_var, valuation, answer, List.append_assoc]

theorem checked (p : Word × Word) : expected p (execute p) :=
  (selected_meaning p).sound

def entry : AuthorProject.Entry (Word × Word) Word :=
  ⟨execute, expected, checked, parsePair, display⟩

theorem installed (x y : Word) :
    (∀ w, entry.spec (x,y) w ↔ w = answer x y) ∧
    (∀ w, entry.execute (x,y) = w ↔ Gives (valuation (x,y)) selected w) ∧
    entry.execute (x,y) = answer x y :=
  ⟨fun _ => Iff.rfl, fun _ => (agreement _ _ _).symm, entry.correct (x,y)⟩

theorem observed (args : List String) (x y : Word)
    (h : parsePair args = .ok (x,y)) :
    entry.parse args = .ok (x,y) ∧ entry.display (entry.execute (x,y)) = display (answer x y) :=
  ⟨h, congrArg display (installed x y).2.2⟩

end Peel

