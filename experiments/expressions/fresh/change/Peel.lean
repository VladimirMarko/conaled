import Starter

namespace Peel

open Starter SquareKit.Author

/-- Split once, retaining subsequent delimiters. -/
def firstOne : Word → Option (Word × Word)
  | [] => none
  | true :: b => some ([], b)
  | false :: z => (firstOne z).map fun (a,b) => (false :: a,b)

theorem firstOne_none (z : Word) : firstOne z = none ↔ true ∉ z := by
  induction z with
  | nil => simp [firstOne]
  | cons h z ih => cases h <;> simp [firstOne, ih]

theorem firstOne_sound (z a b : Word) (h : firstOne z = some (a,b)) :
    z = a ++ true :: b ∧ true ∉ a := by
  induction z generalizing a b with
  | nil => simp [firstOne] at h
  | cons bit z ih =>
    cases bit with
    | true =>
      simp [firstOne] at h
      obtain ⟨rfl,rfl⟩ := h
      simp
    | false =>
      cases e : firstOne z with
      | none => simp [firstOne,e] at h
      | some p =>
        obtain ⟨l,r⟩ := p
        obtain ⟨eqn,notMem⟩ := ih l r e
        simp [firstOne,e] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [eqn,notMem]

theorem firstOne_append (a b : Word) (h : true ∉ a) :
    firstOne (a ++ true :: b) = some (a,b) := by
  induction a with
  | nil => rfl
  | cons bit a ih =>
    cases bit with
    | true => simp at h
    | false =>
      simp at h
      simp [firstOne, ih h]

inductive Op where
  | cat
  | peel
  | cut

def sig := bindingSignature Op
  (fun | .cat => 2 | .peel => 3 | .cut => 3)
  (fun | .peel, 2 => 2 | .cut, 1 => 1 | .cut, 2 => 2 | _, _ => 0)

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
  | miss {V : Type} {ρ : V → Word} {a : Args V .cut} {z out : Word}
      (subject : Gives (Sum.elim Fin.elim0 ρ) (a (0 : Fin 3)) z)
      (absent : true ∉ z)
      (branch : Gives (Sum.elim (fun _ : Fin 1 => z) ρ) (a (1 : Fin 3)) out) :
      Gives ρ (.app Op.cut a) out
  | hit {V : Type} {ρ : V → Word} {a : Args V .cut} {l r out : Word}
      (subject : Gives (Sum.elim Fin.elim0 ρ) (a (0 : Fin 3)) (l ++ true :: r))
      (first : true ∉ l)
      (branch : Gives (Sum.elim (fun i : Fin 2 => if i = 0 then l else r) ρ)
        (a (2 : Fin 3)) out) :
      Gives ρ (.app Op.cut a) out

def action : ActionOn sig Word
  | Op.cat, a => a (0 : Fin 2) Fin.elim0 ++ a (1 : Fin 2) Fin.elim0
  | Op.peel, a =>
    match a (0 : Fin 3) Fin.elim0 with
    | [] => a (1 : Fin 3) Fin.elim0
    | h :: t => a (2 : Fin 3) (Fin.cases (motive := fun _ => Word) [h] (fun _ => t))
  | Op.cut, a =>
    let z := a (0 : Fin 3) Fin.elim0
    match firstOne z with
    | none => a (1 : Fin 3) (fun _ => z)
    | some (l,r) => a (2 : Fin 3) (fun i : Fin 2 => if i = 0 then l else r)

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

theorem eval_cut (ρ : V → Word) (a : Args V .cut) :
    eval ρ (.app Op.cut a) =
      match firstOne (eval (Sum.elim Fin.elim0 ρ) (a (0 : Fin 3))) with
      | none => eval (Sum.elim (fun _ : Fin 1 =>
          eval (Sum.elim Fin.elim0 ρ) (a (0 : Fin 3))) ρ) (a (1 : Fin 3))
      | some (l,r) => eval (Sum.elim (fun i : Fin 2 => if i = 0 then l else r) ρ)
          (a (2 : Fin 3)) := rfl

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
  | miss _ absent _ s b =>
    rw [eval_cut, s, (firstOne_none _).mpr absent]
    exact b
  | hit _ first _ s b =>
    rw [eval_cut, s, firstOne_append _ _ first]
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
    | cut =>
      rw [eval_cut]
      have subj := ih (0 : Fin 3) (Sum.elim Fin.elim0 ρ)
      cases eqn : firstOne (eval (Sum.elim Fin.elim0 ρ) (a (0 : Fin 3))) with
      | none =>
        exact .miss subj ((firstOne_none _).mp eqn)
          (ih (1 : Fin 3) (Sum.elim (fun _ : Fin 1 =>
            eval (Sum.elim Fin.elim0 ρ) (a (0 : Fin 3))) ρ))
      | some p =>
        obtain ⟨l,r⟩ := p
        obtain ⟨e,first⟩ := firstOne_sound _ _ _ eqn
        exact .hit (e ▸ subj) first
          (ih (2 : Fin 3) (Sum.elim (fun i : Fin 2 => if i = 0 then l else r) ρ))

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

def cut (x : Term V) (failure : Term (Extended 1 V))
    (success : Term (Extended 2 V)) : Term V :=
  operation sig V Op.cut (moreCases 2 (Children sig V Op.cut)
    (beneath sig V 0 x)
    (moreCases 1 _ failure (moreCases 0 _ success (noCases _))))

theorem cut_apply (ρ : V → Word) (x : Term V)
    (failure : Term (Extended 1 V)) (success : Term (Extended 2 V)) :
    eval ρ (cut x failure success) =
    match firstOne (eval ρ x) with
    | none => eval (Sum.elim (fun _ : Fin 1 => eval ρ x) ρ) failure
    | some (l,r) => eval (Sum.elim (fun i : Fin 2 => if i = 0 then l else r) ρ) success := by
  unfold cut operation
  erw [eval_cut]
  change (match firstOne (eval (Sum.elim Fin.elim0 ρ) (beneath sig V 0 x)) with
    | none => eval (Sum.elim (fun _ : Fin 1 =>
        eval (Sum.elim Fin.elim0 ρ) (beneath sig V 0 x)) ρ) failure
    | some (l,r) => eval (Sum.elim (fun i : Fin 2 => if i = 0 then l else r) ρ) success) = _
  erw [eval_beneath]

def cutSelected : Term Free :=
  let z : Extended 1 Free := .inl 0
  let a : Extended 2 Free := .inl 0
  let b : Extended 2 Free := .inl 1
  let h : Extended 2 (Extended 2 Free) := .inl 0
  let t : Extended 2 (Extended 2 Free) := .inl 1
  cut (cat (.var Free.x) (.var Free.y))
    (cat (.var z) (.var (.inr Free.x)))
    (peel (.var b) (cat (.var a) (.var (.inr Free.y)))
      (cat (.var t) (cat (.var (.inr a))
        (cat (.var h) (.var (.inr (.inr Free.x)))))))

def afterCut (x y a : Word) : Word → Word
  | [] => a ++ y
  | h :: t => t ++ a ++ [h] ++ x

def cutExpected (p : Word × Word) (out : Word) : Prop :=
  (true ∉ p.1 ++ p.2 → out = (p.1 ++ p.2) ++ p.1) ∧
  (∀ a b, p.1 ++ p.2 = a ++ true :: b → true ∉ a → out = afterCut p.1 p.2 a b)

def cutExecute (p : Word × Word) := eval (valuation p) cutSelected

theorem cutExpected_unique (p : Word × Word) {u v : Word}
    (hu : cutExpected p u) (hv : cutExpected p v) : u = v := by
  cases eqn : firstOne (p.1 ++ p.2) with
  | none =>
    have absent := (firstOne_none _).mp eqn
    exact (hu.1 absent).trans (hv.1 absent).symm
  | some pair =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨e,h⟩ := firstOne_sound _ _ _ eqn
    exact (hu.2 a b e h).trans (hv.2 a b e h).symm

theorem cutSelected_meaning (p : Word × Word) (w : Word) :
    Gives (valuation p) cutSelected w ↔ cutExpected p w := by
  rw [agreement]
  suffices correct : cutExpected p (eval (valuation p) cutSelected) from
    ⟨fun h => h ▸ correct, cutExpected_unique p correct⟩
  obtain ⟨x,y⟩ := p
  constructor
  · intro noOne
    have e := (firstOne_none _).mpr noOne
    simp [cutSelected, cut_apply, cat_apply, eval_var, valuation, e]
  · intro a b split first
    have e : firstOne (x ++ y) = some (a,b) := by
      rw [show x ++ y = _ from split, firstOne_append a b first]
    cases b <;> simp [cutSelected, cut_apply, cat_apply, eval_var, valuation, e,
      peel_apply, afterCut, List.append_assoc]

theorem cutChecked (p : Word × Word) : cutExpected p (cutExecute p) :=
  (cutSelected_meaning p _).mp (complete _ _)

def cutEntry : AuthorProject.Entry (Word × Word) Word :=
  ⟨cutExecute, cutExpected, cutChecked, parsePair, display⟩

theorem cutInstalled (x y w : Word) :
    (cutEntry.spec (x,y) w ↔ cutExpected (x,y) w) ∧
    (cutEntry.execute (x,y) = w ↔ Gives (valuation (x,y)) cutSelected w) ∧
    (cutEntry.execute (x,y) = w ↔ cutExpected (x,y) w) :=
  ⟨Iff.rfl, (agreement _ _ _).symm,
    ⟨fun h => h ▸ cutEntry.correct (x,y), cutExpected_unique _ (cutEntry.correct (x,y))⟩⟩

theorem cutObserved (args : List String) (x y w : Word)
    (h : parsePair args = .ok (x,y)) (hw : cutExpected (x,y) w) :
    cutEntry.parse args = .ok (x,y) ∧ cutEntry.display (cutEntry.execute (x,y)) = display w :=
  ⟨h, congrArg display ((cutInstalled x y w).2.2.mpr hw)⟩

end Peel
