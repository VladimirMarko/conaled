import Alternative
open Starter Alternative SquareKit.Author
namespace Bridge

inductive Symbol where
  | cat | peel | cut

def sig : Binding := bindingSignature Symbol
  (fun | .cat => 2 | .peel | .cut => 3)
  (fun | .peel, 2 | .cut, 2 => 2 | .cut, 1 => 1 | _, _ => 0)

def slotOf : Part → Fin 2
  | .head => 0
  | .tail => 1

def sideOf : Side → Fin 2
  | .before => 0
  | .after => 1

def whole (_ : Unit) : Fin 1 := 0

def lower : {V W : Type} → Term V → (V → W) → Raw sig W
  | _, _, .var x, f => .var (f x)
  | _, _, .cat l r, f =>
    .app Symbol.cat (Fin.cases (lower l (Sum.inr ∘ f))
      (Fin.cases (lower r (Sum.inr ∘ f)) (noCases _)))
  | _, _, .peel s e b, f =>
    .app Symbol.peel (Fin.cases (lower s (Sum.inr ∘ f))
      (Fin.cases (lower e (Sum.inr ∘ f))
        (Fin.cases (lower b (Sum.map slotOf f)) (noCases _))))
  | _, _, .cut s e b, f =>
    .app Symbol.cut (Fin.cases (lower s (Sum.inr ∘ f))
      (Fin.cases (lower e (Sum.map whole f))
        (Fin.cases (lower b (Sum.map sideOf f)) (noCases _))))

def pair (h : Bool) (t : Word) : Fin 2 → Word :=
  Fin.cases [h] (fun _ => t)

def halves (a b : Word) : Fin 2 → Word := Fin.cases a (fun _ => b)

def action : ActionOn sig Word
  | Symbol.cat, a => a (0 : Fin 2) Fin.elim0 ++ a (1 : Fin 2) Fin.elim0
  | Symbol.peel, a =>
    match a (0 : Fin 3) Fin.elim0 with
    | [] => a (1 : Fin 3) Fin.elim0
    | h :: t => a (2 : Fin 3) (pair h t)
  | Symbol.cut, a =>
    let w := a (0 : Fin 3) Fin.elim0
    match split w with
    | none => a (1 : Fin 3) (fun _ => w)
    | some (p,t) => a (2 : Fin 3) (halves p t)

def read {W : Type} (t : Raw sig W) (δ : W → Word) := meaningOf sig Word action W δ t

theorem preserve {V W : Type} (a : Term V) (f : V → W) (ρ : V → Word) (δ : W → Word)
    (vars : ∀ x, δ (f x) = ρ x) :
    read (lower a f) δ = meaning a ρ := by
  induction a generalizing W with
  | var x => exact vars x
  | cat l r ihl ihr =>
    exact congrArg₂ (· ++ ·)
      (ihl (Sum.inr (α := Fin 0) ∘ f) ρ (Sum.elim Fin.elim0 δ) vars)
      (ihr (Sum.inr (α := Fin 0) ∘ f) ρ (Sum.elim Fin.elim0 δ) vars)
  | peel s e b ihs ihe ihb =>
    change (match read (lower s (Sum.inr (α := Fin 0) ∘ f)) (Sum.elim Fin.elim0 δ) with
      | [] => read (lower e (Sum.inr (α := Fin 0) ∘ f)) (Sum.elim Fin.elim0 δ)
      | h :: t => read (lower b (Sum.map slotOf f)) (Sum.elim (pair h t) δ)) = _
    rw [ihs (Sum.inr (α := Fin 0) ∘ f) ρ (Sum.elim Fin.elim0 δ) vars, meaning]
    cases meaning s ρ with
    | nil => exact ihe (Sum.inr (α := Fin 0) ∘ f) ρ (Sum.elim Fin.elim0 δ) vars
    | cons h t =>
      apply ihb
      intro v
      cases v with
      | inl slot => cases slot <;> rfl
      | inr x => exact vars x
  | cut s e b ihs ihe ihb =>
    change (let w := read (lower s (Sum.inr (α := Fin 0) ∘ f)) (Sum.elim Fin.elim0 δ)
            match split w with
            | none => read (lower e (Sum.map whole f)) (Sum.elim (fun _ => w) δ)
            | some (p,t) => read (lower b (Sum.map sideOf f)) (Sum.elim (halves p t) δ)) = _
    rw [ihs (Sum.inr (α := Fin 0) ∘ f) ρ (Sum.elim Fin.elim0 δ) vars, meaning]
    dsimp only
    cases split (meaning s ρ) with
    | none =>
      apply ihe
      intro v
      cases v with
      | inl => rfl
      | inr x => exact vars x
    | some pair =>
      obtain ⟨a,t⟩ := pair
      apply ihb
      intro v
      cases v with
      | inl slot => cases slot <;> rfl
      | inr x => exact vars x

theorem recover (p : Word × Word) :
    read (lower source id) (valuation p) = entry.execute p :=
  (preserve source id _ _ (fun _ => rfl)).trans (agreement source (valuation p)).symm

theorem subst_meaning {V W : Type} (a : Term V) (σ : V → Raw sig W) (δ : W → Word) :
    read (replaceAll sig V W σ (lower a id)) δ =
      meaning a (fun x => read (σ x) δ) :=
  (substitution sig Word action V W δ σ (lower a id)).trans
    (preserve a id _ _ (fun _ => rfl))

theorem swap (p : Word × Word) :
    read (replaceAll sig Input Input
      (fun | .x => .var .y | .y => .var .x) (lower source id)) (valuation p) =
      answer (p.2,p.1) := by
  rw [subst_meaning]
  apply Eq.trans _ (selected (p.2,p.1))
  apply congrArg (meaning source)
  funext i
  cases i <;> rfl

theorem cut_swap (p : Word × Word) :
    read (replaceAll sig Input Input
      (fun | .x => .var .y | .y => .var .x) (lower cutSource id)) (valuation p) =
      cutEntry.execute (p.2,p.1) := by
  rw [subst_meaning, cut_installed]
  apply Eq.trans _ (cut_selected (p.2,p.1))
  apply congrArg (meaning cutSource)
  funext i
  cases i <;> rfl

#print axioms cut_swap
#print axioms preserve
#print axioms recover
#print axioms subst_meaning
#print axioms swap
#check @preserve
#check @subst_meaning
end Bridge
