import SquareKit.FirstOrderEvidence
import Turn

/-! Checking declared images suffices for a derived open equation. -/
set_option warningAsError true
namespace LawTrial
open SquareKit.FiniteTheory FirstOrderCompiler Equation Term
open TurnTrial (A B C first second basic changed)

abbrev T (σ : Vocabulary) := Program σ

def x : T σ := .var (.there .here)
def v : T σ := .var .here
def turn (u w : Expr A Γ) : Expr A Γ :=
  .prim (.call ⟨"turn",.binary⟩ (by decide)) (.pair u w)
def start : T A := .prim (.call ⟨"start",.nullary⟩ (by decide)) .unit
def useAgain : Expr A (.base :: Inputs) :=
  turn (.var .here) (.var (.there .here))
def useTwice : Expr A (.base :: Inputs) := turn (.var .here) (.var .here)

def source : Bool → Equation (Op A)
  | false => equate (.letE (turn x v) useAgain) x
  | true => equate (.letE start useTwice) start

def mix (a b : Expr B Γ) : Expr B Γ :=
  .prim (.call ⟨"mix",.binary⟩ (by decide)) (.pair a b)
def seed : T B := .prim (.call ⟨"seed",.nullary⟩ (by decide)) .unit

def middle : Bool → Equation (Op B)
  | false => equate (mix v (mix v x)) x
  | true => equate (mix seed seed) seed

def flip (u w : T B) : T B := mix (.snd (.pair u w)) (.fst (.pair u w))

abbrev Pr (u w : T B) := Proof middle (equate u w)

def join {u v w : T B} (d : Pr u v) (e : Pr v w) : Pr u w :=
  two (.trans u v w) d e

theorem remove (u t : T B) :
    subst (single u) (rename (fun z => .there z) t) = t := by
  rw [← subst_rename_vars, subst_comp]
  exact subst_ident t

def underLeft (t : T B) {u w : T B} (d : Pr u w) : Pr (mix u t) (mix w t) := by
  let ctx := mix (.var (.here (Γ := Inputs))) (rename (fun z => .there z) t)
  have r := one (.use u w ctx) d
  change Pr (mix u _) (mix w _) at r
  simp only [remove] at r
  exact r

def underRight (t : T B) {u w : T B} (d : Pr u w) : Pr (mix t u) (mix t w) := by
  let ctx := mix (rename (fun z => .there z) t) (.var (.here (Γ := Inputs)))
  have r := one (.use u w ctx) d
  change Pr (mix _ u) (mix _ w) at r
  simp only [remove] at r
  exact r

def ordered (u w : T B) : Pr (flip u w) (mix w u) :=
  join (underLeft _ (zero (.snd u w))) (underRight _ (zero (.fst u w)))

def certifyFirst : ∀ k, Proof middle (image first (source k))
  | false =>
    join (zero (.beta (flip x v)
      (mix (.snd (.pair (.var .here) (.var (.there .here))))
        (.fst (.pair (.var .here) (.var (.there .here)))))))
      (join (ordered (flip x v) v)
        (join (underRight v (ordered x v)) (zero (.law false))))
  | true =>
    join (zero (.beta seed
      (mix (.snd (.pair (.var .here) (.var .here)))
        (.fst (.pair (.var .here) (.var .here))))))
      (join (ordered seed seed) (zero (.law true)))

def shifted (u w : T C) : T C :=
  .letE (.prim TurnTrial.diff (.pair (.fst (.pair u w)) (.snd (.pair u w))))
    (.prim TurnTrial.shift (.var .here))
def point : T C := .prim TurnTrial.zero .unit

def finalLaws : Bool → Equation (Op C)
  | false => equate x (shifted v (shifted v x))
  | true => equate point (shifted point point)

def certifySecond : ∀ k, Proof finalLaws (image second (middle k))
  | false => one (.symm x (shifted v (shifted v x))) (zero (.law false))
  | true => one (.symm point (shifted point point)) (zero (.law true))

def replace : Sub (Op A) Inputs Inputs :=
  Sub.pair (Sub.pair Sub.terminal (.letE start useTwice)) v

def goal := equate (subst replace (.letE (turn x v) useAgain)) start

def proof : Proof source goal :=
  two (.trans _ (.letE start useTwice) start)
    (one (.inst (.letE (turn x v) useAgain) x replace) (zero (.law false)))
    (zero (.law true))

def transported : Proof finalLaws (image second (image first goal)) :=
  (SquareKit.Institutions.ProofMap.comp (proofMap second certifySecond)
    (proofMap first certifyFirst)).map goal proof

theorem valid : ∀ k, Holds (meaning changed) (finalLaws k) := by
  intro k
  cases k <;> rintro ⟨⟨⟨⟩,a⟩,b⟩
  all_goals
    change @Eq (Value 3) _ _
    apply Fin.ext
    change Value 3 at a b
    revert a b
    decide +kernel

def weak (_ : Unit) := finalLaws false

theorem weak_valid : ∀ k, Holds (meaning basic) (weak k) := by
  intro k
  cases k
  rintro ⟨⟨⟨⟩,a⟩,b⟩
  change @Eq (Value 3) _ _
  apply Fin.ext
  change Value 3 at a b
  revert a b
  decide +kernel

theorem missing : ¬ Nonempty (Proof weak (image second (middle true))) := by
  rintro ⟨d⟩
  have e := sound (meaning basic) weak_valid d (((),0),0)
  exact (by decide : (2 : Value 3) ≠ 0) e

theorem goal_missing : ¬ Nonempty (Proof weak (image second (image first goal))) := by
  rintro ⟨d⟩
  have e := sound (meaning basic) weak_valid d (((),0),0)
  exact (by decide : (2 : Value 3) ≠ 0) e

example : used proof = [false,true] := by decide +kernel
example : used transported = [false,true] := by decide +kernel

end LawTrial
