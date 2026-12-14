import Witness

namespace SelectionTrial.Many.Trial

example : ¬∃ tests : Fin 1 → Input 3, Separates tests := by
  rw [sharp (by decide)]
  decide

example : ∃ tests : Fin 2 → Input 3, Separates tests := by
  rw [sharp (by decide)]
  decide

example : applyArgs 3 AuthorText.user_pick = eval target :=
  identifies tests tiny ⟨target,example_accepted.2.2⟩ (by decide +kernel)

def alternate : Names := [("a","p"),("b","q"),("c","r")]
def other : Pick alternate.length := replace target (Fin.cast (by decide))

example : eval other = eval target := rename (ys := alternate) (xs := names) rfl target

example : eval (replace target Fin.castSucc) = fun x => eval target (fun i => x i.castSucc) :=
  funext (weaken target)

example : applyArgs 3 AuthorText.user_pick ≠ eval (⟨2,by decide⟩,.parity) := by
  intro eq
  have bad := congrFun eq (tests 1)
  exact (by decide : (1 : Nat) ≠ 0) bad

example (g : Telescope 3) (h : applyArgs 3 g = eval target) :
    g = AuthorText.user_pick :=
  applyArgs_injective 3 (h.trans example_accepted.2.2.symm)

open SquareKit.Internal.CoreSyntax

example :
    (nest .lam 1 (selected 2)).subst (pairSub (index (0 : Fin 2))) =
      nest .lam 1 (selected 4) :=
  under_pair (0 : Fin 2)

example : (nest .lam 1 (selected 2)).subst (pairSub (index (0 : Fin 2))) ≠
    nest .lam 1 (selected 0) := by
  rw [under_pair]
  intro h
  simp [nest,selected,index] at h

end SelectionTrial.Many.Trial
