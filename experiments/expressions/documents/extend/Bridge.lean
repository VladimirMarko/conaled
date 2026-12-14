import ExtensionRows
import Equivalent

namespace EditExtension
open AuthorText DocumentEdit EditComparison

def recoverWide (e : user_Wide) : Program :=
  e Program (inc .skip) (fun i b => inc (.add (field i) b)) (fun i => inc (.copy (field i)))
    sequence localize splice

theorem inc_seq (p q : Edit) : inc (.seq p q) = sequence (inc p) (inc q) := by
  change SquareKit.FinitaryTerm.node _ _ = SquareKit.FinitaryTerm.node _ _
  congr 1
  funext i
  change Fin 2 at i
  by_cases h : i.val = 0 <;> simp [inc,pair,h]

theorem earlier (p : Edit) :
    recoverWide (user_embed (EditComparison.encode p)) = inc p := by
  induction p with
  | skip => rfl
  | add i _ | copy i => cases i <;> rfl
  | seq p q ih jh => exact (congrArg₂ sequence ih jh).trans (inc_seq _ _).symm
  | «scoped» p ih => exact congrArg localize ih

theorem unchanged_tree {p : user_Edit} (h : user_Generated p) :
    recoverWide (user_embed p) = inc (recover p) :=
  (congrArg (fun t => recoverWide (user_embed t)) (uniform h)).symm.trans (earlier _)

theorem old_code (p : user_Edit) : user_wideCode (user_embed p) = user_term p := rfl

theorem views {p : user_Wide} (h : user_Extends p) {A : Type} (s : A → Bool → A) :
    user_extendAct A s p = eval s (recoverWide p) := by
  refine h (fun e => user_extendAct A s e = eval s (recoverWide e)) ?_ ?_ ?_ ?_
  · intro e g
    rw [unchanged_tree g,unchanged]
    exact (congrArg (user_act A s) (uniform g)).symm.trans (readback _ A s)
  · intro x y u v
    have joined := congrArg₂ (fun f g : Arr A => g ∘ f) u v
    exact joined
  · intro x u
    exact congrArg restore u
  · intro x y u v
    exact congrArg₂ choose u v

end EditExtension
