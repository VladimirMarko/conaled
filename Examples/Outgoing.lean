import Applications.Incremental.Ordered.Reweight
import Examples.OddTransitions

/-! Express lamp action masks in output coordinates.
A join shifts the left list, allowing the right suffix to be shared. -/
namespace Examples.Outgoing
open Incremental.Ordered Sequences.OrderedSummary Examples.TransitionCodes Examples.OrderedRecognition Letter
open OddTransitions
variable {r : Nat} [NeZero r]

structure Mask (r : Nat) where
  move : Fin r
  flips : List (Fin r)
  strict : Strict flips

def run (x : Mask r) (s : Fin r × Fin 2) :=
  let j := s.1-x.move
  (j,if j ∈ x.flips then s.2+1 else s.2)

def join (x y : Mask r) : Mask r :=
  ⟨x.move+y.move,cancel (translate (-y.move) x.flips) y.flips,
    strict_cancel (rotated _ x.strict) y.strict⟩

theorem run_join (x y : Mask r) (s : Fin r × Fin 2) :
    run (join x y) s = run y (run x s) := by
  simp only [run,join,mem_cancel _ (rotated _ x.strict) y.strict,mem_translate,
    sub_add_eq_sub_sub,sub_neg_eq_add,sub_add_cancel]
  split_ifs <;> grind

theorem faithful {x y : Mask r} (h : ∀ s, run x s = run y s) : x = y := by
  have hm : x.move = y.move := by
    simpa [run] using congrArg Prod.fst (h (0,0))
  have hf := x.strict.eq_of_mem_iff y.strict (by
    intro k
    have u := congrArg Prod.snd (h (k+x.move,0))
    simp only [run,hm,add_sub_cancel_right] at u
    split_ifs at u <;> first | contradiction | solve_by_elim | grind)
  cases x; cases y; congr

def unitMask : Mask r := ⟨0,[],.nil⟩

theorem run_unit (s : Fin r × Fin 2) : run unitMask s = s := by
  simp [unitMask,run]

instance : Monoid (Mask r) where
  mul := join
  one := unitMask
  one_mul x := faithful (fun s => by change run (join unitMask x) s = _; rw [run_join, run_unit])
  mul_one x := faithful (fun s => by change run (join x unitMask) s = _; rw [run_join, run_unit])
  mul_assoc x y z := faithful (fun s => by
    change run (join (join x y) z) s = run (join x (join y z)) s
    simp only [run_join])

def emit : Letter → Mask r
  | keep => 1
  | reset => ⟨1,[],.nil⟩
  | advance => ⟨0,[0],by simp [Strict]⟩

def applyMask (a : Mask r) (s : Fin (r*2)) :=
  finProdFinEquiv (run a (finProdFinEquiv.symm s))

def incoming (x : Mask r) : OddMask r :=
  ⟨x.move,translate x.move x.flips,rotated _ x.strict⟩

def outgoing (x : OddMask r) : Mask r :=
  ⟨x.move,translate (-x.move) x.flips,rotated _ x.strict⟩

theorem same (x : Mask r) (s : Fin r × Fin 2) :
    OddTransitions.run (incoming x) s = run x s := by
  simp [run,OddTransitions.run,incoming,mem_translate]

theorem convert (x : OddMask r) (s : Fin r × Fin 2) :
    run (outgoing x) s = OddTransitions.run x s := by
  simp [run,OddTransitions.run,outgoing,mem_translate]

def equiv : Mask r ≃* OddMask r where
  toFun := incoming
  invFun := outgoing
  left_inv x := faithful fun s => by rw [convert,same]
  right_inv x := OddTransitions.faithful fun s => by rw [same,convert]
  map_mul' x y := OddTransitions.faithful fun s => by
    change OddTransitions.run (incoming (join x y)) s = OddTransitions.run (OddTransitions.join _ _) s
    rw [OddTransitions.run_join,same,same,same,run_join]

theorem step (a : Letter) (s : Fin (r*2)) :
    applyMask (emit a) s = (lamps r).next s a := by
  rw [← OddTransitions.step]
  unfold applyMask OddTransitions.applyMask
  cases a <;> simp [run,OddTransitions.run,emit,OddTransitions.emit,
    show (1 : Mask r) = unitMask from rfl,
    show (1 : OddMask r) = OddTransitions.unitMask from rfl,
    unitMask,OddTransitions.unitMask]

theorem equiv_emit (a : Letter) : equiv (r := r) (emit a) = OddTransitions.emit a := by
  apply OddTransitions.exact_action.mpr
  intro i
  rw [OddTransitions.step,← step]
  exact congrArg finProdFinEquiv (same (emit a) _)

theorem switched (s : Fin (r*2)) (w : List Letter) (edits : List (Nat × Letter)) :
    let state := observe emit (fun a => applyMask a s)
    let other := observe OddTransitions.emit (fun a => OddTransitions.applyMask a s)
    state.observe (state.replay (state.init w) edits) =
      other.observe (other.replay (other.init w) edits) := by
  refine (history emit (fun a => applyMask a s) w edits).trans ?_
  refine Eq.trans ?_ (history OddTransitions.emit (fun a => OddTransitions.applyMask a s) w edits).symm
  have e : ∀ xs, equiv (r := r) (summary emit xs) = summary OddTransitions.emit xs := by
    intro xs
    exact (FreeMonoid.hom_map_lift equiv.toMonoidHom emit (FreeMonoid.ofList xs)).trans
      (congrArg (fun f : Letter → OddMask r => FreeMonoid.lift f (FreeMonoid.ofList xs))
        (funext equiv_emit))
  rw [← e]
  exact congrArg finProdFinEquiv (same _ _).symm

theorem full_history (s : Fin (r*2)) (w : List Letter) (es : List (Nat × Letter)) :
    let op := observe emit (fun a => applyMask a s)
    op.observe (op.replay (op.init w) es) =
      (transition (lamps r) (es.foldl (substitutions Letter).update w)).get s :=
  (switched s w es).trans (OddTransitions.full_history s w es)

theorem copied {t : Segment Letter (OddMask r)} {w : List Letter}
    (h : t.Represents OddTransitions.emit w) :
    (t.project equiv.symm.toMonoidHom).Represents emit w := by
  apply h.project
  intro a
  apply equiv.injective
  change equiv (equiv.symm (OddTransitions.emit a)) = _
  rw [MulEquiv.apply_symm_apply]
  exact (equiv_emit a).symm
end Examples.Outgoing
