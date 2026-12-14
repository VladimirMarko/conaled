import Charge

namespace HistoryBlocks
open Branches HistoryCompiler

/-- A simultaneous substitution by slots can identify two older inputs.
Under a binder the new value stays put. -/
def up (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i => (f i).succ)

def reindex : {n m : Nat} → P n → (Fin n → Fin m) → P m
  | _, _, .read i, f => .read (f i)
  | _, _, .pure b, _ => .pure b
  | _, _, .emit b, _ => .emit b
  | _, _, .fail, _ => .fail
  | _, _, .alt p q, f => .alt (reindex p f) (reindex q f)
  | _, _, .branch i p q, f => .branch (f i) (reindex p f) (reindex q f)
  | _, _, .seq p q, f => .seq (reindex p f) (reindex q (up f))

theorem reindex_run (e : Bool → List Bool) (p : P n) (f : Fin n → Fin m) (v : Fin m → Bool) :
    run e (reindex p f) v = run e p (v ∘ f) := by
  induction p generalizing m with
  | seq p q ih jh =>
    rw [reindex, run, run, ih]
    apply congrArg (joinRuns _)
    funext b
    rw [jh]
    have shift : extend v b ∘ up f = extend (v ∘ f) b := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [shift]
  | alt p q ih jh | branch _ p q ih jh => simp only [reindex, run, ih, jh, Function.comp_apply]
  | _ => rfl

/-- A second test after an intervening binder. Each outer arm can
succeed or fail on its own, depending on the second slot. -/
def different (i j : Fin n) : P n :=
  .branch i (.seq (.pure true) (.branch j.succ .fail (.emit false)))
    (.seq (.pure true) (.branch j.succ (.emit true) .fail))

def buried (d : Nat) : P 2 := .seq (mixed d) (different 2 2)

theorem buried_cut (d : Nat) : reduce .path (buried d) = .fail := rfl

theorem simplify_mixed (m : Policy) (d : Nat) (a : Facts n) :
    simplify m (mixed d) a = mixed d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => rw [mixed, simplify, ih]; rfl

theorem adjacent_prefix (d : Nat) :
    reduce .adjacent (buried d) = .seq (mixed d) (early (different 2 2)) := by
  unfold reduce buried optimize
  rw [simplify, simplify_mixed, prune]
  change early (Slice.follow (prune (mixed d) .all) _).code = _
  rw [mixed_all]
  change bindEarly (early (mixed d)) _ = _
  rw [early_mixed]
  rfl

def twoSlots : P 2 := different 0 1

example : run full twoSlots (fun _ => false) = [] := rfl
example : run full twoSlots (fun _ => true) = [] := rfl
example : run full twoSlots (fun i => i == 1) = [([false],true)] := rfl
example : run full twoSlots (fun i => i == 0) = [([true],true)] := rfl

example : reindex twoSlots (fun _ => (0 : Fin 1)) = different 0 0 := rfl
example : reindex twoSlots Fin.succ = (different 1 2 : P 3) := rfl

example : simplify .path twoSlots .empty = twoSlots := rfl
example : simplify .path (reindex twoSlots (fun _ => (0 : Fin 1))) .empty =
    .branch 0 (.seq (.pure true) .fail) (.seq (.pure true) .fail) := rfl

end HistoryBlocks
