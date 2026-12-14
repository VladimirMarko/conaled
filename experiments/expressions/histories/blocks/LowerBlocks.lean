import Blocks

namespace HistoryBlocks
open Branches HistoryCompiler FirstOrderCompiler StackMachine

def save (p : Block a (a :: s) b (a :: s)) : Block a s (.prod a b) s :=
  .seq (.straight (.cons .dup (.cons .push .nil)))
    (.seq p (.straight (.cons .pop (.cons .swap .nil))))

def both (p : Block a (a :: s) .base (a :: s))
    (q : Block a (.base :: s) .base (.base :: s)) : Block a s .base s :=
  .seq (save p) (.seq (.straight (.cons .push .nil))
    (.seq q (.straight (.cons .pop (.cons .swap (.cons (.primitive .alt) .nil))))))

def atom (op : Op .unit .base) : Block a s .base s :=
  .straight (.cons .terminal (.cons (.primitive op) .nil))

def lower (m : Mode) : {n : Nat} → P n → (s : List Ty) → (dense : Bool := false) →
    Block (Env n) s .base s
  | _, .pure b, _, _ => atom (.bit b)
  | _, .emit b, _, _ => atom (.emit b)
  | _, .fail, _, _ => atom .fail
  | n, .read i, s, d => if d then .get i else .straight (compileCode (args n i) s)
  | n, .alt p q, s, d => both (lower m p (Env n :: s) d) (lower m q (.base :: s) d)
  | n, .branch i p q, s, d =>
    .seq (if d then .retain i else .straight (StackMachine.retain (args n i) s))
      (.test (lower m p s d) (lower m q s d))
  | n, .seq p q, s, d => .seq (save (lower m p (Env n :: s) d)) (.loop m (lower m q [] d))

variable (e : Bool → List Bool) (m : Mode)

theorem saved (p : Block a (a :: s) b (a :: s)) (x : Val Runs a) (z : Stack Runs s)
    (v : Val Runs b) (h : p.run e (x, (x, z)) = (v, (x, z))) :
    (save p).run e (x, z) = ((x, v), z) := by
  rw [save, Block.seq_eq, Block.seq_eq, Block.straight_eq, Block.straight_eq]
  change StackMachine.run _ _ (p.run e (x, (x, z))) = _
  rw [h]
  rfl

theorem joined (p : Block a (a :: s) .base (a :: s))
    (q : Block a (.base :: s) .base (.base :: s)) (x : Val Runs a) (z : Stack Runs s)
    (v w : Runs) (h : p.run e (x, (x, z)) = (v, (x, z))) (k : q.run e (x, (v, z)) = (w, (v, z))) :
    (both p q).run e (x, z) = (v ++ w, z) := by
  rw [both, Block.seq_eq, saved e p x z v h, Block.seq_eq, Block.seq_eq, Block.straight_eq, Block.straight_eq]
  change StackMachine.run _ _ (q.run e (x, (v, z))) = _
  rw [k]
  rfl

theorem correct (p : P n) (v : Fin n → Bool) (s : List Ty) (z : Stack Runs s) :
    (lower m p s).run e (env v, z) = (Branches.run e p v, z) := by
  induction p generalizing s with
  | pure | emit | fail => rw [lower, atom, Block.straight_eq]; rfl
  | read i =>
    rw [lower, ite_eq_right (by decide), Block.straight_eq, compileCode_correct, pure_env e v i]
    rfl
  | alt p q ih jh =>
    exact joined _ _ _ _ _ _ _ (ih v _ _) (jh v _ _)
  | branch i p q ih jh =>
    rw [lower, ite_eq_right (by decide), Block.seq_eq, Block.straight_eq, run_retain, pure_env e v i,
      Block.test_eq, ih, jh, Branches.run]
    cases v i <;> rfl
  | seq p q ih jh =>
    rw [lower, Block.seq_eq, saved _ _ _ _ _ (ih v _ _)]
    erw [Block.loop_eq e (a := Env _) (lower m q []) m (env v) _ z, Branches.run]
    have h (b : Bool) : (lower m q []).run e ((env v, singleton b), ()) =
        (Branches.run e q (extend v b), ()) := jh (extend v b) [] ()
    refine congrArg (fun k => (joinRuns (Branches.run e p v) k, z)) ?_
    funext b
    exact congrArg Prod.fst (h b)

end HistoryBlocks
