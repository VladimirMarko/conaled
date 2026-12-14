import Bridge

/-! Compile scoped programs to the author's operations. Lean supplies the environment,
Boolean case analysis and the unfolding of each binding. -/
namespace Histories
open SquareKit.Author AuthorText Branches

def encode : P n → (Fin n → Bool) → Experiment
  | .read i, v => user_val Answer (v i)
  | .pure b, _ => user_val Answer b
  | .fail, _ => user_stop Answer id
  | .emit b, _ => if b then user_pub Answer true else user_priv Answer true
  | .alt p q, v => user_either Answer (user_cat Runs) (encode p v) (encode q v)
  | .branch i p q, v => if v i then encode q v else encode p v
  | .seq p q, v => user_letIn Answer (encode p v) (fun b => encode q (extend v b))

theorem generated (p : P n) (v : Fin n → Bool) : Generated (encode p v) := by
  intro C r a b z j l
  induction p with
  | read | pure => exact r _
  | fail => exact z
  | emit x => exact Bool.rec (motive := fun e => C (encode (.emit e) v)) (a true) (b true) x
  | alt p q ih jh => exact j _ _ (ih v) (jh v)
  | branch i p q ih jh => simp only [encode]; split <;> first | apply ih | apply jh
  | seq p q ih jh =>
    exact l (encode p v) (fun x => encode q (extend v x)) (ih v)
      (fun x => jh (extend v x))

/-- Replay events using arbitrary updates of the incoming history. -/
def act (s t : Word → Word) (w u : Word) : Word :=
  u.foldl (fun a b => if b then t a else s a) w

def prefixed (s t : Word → Word) (k : Observer) (w : Word) : Observer :=
  fun b u => k b (act s t w u)

private theorem fold_join (s t : Word → Word) (k : Observer) (w : Word) (ys xs : Runs) (f : Bool → Runs) :
    fold (prefixed s t k w) (joinRuns xs f) ys =
      fold (fun b u tail => fold (prefixed s t k (act s t w u)) (f b) tail) xs ys := by
  simp only [fold, joinRuns, List.foldr_flatMap, List.foldr_map, prefixed, act, List.foldl_append]

theorem meaning (p : P n) (v : Fin n → Bool) (s t : Word → Word)
    (k : Observer) (w : Word) (ys : Runs) :
    encode p v s t k w ys =
      fold (prefixed s t k w) (run full p v) ys := by
  induction p generalizing k w ys with
  | pure | read => simp [encode, user_val, user_ret, fold, prefixed, act, run]
  | fail => rfl
  | emit x => cases x <;> rfl
  | alt p q ih jh =>
    simp only [encode, user_either, user_alt, user_cat, run]
    rw [ih v k w, jh v k w]
    simp only [fold, List.foldr_append]
  | branch i p q ih jh => simp only [encode, run]; split <;> first | apply ih | apply jh
  | seq p q ih jh =>
    simp only [encode, user_letIn, user_seq, run, fold_join]
    rw [ih v (fun x => encode q (extend v x) s t k) w ys]
    exact congrArg (fun h => fold h (run full p v) ys)
      (funext fun x => funext fun u => funext fun acc => jh (extend v x) k (act s t w u) acc)

theorem act_full (w u : Word) : act (user_push red) (user_push blue) w u = w ++ u := by
  induction u generalizing w with
  | nil => simp [act]
  | cons a l ih =>
    cases a
    · exact (ih (w ++ [false])).trans (List.append_assoc w [false] l)
    · exact (ih (w ++ [true])).trans (List.append_assoc w [true] l)

theorem run_raw (p : P n) (v : Fin n → Bool) : raw (encode p v) = run full p v := by
  unfold raw
  rw [meaning]
  have h : prefixed (user_push red) (user_push blue) collect [] = collect := by
    funext b u
    simp [prefixed, act_full]
  rw [h]
  rw [fold_collect, List.append_nil]

theorem run_public (p : P n) (v : Fin n → Bool) : publicOnly (encode p v) = run visible p v := by
  rw [← observation _ (generated p v), run_raw, preserves]

end Histories
