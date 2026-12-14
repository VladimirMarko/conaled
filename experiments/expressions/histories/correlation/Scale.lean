import Correlation

namespace HistoryBlocks
open Branches HistoryCompiler

theorem mixed_charge (m : Policy) (d h n : Nat) :
    charge m (mixed d (n := n)) h = 4 * d + 1 := by
  induction d generalizing h n with
  | zero => rfl
  | succ d ih =>
    cases m <;> simp only [mixed, charge, ih] <;> omega

theorem conflict_charge (d : Nat) :
    charge .path (impossible d) 0 = 4*d+14 ∧
    charge .adjacent (impossible d) 0 = 4*d+11 := by
  simp only [impossible, conflict, charge, mixed_charge]
  exact ⟨trivial, trivial⟩

def guards : List (Fin n) → P n
  | [] => .emit true
  | i::is => .branch i .fail (guards is)

theorem guards_cost (is : List (Fin n)) (h : Nat) :
    2 * charge .path (guards is) h =
      is.length * (is.length + 3 + 2*h) + 2 := by
  induction is generalizing h with
  | nil => simp [guards, charge]
  | cons i is ih =>
    simp only [guards, charge, List.length_cons]
    have := ih (h+1)
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at *
    omega

theorem guards_path (is : List (Fin n)) (a : Facts n)
    (fresh : ∀ i ∈ is, a.get i = none) (once : is.Nodup) :
    simplify .path (guards is) a = guards is := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨miss, rest⟩ := List.nodup_cons.mp once
    have tail : ∀ j ∈ is, (a.known i true).get j = none := by
      intro j mem
      have ne : j ≠ i := fun eq => miss (eq ▸ mem)
      rw [Facts.get, ite_eq_right ne, fresh j (List.mem_cons_of_mem i mem)]
    simp only [guards, simplify, fresh i List.mem_cons_self, Policy.retain, ih _ tail rest]

/-- A read transfers an old value into a distinct slot. Merely shifting
the facts at entry forgets this equality. -/
def copied : P 3 :=
  .seq (.read 2) (.branch 0 (.branch 3 .fail (.pure true)) (.branch 3 (.pure true) .fail))

def aliasConflict (d : Nat) : P 2 := .seq (mixed d) copied

theorem copied_empty (v : Fin 3 → Bool) : run full copied v = [] := by
  have he (b : Bool) : extend v b (3 : Fin 4) = v 2 := rfl
  have hz (b : Bool) : extend v b (0 : Fin 4) = b := rfl
  cases h : v 2 <;> simp [copied, run, h, he, hz, joinRuns]

theorem kept_alias (d : Nat) : reduce .path (aliasConflict d) = aliasConflict d := by
  unfold reduce aliasConflict optimize
  rw [simplify, simplify_mixed, prune]
  change early (Slice.follow (prune (mixed d) .all) _).code = _
  rw [mixed_all]
  change bindEarly (early (mixed d)) _ = _
  rw [early_mixed]
  rfl

theorem alias_limit (d : Nat) (v : Fin 2 → Bool) :
    ∃ p : P 2, reduce .path (aliasConflict d) = .seq p copied ∧
      (invoke full .remember p v).1.1.length = 2^d ∧
      (invoke full .remember (aliasConflict d) v).1.1 = [] := by
  refine ⟨mixed d, kept_alias d, ?_, ?_⟩
  · rw [invoked, mixed_length]
  · rw [invoked, aliasConflict, run]
    simp [joinRuns, copied_empty]

/-- A pure singleton read can be substituted before testing for repeated
guards. This argument would lose multiplicity for a repeated read. -/
theorem inline_read (e : Bool → List Bool) (i : Fin n) (q : P (n+1)) (v : Fin n → Bool) :
    run e (.seq (.read i) q) v = run e (reindex q (Fin.cases i id)) v := by
  rw [reindex_run]
  have env : v ∘ Fin.cases i id = extend v (v i) := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [env, run, run]
  simp [joinRuns]

theorem alias_inline (e : Bool → List Bool) (d : Nat) (v : Fin 2 → Bool) :
    run e (aliasConflict d) v = run e (impossible d) v := by
  rw [aliasConflict, impossible, run, run]
  apply congrArg (joinRuns _)
  funext b
  rw [copied, inline_read]
  rfl

example : run full (.seq (.alt (.read 0) (.read 0)) (.read 0)) (fun _ : Fin 1 => true)
    ≠ run full (.read 0) (fun _ : Fin 1 => true) := by decide +kernel

end HistoryBlocks
