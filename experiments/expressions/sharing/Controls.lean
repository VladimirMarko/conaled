import Bounds

namespace ScopedSharing

open FirstOrderCompiler SquareKit.Author StackMachine

open StackMachine.Traversal (calls calls_compile)

variable {A : Type} (f : A → A → A)

def dupTree : ScopedFamily.Tree 0 := .bind (.input false) (.cat .here .here)

def xref : Code 0 := firstArg binarySig

def double : Code 1 := .prim (.call _ declared) (.pair (.var .here) (.var .here))

theorem dup_emit (prune : Bool) (k : Nat) :
    emit prune k dupTree = loop xref double k := by
  cases prune <;> cases k <;> rfl

theorem dup_calls (prune : Bool) (k : Nat) (s : Tail) :
    calls ((compile (target _ (binaryMeaning A f)) (emit prune k dupTree)).code s) =
      1 + k := by
  rw [dup_emit, loop_calls f xref double k s]
  exact congrArg (1 + ·) (Nat.mul_one k)

theorem cat_steps {A : Type} (f : A → A → A) (p b : Code n) (s : Tail) :
    steps f (.prim (.call _ declared) (.pair p b) : Code n) s =
      steps f p s + steps f b s + 8 :=
  instructions_binary (binaryMeaning A f) (.call _ declared) p b s

theorem dup_steps (prune : Bool) (k : Nat) (s : Tail) :
    steps f (emit prune k dupTree) s = 19 + k * 17 := by
  have h : steps f double s = 10 := by unfold double; rw [cat_steps]; rfl
  rw [dup_emit, loop_steps f xref double k s, h]
  rfl

def dropTree : ScopedFamily.Tree 0 := .bind dupTree (.outer (.input true))

theorem drop_emit (k : Nat) :
    emit true (k+1) dropTree = secondArg binarySig := rfl

theorem drop_eager (k : Nat) (s : Tail) :
    calls ((compile (target _ (binaryMeaning A f)) (emit false k dropTree)).code s) =
      2 + k := by
  simp only [dropTree, emit, localCode, Bool.false_and, Bool.false_eq_true, ite_false, loop_calls]
  rw [dup_emit, loop_price]
  change 0 + 1 + k * 1 + 1 + k * 0 = _
  omega

theorem keep (k : Nat) (p : Unit → Code n) (b : Code (n+1))
    (uses : Term.restrict Term.forget b = none) :
    localCode true k p b = loop (p ()) b k := by
  simp [localCode, uses]

theorem loop_uses (k : Nat) (p : Code (n+1)) (b : Code (n+2))
    (uses : Term.restrict Term.forget p = none) :
    Term.restrict Term.forget (loop p b k) = none := by
  induction k with
  | zero => simp [loop, twice, Term.sharePair, Term.restrict, uses]
  | succ k ih => simp [loop, Term.restrict, ih]

def innerSeed : Code 1 :=
  .prim (.call _ declared) (.pair (.var .here) (.fst (.var (.there .here))))

def innerBody : Code 2 :=
  .prim (.call _ declared) (.pair (.var .here) (.var (.there .here)))

def outerSeed : Code 0 :=
  .prim (.call _ declared) (.pair (firstArg binarySig) (secondArg binarySig))

theorem nested_pruned (k : Nat) : emit true k nested = emit false k nested := by
  change localCode true k (fun _ => outerSeed)
    (localCode true k (fun _ => innerSeed) innerBody) = loop outerSeed (loop innerSeed innerBody k) k
  rw [keep _ _ innerBody rfl, keep _ _ _ (loop_uses k innerSeed innerBody rfl)]

theorem nested_steps {A : Type} (f : A → A → A) (prune : Bool) (k : Nat) (s : Tail) :
    steps f (emit prune k nested) s = 29 + k * (36 + 18 * k) := by
  have eq : emit prune k nested = emit false k nested := by
    cases prune
    · rfl
    · exact nested_pruned k
  rw [eq]
  change steps f (loop outerSeed (loop innerSeed innerBody k) k) s = _
  rw [loop_steps, loop_steps]
  have hx : steps f outerSeed s = 12 :=
    (cat_steps (n := 0) f (firstArg binarySig) (secondArg binarySig) s).trans rfl
  have hy : steps f innerSeed s = 12 := by unfold innerSeed; rw [cat_steps]; rfl
  have hb : steps f innerBody s = 11 := by unfold innerBody; rw [cat_steps]; rfl
  rw [hx, hy, hb, Nat.mul_comm 18 k]
  rw [← Nat.add_assoc 7]

/-- The measured run counts actual dispatches while retaining the caller's tail. -/
theorem duplicate_run {A : Type} (f : A → A → A) (prune : Bool) (k : Nat)
    (s : Tail) (x y : A) (z : Stack A s) :
    let op := @binaryMeaning A f
    let p := (compile (target _ (@op)) (emit prune k dupTree)).code s
    Traversal.dispatch (@op) p (((),x,y),z) =
      (((ScopedFamily.Plan.mk dupTree (IterationCost.repeated k)).value f x y,z), 1 + k) := by
  dsimp only
  rw [Traversal.dispatch_eq, dup_calls]
  exact congrArg (fun v => (v,_)) (execute f prune k dupTree s x y z)

theorem duplicate_minimum (k : Nat) (c : BinaryCode)
    (h : binaryValue Nat tick c 0 0 =
      (ScopedFamily.Plan.mk dupTree (IterationCost.repeated k)).value tick 0 0) :
    1 + k ≤ Resources.FoldCompiler.bodyCost (fun _ => 1) c := by
  have bound := rank_bound c ((),0,0)
  change binaryValue Nat tick c 0 0 ≤ 0 + _ at bound
  rw [Nat.zero_add, h] at bound
  change (IterationCost.repeated k).eval tick 0 (fun x => x+1) ≤ _ at bound
  rwa [tick_count _ _ 1 _ (fun _ => rfl), Nat.mul_one] at bound

/-- Any binary code agreeing at the separating interpretation needs at
least as many primitive dispatches, on any stack shape. -/
theorem nested_optimal {B : Type} (g : B → B → B) (s : Tail) (prune : Bool)
    (k : Nat) (c : BinaryCode)
    (h : binaryValue Nat tick c 0 0 =
      (ScopedFamily.Plan.mk nested (IterationCost.repeated k)).value tick 0 0) :
    Traversal.calls ((compile (target _ (binaryMeaning B g)) (emit prune k nested)).code s) ≤
      Traversal.calls ((compile (target _ (binaryMeaning B g)) c).code s) := by
  rw [Traversal.calls_compile, Traversal.calls_compile]
  have eq : emit prune k nested = emit false k nested := by
    cases prune
    · rfl
    · exact nested_pruned k
  rw [eq, attained]
  exact required k c h

end ScopedSharing
