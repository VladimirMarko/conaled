import Applications.OracleComputation.Permissions
import Examples.ExecutionChoices

/-! Request a coordinate or the encoded product of a single construction.
Only total answer semantics is implicit in source normalization. -/
namespace Examples.ObservationRequirements
open _root_.OracleComputation _root_.OracleComputation.SelectedObservation
open Examples.SelectedObservation

inductive Request where
  | fst | snd | both
  deriving DecidableEq

abbrev Tree := Source Unit (.prod .nat .nat)

def select (r : Request) (x y : Nat) : Nat :=
  match r with
  | .fst => x
  | .snd => y
  | .both => Nat.pair x y

def goal (o : Nat → Nat) (r : Request) (e : Tree) (n : Nat) :=
  let v := Source.denote o (fun _ => n) e
  select r v.1 v.2

def relative (r : Request) (e : Tree) : Code :=
  let emit := Scalar.code (fun _ : Unit => Source.inputCode)
  let v := Source.normalize e
  match r with
  | .fst => emit v.1
  | .snd => emit v.2
  | .both => .pair (emit v.1) (emit v.2)

theorem correct (o : Nat → Nat) (r : Request) (e : Tree) (n : Nat) :
    eval (fun m => Part.some (o m)) (relative r e) n = Part.some (goal o r e n) := by
  have h := fun a => Scalar.code_correct o (fun _ : Unit => Source.inputCode)
    (fun _ n => n) (fun _ m => Source.inputCode_correct _ m) a n
  unfold goal
  rw [← Source.normalize_correct]
  cases r
  · exact h _
  · exact h _
  · simp only [relative, eval]
    rw [h (Source.normalize e).1, h (Source.normalize e).2]
    simp [Seq.seq]
    rfl

/-- Query sites in each selected scalar, counted from its root.
In this signature every nonconstant operation is unary. -/
def sites : Scalar Unit → List Nat
  | .leaf _ => []
  | .node (.constant _) _ => []
  | .node .succ a => (sites (a 0)).map Nat.succ
  | .node .query a => 0 :: (sites (a 0)).map Nat.succ

theorem no_sites (a : Scalar Unit) : sites a = [] ↔ Scalar.needsQuery a = false := by
  induction a with
  | leaf => simp [sites, Scalar.needsQuery]
  | node p f ih => cases p <;> simp [sites, Scalar.needsQuery, ih]

def uses (r : Request) (e : Tree) : List (Request × Nat) :=
  let v := Source.normalize e
  let l := (sites v.1).map (Prod.mk Request.fst)
  let b := (sites v.2).map (Prod.mk Request.snd)
  match r with
  | .fst => l
  | .snd => b
  | .both => l ++ b

/-- No provider search. A blocked ordinary lowering returns all obligations
for one shared query implementation at their surviving sites. -/
def admitCode {o : Nat → Nat} (r : Request) (e : Tree)
    (provider : Option (Scalar.OrdinaryPrimitive o)) :
    Except (List (Request × Nat)) Nat.Partrec.Code :=
  match provider with
  | some q => .ok (toOrdinary q.implementation (relative r e))
  | none => if uses r e = [] then .ok (toOrdinary .zero (relative r e))
            else .error (uses r e)

theorem supplied {o : Nat → Nat} (r : Request) (e : Tree)
    (p : Scalar.OrdinaryPrimitive o) (n : Nat) :
    (toOrdinary p.implementation (relative r e)).eval n = Part.some (goal o r e n) := by
  rw [toOrdinary_correct, funext p.correct]
  exact correct o r e n

private theorem clean (o : Nat → Nat) (a : Source Unit .nat)
    (h : sites (Source.normalize a) = []) (n : Nat) :
    (Scalar.ordinary .zero (fun _ => Source.inputCode) (Source.normalize a)).eval n =
      Part.some (Source.denote o (fun _ => n) a) := by
  have hq : Source.needsQuery a = false := (no_sites _).mp h
  obtain ⟨_,he,hs⟩ := Source.lower_without_query o a hq
  simp only [Source.lower, hq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at he
  rw [he]
  exact hs n

theorem replay {o : Nat → Nat} {r : Request} {e : Tree}
    {p : Option (Scalar.OrdinaryPrimitive o)} {c : Nat.Partrec.Code}
    (h : admitCode r e p = .ok c) (n : Nat) : c.eval n = Part.some (goal o r e n) := by
  cases p with
  | some q => cases h; exact supplied _ _ q _
  | none =>
    simp only [admitCode] at h
    split at h
    · rename_i hu
      cases h
      cases r <;> simp only [uses, List.append_eq_nil_iff, List.map_eq_nil_iff] at hu
      · exact clean o (.fst e) hu n
      · exact clean o (.snd e) hu n
      · change Nat.pair <$> (Scalar.ordinary .zero _ (Source.normalize (.fst e))).eval n <*>
          (Scalar.ordinary .zero _ (Source.normalize (.snd e))).eval n = _
        rw [clean o (.fst e) hu.1, clean o (.snd e) hu.2]
        simp [Seq.seq]
        rfl
    · contradiction

def exposed : Tree := Source.bind (fun _ : Unit => Scalar.query input) construction

theorem before : uses .fst construction = [] ∧ uses .snd construction = [(.snd,0)] ∧
    uses .both construction = [(.snd,0)] := ⟨rfl,rfl,rfl⟩

theorem after : uses .both exposed = [(.fst,1),(.snd,0),(.snd,1)] ∧
    admitCode (o := haltingAnswer) .fst exposed none = .error [(.fst,1)] := ⟨rfl,rfl⟩

theorem direct (n : Nat) :
    firstCode.eval n = Nat.Partrec.Code.succ.eval n :=
  (replay (o := haltingAnswer) (r := .fst) (e := construction) (p := none) (c := firstCode) rfl n)

theorem sizes : (emit .succ).length = 1 ∧ (emit (relative .fst construction)).length = 5 ∧
    (emit (relative .both construction)).length = 11 ∧
    (emit (relative .both exposed)).length = 15 := by decide

theorem effective (n : Nat) :
    (toOrdinary effectivePrimitive.implementation (relative .both construction)).eval n =
      Part.some (Nat.pair (n+1) (n+2)) :=
  replay (p := some effectivePrimitive) (r := .both) (e := construction) rfl n

theorem relative_pair (n : Nat) :
    eval haltingOracle (relative .both construction) n =
      Part.some (Nat.pair (n+1) (haltingAnswer n)) :=
  correct haltingAnswer .both construction n

theorem blocked : admitCode (o := haltingAnswer) .both construction none =
    .error [(.snd,0)] := rfl

theorem impossible (c : Nat.Partrec.Code) :
    ¬∀ n, c.eval n = Part.some (goal haltingAnswer .both construction n) := by
  intro h
  apply second_no_ordinary (.comp .right c)
  intro n
  change c.eval n >>= Nat.Partrec.Code.right.eval = _
  rw [h]
  change (Part.some (Nat.pair (n+1) (haltingAnswer n)) >>= fun x =>
    Part.some x.unpair.2) = Part.some (haltingAnswer n)
  simp

open Plan
variable {o : Nat →. Nat} {n m a b : Nat}

def readAt (n : Nat) : Plan := .ask n .done

theorem read_run (h : a ∈ o n) : Runs o (readAt n) [(n,a)] a := .ask h (.done _)

def count (t : Log) (v : Nat) := (v,t.length)
def add (a b : Nat) := Plan.done (a+b)

theorem pure (h : a ∈ o n) :
    Refines o (fun _ v => v) (eager n) (demand n) ∧
    Refines o (fun _ v => v) (demand n) (eager n) :=
  ⟨suppress o (readAt n) (demand n),
    (force_iff o (readAt n) (Examples.ExecutionChoices.skip o n)).mpr
      (((adequate _ _ _).mpr ⟨_,read_run h⟩).choose)⟩

theorem total_answer (n : Nat) :
    Refines haltingOracle (fun _ v => v) (eager n) (demand n) ∧
    Refines haltingOracle (fun _ v => v) (demand n) (eager n) :=
  pure (a := haltingAnswer n) (Part.mem_some _)

theorem stuck :
    ¬Refines (fun _ => Part.none) (fun _ v => v) (demand n) (eager n) := by
  rw [show eager n = (readAt n).thenDo (fun _ => demand n) from rfl,
    force_iff (fun _ => Part.none) (readAt n) (Examples.ExecutionChoices.skip _ n)]
  simp [result, readAt]

theorem no_skip (h : a ∈ o n) :
    ¬Refines o count (eager n) (demand n) := by
  rw [show eager n = (readAt n).thenDo (fun _ => demand n) from rfl,
    (read_run h).erase (Examples.ExecutionChoices.skip _ _) count]
  simp [count]

theorem no_repeat (h : a ∈ o n) :
    ¬Refines o count ((readAt n).thenDo fun x => (readAt n).thenDo (add x))
      ((readAt n).thenDo fun x => add x x) := by
  rw [(read_run h).repeat_iff add (.done _) count]
  simp [count]

def order (n m : Nat) := (readAt n).thenDo fun x => (readAt m).thenDo (add x)
def reversed (n m : Nat) := (readAt m).thenDo fun y => (readAt n).thenDo fun x => add x y

theorem exchange (h : a ∈ o n) (g : b ∈ o m) :
    Refines o count (order n m) (reversed n m) := by
  unfold order reversed
  rw [(read_run h).swap_iff (read_run g) add (.done _) count]
  rfl

theorem ordered (h : a ∈ o n) (g : b ∈ o m) (d : n ≠ m) :
    ¬Refines o (fun t _ => t) (order n m) (reversed n m) := by
  unfold order reversed
  rw [(read_run h).swap_iff (read_run g) add (.done _) (fun t _ => t)]
  simp [d]

theorem coarse (h : a ∈ o n) (g : b ∈ o m) :
    Refines o (fun _ v => v % 2) (order n m) (reversed n m) :=
  ((exchange h g).map Prod.fst).map (fun v => v % 2)

end Examples.ObservationRequirements
