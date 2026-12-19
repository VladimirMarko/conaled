import Applications.Progress.Fanout
import Mathlib.Data.Fintype.BigOperators

/-! A bounded fan-out policy. A refused request consumes neither source
work nor an entry. Its reader may retry after the other reader catches up. -/
namespace Progress.Fanout
open Feedback Reader
variable {S A : Type}

theorem accounting (c : Coalgebra S A) (s : S) (ds : List Reader) :
    let x := (run (share c) (empty s) ds).2
    x.pulls = max (ds.count left) (ds.count right) ∧
    x.pulls + min (ds.count left) (ds.count right) = ds.length ∧
    retained x = lag (ds.count left) (ds.count right) ∧
    (x.lhs = [] ∨ x.rhs = []) := by
  have sum : ds.count left + ds.count right = ds.length := by
    induction ds with
    | nil => rfl
    | cons d ds ih => cases d <;> simp <;> omega
  rw [sharing]
  refine ⟨rfl,?_,space _ _ _ _,?_⟩
  · dsimp [frontier]
    omega
  · rcases Nat.le_total (ds.count left) (ds.count right) with h | h
    · right; simp [frontier,Nat.sub_eq_zero_of_le h,unfold]
    · left; simp [frontier,Nat.sub_eq_zero_of_le h,unfold]

def allow (cap : Nat) (x : Shared S A) (d : Reader) : Bool :=
  decide (retained x < cap) || !(match d with
    | left => x.lhs
    | right => x.rhs).isEmpty

def bounded (cap : Nat) (c : Coalgebra S A) :
    Mealy (Shared S A) Reader (Option (Reader × A)) := fun x d =>
  if allow cap x d then
    let y := share c x d
    (some y.1,y.2)
  else (none,x)

/-- A full queue can still service its lagging reader. -/
theorem allow_iff (cap : Nat) (c : Coalgebra S A) (s : S) (i j : Nat) (d : Reader)
    (ok : lag i j ≤ cap) :
    allow cap (frontier c s i j) d = true ↔
      lag (bump left i d) (bump right j d) ≤ cap := by
  unfold allow
  rw [space]
  have nonempty (u : S) (n : Nat) : (unfold c u n).isEmpty = false ↔ 0 < n := by
    cases n <;> simp [unfold]
  unfold lag at *
  cases d <;>
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', frontier, nonempty] <;>
    simp [bump] <;> omega

/-- Every prefix matters, including the empty schedule. -/
def Fits (cap i j : Nat) (ds : List Reader) : Prop :=
  ∀ pre, pre <+: ds → lag (i+pre.count left) (j+pre.count right) ≤ cap

theorem fits_cons (cap i j : Nat) (d : Reader) (ds : List Reader) :
    Fits cap i j (d::ds) ↔ lag i j ≤ cap ∧ Fits cap (bump left i d) (bump right j d) ds := by
  constructor
  · intro h
    refine ⟨by simpa using h [] List.nil_prefix,?_⟩
    intro pre hp
    have e := h (d::pre) (List.cons_prefix_cons.mpr ⟨rfl,hp⟩)
    cases d <;> simpa [bump,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using e
  · rintro ⟨ok,h⟩ (_|⟨x,pre⟩) hp
    · simpa using ok
    obtain ⟨rfl,hpre⟩ := List.cons_prefix_cons.mp hp
    have e := h pre hpre
    cases x <;> simpa [bump,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using e

/-- Exactly the schedules whose every prefix fits run without refusal.
Comparison includes the residual, so a continuation may use it directly. -/
theorem accepts_iff (cap : Nat) (c : Coalgebra S A) (s : S) (i j : Nat) (ds : List Reader)
    (ok : lag i j ≤ cap) :
    run (bounded cap c) (frontier c s i j) ds =
      ((run (share c) (frontier c s i j) ds).1.map some,
        (run (share c) (frontier c s i j) ds).2) ↔ Fits cap i j ds := by
  induction ds generalizing i j with
  | nil =>
    simp only [run,List.map_nil,true_iff]
    intro pre hp
    simpa [List.prefix_nil.mp hp] using ok
  | cons d ds ih =>
    rw [fits_cons, and_iff_right ok, run, run]
    by_cases ha : allow cap (frontier c s i j) d = true
    · have next := (allow_iff cap c s i j d ok).mp ha
      specialize ih _ _ next
      simpa [bounded,ha,step,Prod.ext_iff] using ih
    · have no := mt (allow_iff cap c s i j d ok).mpr ha
      have bad : ¬ Fits cap (bump left i d) (bump right j d) ds :=
        fun h => no (by simpa using h [] List.nil_prefix)
      simp [bounded,ha,bad]

/-- Discard only refusals. A silent source reply is still a completed pull. -/
def accepted (ys : List (Option (Reader × A))) := (ys.filterMap id).map Prod.fst

private theorem tagged (c : Coalgebra S A) (x : Shared S A) (d : Reader) :
    (share c x d).1.1 = d := by cases d <;> rfl

theorem safe_replay (cap : Nat) (c : Coalgebra S A) (s : S) (i j : Nat) (ds : List Reader)
    (ok : lag i j ≤ cap) :
    let z := run (bounded cap c) (frontier c s i j) ds
    retained z.2 ≤ cap ∧
      run (share c) (frontier c s i j) (accepted z.1) = (z.1.filterMap id,z.2) := by
  induction ds generalizing i j with
  | nil => exact ⟨(space c s i j).le.trans ok,rfl⟩
  | cons d ds ih =>
    rw [run]
    by_cases ha : allow cap (frontier c s i j) d = true
    · have next := (allow_iff cap c s i j d ok).mp ha
      specialize ih _ _ next
      simp only [bounded,ha,ite_true,accepted,List.filterMap_cons,id_eq,List.map_cons,
        tagged,run] at ih ⊢
      simp only [step]
      exact ⟨ih.1,by rw [ih.2]⟩
    · simpa only [bounded,ha,Bool.false_eq_true,ite_false,accepted,List.filterMap_cons,id_eq] using ih i j ok

/-- Requesting one more entry than the capacity before switching readers
is already too late, even if the schedule later balances exactly. -/
theorem burst (cap : Nat) :
    ¬ Fits cap 0 0 (List.replicate (cap+1) left ++ List.replicate (cap+1) right) := by
  intro h
  have e := h (List.replicate (cap+1) left) ⟨_,rfl⟩
  simp [lag,List.count_eq_zero_of_not_mem] at e
  omega

/-- Any complete checkpoint for an arbitrary unseen word must distinguish
all such words if the only input to recovery is the checkpoint. -/
theorem checkpoint_bound {M : Type} [Fintype M] [Fintype A] (n : Nat)
    (save : (Fin n → A) → M) (drain : M → List A)
    (correct : ∀ w, drain (save w) = List.ofFn w) :
    Fintype.card A ^ n ≤ Fintype.card M := by
  have inj : Function.Injective save := by
    intro x y eq
    apply List.ofFn_injective
    rw [← correct,← correct,eq]
  rw [← Fintype.card_pi_const]
  exact Fintype.card_le_of_injective save inj

/-- Drain from the stored frontier without using the original seed. -/
theorem catch_up (c : Coalgebra S A) (s : S) (n : Nat) :
    let x := (run (share c) (empty s) (List.replicate n left)).2
    let y := run (share c) x (List.replicate n right)
    select right y.1 = unfold c s n ∧ y.2 = frontier c s n n := by
  rw [sharing]
  simp only [List.count_replicate, beq_self_eq_true, ↓reduceIte]
  constructor
  · have h := per_reader_from c s n 0 (List.replicate n right) right
    simpa [advance] using h
  · simpa [List.count_replicate] using
      congrArg Prod.snd (replay c s n 0 (List.replicate n right))

/-- Characterize the actual reply trace independently of the residual. -/
theorem no_refusal_iff (cap : Nat) (c : Coalgebra S A) (s : S) (i j : Nat) (ds : List Reader)
    (ok : lag i j ≤ cap) :
    none ∉ (run (bounded cap c) (frontier c s i j) ds).1 ↔ Fits cap i j ds := by
  induction ds generalizing i j with
  | nil =>
    simp [run]
    intro pre hp
    simpa [List.prefix_nil.mp hp] using ok
  | cons d ds ih =>
    rw [fits_cons, and_iff_right ok, run]
    by_cases ha : allow cap (frontier c s i j) d = true
    · have next := (allow_iff cap c s i j d ok).mp ha
      simpa [bounded,ha,step] using ih _ _ next
    · have no := mt (allow_iff cap c s i j d ok).mpr ha
      have bad : ¬ Fits cap (bump left i d) (bump right j d) ds :=
        fun h => no (by simpa using h [] List.nil_prefix)
      simp [bounded,ha,bad]

theorem peak_iff (cap : Nat) (c : Coalgebra S A) (s : S) (ds : List Reader) :
    none ∉ (run (bounded cap c) (empty s) ds).1 ↔
      ∀ pre, pre <+: ds → retained (run (share c) (empty s) pre).2 ≤ cap := by
  have h := no_refusal_iff cap c s 0 0 ds (Nat.zero_le _)
  refine h.trans ?_
  unfold Fits
  simp only [Nat.zero_add, sharing, space]

/-- Instrument each call by carrying a counter in the source itself. -/
def meter (c : Coalgebra S A) : Coalgebra (S × Nat) A := fun (s,n) =>
  let y := c s
  (y.1,(y.2,n+1))

theorem source_calls (c : Coalgebra S A) (s : S) (ds : List Reader) :
    let x := (run (share (meter c)) (empty (s,0)) ds).2
    let y := (run (copies (meter c)) ((s,0),(s,0)) ds).2
    x.cursor.2 = x.pulls ∧
    x.cursor.2 + min (ds.count left) (ds.count right) = y.1.2 + y.2.2 := by
  have cost (s : S) (i n : Nat) : (advance (meter c) (s,i) n).2 = i+n := by
    induction n generalizing i s with
    | zero => rfl
    | succ n ih =>
      rw [advance]
      simpa [meter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (c s).2 (i+1)
  have both (s t : S) (i j : Nat) (as : List Reader) :
      let y := (run (copies (meter c)) ((s,i),(t,j)) as).2
      y.1.2 + y.2.2 = i+j+as.length := by
    induction as generalizing s t i j with
    | nil => rfl
    | cons d ds ih =>
      cases d <;> simp only [run,copies,meter,List.length_cons,ih] <;> omega
  obtain ⟨h,h',_⟩ := accounting (meter c) (s,0) ds
  rw [h] at h'
  dsimp only
  rw [sharing]
  change (advance (meter c) (s,0) _).2 = _ ∧ _
  simp only [frontier, cost, both, Nat.zero_add, h',and_self]

end Progress.Fanout
