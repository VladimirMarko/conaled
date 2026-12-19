import Examples.PacketClassifier
import Examples.OperationalSamplerSubstitution
import Applications.Optimization.Choice.Evidence

/-! Admission and choice for the two packet consumers, with a joint-law control. -/
namespace PacketSharing
open PacketReplay GrammarTable PacketParser PacketParser.Quotient Optimization.Choice

def image (prefer : Bool) : Image Answer :=
  {installed with outputs := [none,none,some (false,prefer),none]}

theorem checked (t : Bool) : Checks (packet t) .exact .exact (image t) := by
  cases t <;> decide

theorem installed_step (t : Bool) (w : Word) (k : Key)
    (h : k.val / 2 = CommandChange.phase w) :
    let b := (k.val % 2 == 1)
    classify (image t) k = (CommandChange.phase (w ++ [b]),chosen t (w ++ [b])) := by
  have a := step _ _ (checked t).1 w (k.val % 2 == 1)
  have r := readout _ _ (checked t).1 (w ++ [k.val % 2 == 1]) none
  rw [show Mode.exact.view = (List.head? : List Mark → Answer) from rfl] at a r
  rw [actual,phase_calculated,phase_calculated] at a
  rw [phase_calculated,matches_packet] at r
  dsimp only [classify]
  rw [h,Prod.mk.inj a |>.2,r]
  rfl

def observe (want : Mode) (r : Reply) := (r.1,want.observe r.2)

inductive Candidate where
  | fresh (p : Plan)
  | reuse
  deriving Repr, DecidableEq

open Candidate

def catalog := [fresh .recompute, fresh .bound, fresh .closure, fresh .table, reuse]

def source (t : Bool) : Candidate → Bool
  | fresh _ => t
  | reuse => true

def legal (t warm : Bool) (want : Mode) (c : Candidate) :=
  (c = reuse → warm = true) ∧ ∀ k,
    observe want (classify (image (source t c)) k) = observe want (classify (image t) k)

/-- Compile the eight-key test into a guard on versions and observations. -/
def guard (t warm : Bool) (want : Mode) : Candidate → Bool
  | fresh _ => true
  | reuse => warm && (t || decide (want = .branch))

theorem guard_iff (t warm : Bool) (want : Mode) (c : Candidate) :
    guard t warm want c = true ↔ legal t warm want c := by
  cases c with
  | fresh p => simp [guard,legal,source]
  | reuse =>
    unfold legal
    cases t <;> cases warm <;> cases want <;> decide

instance (t warm : Bool) (want : Mode) (c : Candidate) : Decidable (legal t warm want c) :=
  decidable_of_iff _ (guard_iff t warm want c)

structure Cache where
  entries : Vector Reply 8
  valid : entries = store (classify installed)

def execute (cache : Option Cache) (t : Bool) (ks : List Key) : Candidate → List Reply
  | fresh p => report (image t) p ks
  | reuse => match cache with
    | none => []
    | some x => fetch x.entries ks

theorem allowed (cache : Option Cache) (t : Bool) (want : Mode) (ks : List Key)
    (c : Candidate) (h : legal t cache.isSome want c) :
    (execute cache t ks c).map (observe want) = ks.map (observe want ∘ classify (image t)) := by
  have e : execute cache t ks c = ks.map (classify (image (source t c))) := by
    cases c with
    | fresh p => exact correct _ p ks
    | reuse =>
      cases cache with
      | none => exact False.elim (Bool.false_ne_true (h.1 rfl))
      | some x =>
        simp only [execute,x.valid]
        exact correct installed .table ks
  rw [e,List.map_map]
  exact congrArg (fun f => ks.map f) (funext h.2)

def price (n : Nat) : Candidate → Nat
  | fresh .recompute => 6*n
  | fresh .bound => 3*n
  | fresh .closure => 6*n
  | fresh .table => 32+n
  | reuse => n

def name : Candidate → String
  | fresh .recompute => "recompute"
  | fresh .bound => "bound"
  | fresh .closure => "closure"
  | fresh .table => "table"
  | reuse => "retained"

def context (t warm : Bool) (want : Mode) (ks : List Key) : Context :=
  ⟨"packet-v1","classifier","paired","local","one batch",
    [t.toNat,warm.toNat,if want = .exact then 1 else 0] ++ ks.map Fin.val,[]⟩

def pick (t warm : Bool) (want : Mode) (ks : List Key) (samples : Option Epoch) :=
  choose catalog (legal t warm want) name (context t warm want ks) 1 (price ks.length) samples

theorem selected_answer (cache : Option Cache) (t : Bool) (want : Mode) (ks : List Key)
    (samples : Option Epoch) (c : Candidate) (h : pick t cache.isSome want ks samples = some c) :
    (execute cache t ks c).map (observe want) = ks.map (observe want ∘ classify (image t)) :=
  choose_contract (fun d => (execute cache t ks d).map (observe want) =
    ks.map (observe want ∘ classify (image t))) (fun x _ ok => allowed cache t want ks x ok) h

theorem modeled (t warm : Bool) (want : Mode) (ks : List Key) (c : Candidate)
    (h : pick t warm want ks none = some c) :
    ∀ d ∈ catalog, legal t warm want d → price ks.length c ≤ price ks.length d := by
  change select catalog (legal t warm want) (price ks.length) = some c at h
  exact fun d hd ok => (selected h).2 ⟨hd,ok⟩

example : pick true false .exact [2] none = some (fresh .bound) ∧
    pick true false .exact (List.finRange 8) none = some (fresh .bound) ∧
    pick true false .exact (List.replicate 16 2) none = some (fresh .bound) ∧
    pick true false .exact (List.replicate 17 2) none = some (fresh .table) ∧
    pick false true .branch [2] none = some reuse ∧
    pick false true .exact [2] none = some (fresh .bound) := by decide +kernel

/-- Synthetic prices to exercise the offline evidence protocol. -/
def prior : Epoch :=
  let ctx := admittedContext catalog (legal true false .exact) name (context true false .exact [2])
  ⟨ctx,1,ctx.catalog.map fun id => ⟨id,0,if id = "table" then 1 else 2,true,ctx⟩⟩

example : pick true false .exact [2] (some prior) = some (fresh .table) ∧
    pick false false .exact [2] (some prior) = some (fresh .bound) ∧
    pick true false .exact [2] (some {prior with samples := prior.samples.tail}) =
      some (fresh .bound) := by decide +kernel

theorem selected_letter (cache : Option Cache) (t : Bool) (want : Mode)
    (w : Word) (k : Key) (hk : k.val / 2 = CommandChange.phase w)
    (samples : Option Epoch) (c : Candidate)
    (h : pick t cache.isSome want [k] samples = some c) :
    let u := w ++ [k.val % 2 == 1]
    (execute cache t [k] c).map (observe want) =
      [(CommandChange.phase u,want.observe (chosen t u))] := by
  rw [selected_answer cache t want [k] samples c h]
  simp only [List.map_cons,List.map_nil,Function.comp_apply,installed_step t w k hk]
  rfl

/-- Reuse wins after an edit precisely for the weaker consumer here. -/
example (cache : Cache) :
    (execute (some cache) false [2] reuse).map (observe .branch) =
      [(2,some (false,false))] ∧
    (∀ d ∈ catalog, legal false true .branch d → price 1 reuse ≤ price 1 d) ∧
    ¬ legal false true .exact reuse := by
  have h : pick false true .branch [2] none = some reuse := by decide
  exact ⟨selected_letter (some cache) false .branch [true] 2 rfl none reuse h,
    modeled false true .branch [2] reuse h,by decide⟩

end PacketSharing
namespace PacketDraw
open Applications.Probability Examples.OperationalSamplerSubstitution

theorem unsafe_copy (s : Nat) :
    CoinPaths.law {ω | ∃ t k,
      Progress.Evaluates (copied ω) (fairRow.start s) ((false,true),t) k} ≠
    CoinPaths.law {ω | ∃ t u k,
      Progress.Evaluates (fairRow.pairStep (fun _ => fairRow) ω) (.inl (fairRow.start s))
        ((false,t),(true,u)) k} := by
  rw [copied_off_diagonal,resampled_off_diagonal]
  exact Ne.symm (ENNReal.inv_ne_zero.mpr (by simp))

noncomputable def pairMass (s : Nat) (b c : Bool) := CoinPaths.law {ω | ∃ t u k,
  Progress.Evaluates (fairRow.pairStep (fun _ => fairRow) ω) (.inl (fairRow.start s))
    ((b,t),(c,u)) k}

/-- Row and column sums of the fresh joint law agree with the
corresponding mass on the diagonal of the copied law. -/
theorem marginals (s : Nat) (b : Bool) :
    let mass := CoinPaths.law {ω | ∃ t k,
      Progress.Evaluates (copied ω) (fairRow.start s) ((b,b),t) k}
    pairMass s b false + pairMass s b true = mass ∧
    pairMass s false b + pairMass s true b = mass := by
  simp only [pairMass,resampled_joint_mass,copied_diagonal,and_self]
  rw [← two_mul,show (4 : ENNReal) = 2 * 2 by norm_num,ENNReal.mul_inv (by simp) (by simp)]
  rw [← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by simp),one_mul]

end PacketDraw
