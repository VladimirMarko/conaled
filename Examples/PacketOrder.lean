import Examples.DecoderMeter
import Applications.Matroid.SubsetLower
import Applications.Optimization.Choice.Selection

/-! An untrusted order and a table of lower bounds can certify the
executed binary decoder even when the caller retains a particular tie. -/
namespace PacketOrder
open PacketTransfer Applications.Matroid SyndromeDecoder TrellisOrder Examples.MatroidBlockOrder
open SubsetOrder ColumnReduction FieldPlucker FieldPlucker.CodeTrellis

def dim := measured fixed columns (orderedBasis columns fixed).length

theorem dim_eq : dim = dimension (dependencySpace columns) := by
  funext xs
  rw [dim,measured_eq columns _ (by simp [fixed]),dimension,dimension,
    ← rowSpace_orthogonal]
  exact (finrank_codeState_dual _ _).symm

def CheckLower (w : Nat) (a : Array Nat) :=
  ValidLower q (boundary parts (widthCap 17 w) dim)
    (internal parts (widthCap 17 w) dim) (fun i => a[i]?.getD 0)

instance (w : Nat) (a : Array Nat) : Decidable (CheckLower w a) := by
  unfold CheckLower
  infer_instance

theorem block_floor {E B : Type} [DecidableEq E] [Fintype E] {n m r : Nat}
    (layout : E ≃ Fin n) (index : B ≃ Fin m) (col : E → Fin r → Bit)
    (groups : B → List E) {key : E → B}
    (hf : Fibres groups key) (hm : Mixed (dependencySpace col) key)
    (o : Objective) (f : Nat → Nat)
    (h : ValidLower index (boundary groups o (dimension (dependencySpace col)))
      (internal groups o (dimension (dependencySpace col))) f) :
    f (2^m-1) ≤ (optimize layout col o).value := by
  rw [← blocks_eq layout index groups col o hf hm,optimizeBlocks_eq]
  refine lower_solve index _ _ f (charges groups o _ ?_) h
  intro xs ys hp
  unfold dimension
  rw [show labels xs = labels ys from Set.ext fun _ => hp.mem_iff]

theorem floor_cost {w : Nat} {a : Array Nat} (h : CheckLower w a) :
    a[63]?.getD 0 ≤ (optimize p columns (widthCap 17 w)).value := by
  unfold CheckLower at h
  rw [dim_eq] at h
  exact block_floor p q columns parts fibres mixed _ _ h

abbrev Perm := Fin 17 ≃ Fin 17

def FitsOrder (w : Nat) (e : Perm) :=
  evaluate p columns .peak (List.ofFn e) ≤ w

instance (w : Nat) (e : Perm) : Decidable (FitsOrder w e) := by
  unfold FitsOrder
  infer_instance

theorem live_iff (w : Nat) (e : Perm) (y : Input) :
    FitsOrder w e ↔ livePeak columns (disagreement y) e.symm ≤ 2^w := by
  rw [FitsOrder,evaluate_eq,peak_eq]
  exact (fits_live (w := w) columns (disagreement y) e.symm).symm

theorem floor_tests {w : Nat} {a : Array Nat} (h : CheckLower w a)
    (e : Perm) (he : FitsOrder w e) (y : Input) :
    a[63]?.getD 0 ≤ tests p columns (disagreement y) (List.ofFn e) ∧
    tests p columns (disagreement y) (List.ofFn e) ≤ 17 * (2 * 2^w) := by
  rw [FitsOrder,evaluate_eq] at he
  rw [tests_eq]
  have bound := work_bound (dependencySpace columns) _ w he
  rw [List.length_ofFn] at bound
  exact ⟨(floor_cost h).trans ((minimum p columns (widthCap 17 w) e).trans_eq
    (no_penalty _ _ he _)),bound⟩

theorem impossible {w : Nat} {a : Array Nat} (h : CheckLower w a)
    (high : 17 * (2 * 2^w) < a[63]?.getD 0) (y : Input) :
    ¬ ∃ e : Perm, livePeak columns (disagreement y) e.symm ≤ 2^w := by
  rintro ⟨e,fit⟩
  obtain ⟨lo,hi⟩ := floor_tests h e ((live_iff w e y).mpr fit) y
  exact high.not_ge (lo.trans hi)

def Tight (w : Nat) (a : Array Nat) (e : Perm) :=
  FitsOrder w e ∧ evaluate p columns .tests (List.ofFn e) = a[63]?.getD 0

instance (w : Nat) (a : Array Nat) (e : Perm) : Decidable (Tight w a e) := by
  unfold Tight
  infer_instance

theorem least_tests {w : Nat} {a : Array Nat} (h : CheckLower w a)
    (e : Perm) (he : Tight w a e) (y : Input) :
    Minimizes (livePeak columns (disagreement y)) (trials columns (disagreement y)) (2^w) e.symm ∧
    tests p columns (disagreement y) (List.ofFn e) = a[63]?.getD 0 := by
  have eq := he.2
  rw [evaluate_eq,← tests_eq p columns (disagreement y)] at eq
  refine ⟨⟨(live_iff w e y).mp he.1,?_⟩,eq⟩
  intro f hf
  have fit := (live_iff w f.symm y).mpr hf
  exact (trials_tests columns (disagreement y) e.symm p).le.trans
    (eq.le.trans ((floor_tests h f.symm fit y).1.trans
      (trials_tests columns (disagreement y) f p).ge))

inductive Request where
  | price
  | any
  | exact (target : Vector Bit 17)
  deriving DecidableEq, Repr

def answer (y : Input) (e : Perm) := (applyLayers (install (List.ofFn e)) y).get

theorem same_get (x y : Vector Bit 17) (h : decide (x = y) = true) :
    x.get = y.get := congrArg Vector.get (of_decide_eq_true h)

def matchesTarget (word : Unit → Vector Bit 17) : Request → Bool
  | .exact target => decide (word () = target)
  | _ => true

theorem match_exact (word : Unit → Vector Bit 17) (target : Vector Bit 17)
    (h : matchesTarget word (.exact target) = true) : (word ()).get = target.get :=
  same_get _ _ h

def Legal (y : Input) (r : Request) (w : Nat) (e : Perm) :=
  FitsOrder w e ∧ matchesTarget (fun _ => applyLayers (install (List.ofFn e)) y) r = true

/-- Check the state cap before starting any witness execution. -/
def screen (y : Input) (r : Request) (w : Nat) (e : Perm) :=
  if FitsOrder w e then matchesTarget (fun _ => applyLayers (install (List.ofFn e)) y) r
  else false

theorem screen_iff (y : Input) (r : Request) (w : Nat) (e : Perm) :
    screen y r w e = true ↔ Legal y r w e := by
  unfold screen Legal
  split <;> simp_all

instance (y : Input) (r : Request) (w : Nat) (e : Perm) : Decidable (Legal y r w e) :=
  decidable_of_iff _ (screen_iff y r w e)

def rank (e : Perm) := evaluate p columns .tests (List.ofFn e)

def choose (y : Input) (r : Request) (w : Nat) (catalog : List Perm) :=
  Optimization.Choice.select catalog (Legal y r w) rank

theorem rank_eq (y : Input) (e : Perm) :
    rank e = tests p columns (disagreement y) (List.ofFn e) := by
  rw [rank,evaluate_eq,tests_eq]

def Meets (y : Input) (r : Request) (e : Perm) : Prop :=
  match r with
  | .price => SyndromeDecoder.score columns (disagreement y) fixed 0 =
      ↑(hammingDist (answer y e) y : Int)
  | .any => OptimalWord columns (disagreement y) 0 (answer y e)
  | .exact target => answer y e = target.get

theorem implements {y : Input} {r : Request} {w : Nat} {e : Perm} (h : Legal y r w e) :
    Meets y r e := by
  have best := PacketTransfer.optimal p columns (disagreement y) e
  obtain ⟨_,eq⟩ := h
  cases r with
  | exact target =>
    exact match_exact (fun _ => applyLayers (install (List.ofFn e)) y) target eq
  | any => exact best
  | price =>
    have hs := same_product columns (disagreement y) p e.symm
    have eq : SyndromeDecoder.score columns (disagreement y) fixed =
        SyndromeDecoder.score columns (disagreement y) (List.ofFn e) := by
      unfold fixed
      rw [← List.ofFn_id]
      exact hs
    rw [Meets,eq,← disagreement_sum]
    exact ((optimalWord_iff _ _ e _ _).mp best).2.symm

/-- Replay a single supplied plan, without ranking a catalog. -/
def verify (y : Input) (r : Request) (w : Nat) (a : Array Nat) (e : Perm) :=
  decide (Legal y r w e) && decide (rank e = a[63]?.getD 0) && decide (CheckLower w a)

theorem verified {y : Input} {r : Request} {w : Nat} {a : Array Nat} {e : Perm}
    (h : verify y r w a e) :
    Meets y r e ∧
    Minimizes (livePeak columns (disagreement y)) (trials columns (disagreement y)) (2^w) e.symm ∧
    tests p columns (disagreement y) (List.ofFn e) = a[63]?.getD 0 := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨implements h.1.1,least_tests h.2 e ⟨h.1.1.1,h.1.2⟩ y⟩

theorem certified {y : Input} {r : Request} {w : Nat} {a : Array Nat}
    {catalog : List Perm} {e : Perm} (hs : choose y r w catalog = some e)
    (h : CheckLower w a) (he : rank e = a[63]?.getD 0) :
    Meets y r e ∧
    Minimizes (livePeak columns (disagreement y)) (trials columns (disagreement y)) (2^w) e.symm ∧
    tests p columns (disagreement y) (List.ofFn e) = a[63]?.getD 0 := by
  have ok := (Optimization.Choice.selected hs).1.2
  apply verified
  simp only [verify,decide_eq_true ok,decide_eq_true he,decide_eq_true h,Bool.and_self]

/- Local lower bounds in numeric mask order, with the low bit for group 0. -/
def lower1 : Array Nat := #[0, 20, 20, 405, 8, 174, 174, 575, 8, 174, 174, 575, 162, 344, 344, 737, 8, 174, 174, 559, 162, 336, 344, 721, 162,
  344, 336, 721, 316, 490, 490, 802, 4, 97, 97, 482, 85, 251, 259, 636, 85, 259, 251, 636, 239, 413, 413, 717, 85, 259,
  259, 636, 247, 413, 421, 717, 247, 421, 413, 717, 393, 494, 494, 512]
def lower2 : Array Nat := #[0, 20, 20, 60, 8, 36, 36, 366, 8, 36, 36, 366, 24, 342, 342, 527, 8, 36, 36, 76, 24, 197, 342, 237, 24, 342, 197, 237,
  40, 213, 213, 249, 4, 28, 28, 68, 16, 44, 189, 84, 16, 189, 44, 84, 32, 72, 72, 96, 16, 189, 189, 84, 177, 205, 350,
  96, 177, 350, 205, 96, 48, 84, 84, 102]
def lower3 : Array Nat := #[0, 20, 20, 60, 8, 36, 36, 92, 8, 36, 36, 92, 24, 68, 68, 116, 8, 36, 36, 76, 24, 60, 68, 100, 24, 68, 60, 100, 40, 76,
  76, 112, 4, 28, 28, 68, 16, 44, 52, 84, 16, 52, 44, 84, 32, 68, 68, 96, 16, 52, 52, 84, 40, 68, 76, 96, 40, 76, 68,
  96, 48, 80, 80, 98]

theorem two : CheckLower 1 lower1 := by decide +kernel
theorem four : CheckLower 2 lower2 := by decide +kernel
theorem eight : CheckLower 3 lower3 := by decide +kernel

def smallOrder : Order := [0,1,2,3,4,5,6,7,8,9,14,15,16,10,11,12,13]
def fastOrder : Order := [0,1,2,3,4,10,11,14,15,12,13,16,5,6,7,8,9]
def stableOrder : Order := [0,1,2,3,4,10,11,14,15,16,12,13,5,6,7,8,9]

def small : Perm := enumerate smallOrder (by decide) (by decide) (by decide)
def fast : Perm := enumerate fastOrder (by decide) (by decide) (by decide)
def stable : Perm := enumerate stableOrder (by decide) (by decide) (by decide)

theorem no_two (y : Input) :
    ¬ ∃ e : Perm, livePeak columns (disagreement y) e.symm ≤ 2 :=
  impossible two (by decide) y

theorem small_ok : Tight 2 lower2 small := by decide +kernel
theorem fast_ok : Tight 3 lower3 fast := by decide +kernel
theorem stable_ok : Tight 3 lower3 stable := by decide +kernel

theorem small_choice : select small = twin := by funext i; revert i; decide +kernel
theorem fast_choice : select fast = 0 := by funext i; revert i; decide +kernel
theorem stable_choice : select stable = twin := by funext i; revert i; decide +kernel

def reference := Vector.ofFn twin

theorem authenticated : reference.get = answer noise p :=
  (Recovery.get_ofFn twin).trans fixed_choice.symm

def offers := [p,small,fast,stable]

theorem replay_fast : choose noise .any 3 offers = some fast := by decide +kernel
theorem replay_exact : choose noise (.exact reference) 3 offers = some stable := by decide +kernel
theorem replay_four : choose noise (.exact reference) 2 offers = some small := by decide +kernel

theorem chosen_exact :
    Meets noise (.exact reference) stable ∧
    Minimizes (livePeak columns (disagreement noise)) (trials columns (disagreement noise))
      8 stable.symm ∧ tests p columns (disagreement noise) stableOrder = 98 := by
  have h := certified replay_exact eight stable_ok.2
  have order : List.ofFn stable = stableOrder := ofFn_enumerate _ _ _ _
  rw [order] at h
  exact h

example :
    choose noise .price 3 offers = some fast ∧
    choose noise (.exact reference) 2 [p] = none ∧
    choose noise (.exact reference) 3 [p,small,fast] = some small ∧
    choose 0 (.exact (Vector.replicate 17 0)) 3 offers = some fast ∧
    ¬ CheckLower 3 (lower3.set! 63 99) := by decide +kernel

theorem cheaper_but_wrong :
    rank fast < rank small ∧ ¬ Legal noise (.exact reference) 3 fast := by
  constructor
  · rw [show rank fast = _ from fast_ok.2,show rank small = _ from small_ok.2]
    decide
  intro h
  have eq : select fast = reference.get := implements h
  rw [fast_choice,authenticated] at eq
  have clash : (0 : Input) = twin := eq.trans fixed_choice
  exact (by decide : (0 : Input) 5 ≠ twin 5) (congrFun clash 5)

theorem chosen_any : Best (answer noise fast) ∧
    tests p columns (disagreement noise) (List.ofFn fast) = 98 := by
  have h := certified replay_fast eight fast_ok.2
  exact ⟨h.1,h.2.2⟩

theorem chosen_four :
    answer noise small = answer noise p ∧
    tests p columns (disagreement noise) (List.ofFn small) = 102 := by
  have h := certified replay_four four small_ok.2
  exact ⟨Eq.trans h.1 authenticated,h.2.2⟩

theorem unique_choice (e : Perm) : answer 0 e = answer 0 p :=
  unique_transport p columns (disagreement 0) e p
    ((order_count columns (disagreement 0) e swapFirst).trans noiseless.1)

/-- Every cut of a supplied order keeps precisely the live keys.
The final score also agrees with forgetting multiplicity. -/
theorem all_cuts (y : Input) (e : Perm) (i : Nat) :
    let fee := disagreement y
    let es := List.ofFn e
    let t := ((install es).take i).foldl (step fee) [initial]
    {z | ∃ x ∈ t, x.syndrome.get = z} = live columns fee (es.take i) (es.drop i) ∧
    (∀ x ∈ t, SyndromeDecoder.score columns fee (es.take i) x.syndrome.get = ↑x.score) ∧
    (optimum columns fee es 0).cost = ↑(hammingDist (answer y e) y : Int) := by
  intro fee es t
  have h := PacketTransfer.replay p columns fee (xs := es.take i) (ys := es.drop i)
    (by rw [List.take_append_drop]; exact List.nodup_ofFn.mpr e.injective)
    (by rw [List.take_append_drop]; exact fun x => List.mem_ofFn.mpr (e.surjective x))
  have length : (install es).length = es.length := by
    rw [(dimensions e).1,List.length_ofFn]
  have cut : (install es).take (es.take i).length = (install es).take i := by
    rw [List.length_take,← length]
    simp
  simp only [List.take_append_drop,← show install es = prepare p columns es from rfl,cut] at h
  refine ⟨h.1,h.2.1,?_⟩
  rw [optimum_cost,← disagreement_sum]
  exact h.2.2.2.1

/-- The fastest exact plan retains the original witness and the counted
score. The counting interpretation is mathematical evidence, outside the
decoder's runtime. -/
theorem stable_result :
    answer noise stable = answer noise p ∧
    (optimum columns (disagreement noise) stableOrder 0).cost = 1 ∧
    (optimum columns (disagreement noise) stableOrder 0).count = 5 := by
  have h := (all_cuts noise stable 0).2.2
  have r : answer noise stable = twin := stable_choice
  have order : List.ofFn stable = stableOrder := ofFn_enumerate _ _ _ _
  rw [← order]
  refine ⟨Eq.trans chosen_exact.1 authenticated,?_,five _⟩
  rw [h,r,hammingDist_comm,tied.1]
  rfl

end PacketOrder
