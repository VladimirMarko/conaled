import Applications.Progress.RelationalFusion

/-! A single delayed counter represents either signed reading.
Filtering keeps odd magnitudes, then the fused map doubles them. -/
namespace Examples.RelationalStreams
open Progress StreamRefinement Sequence SpineObservations SquareKit PartialSpine
open PartialLoop.RelRefinement

abbrev Phase := Bool × Nat
abbrev Reading := Bool × Nat

def sign (neg : Bool) (n : Nat) : Int := if neg then -(n : Int) else n

def count : Coalgebra Nat Nat := fun n => (n,n+1)
def signed : Coalgebra Reading Int := fun (b,n) => (sign b n,(b,n+1))

def PhaseOf (t : Phase) (s p : Nat) : Prop :=
  t.2 = s ∧ p = if t.1 then 0 else 1

def ReadingOf (n : Nat) (s : Reading) (p : Nat) : Prop := n = s.2 ∧ p = 0

def Magnitude (n : Nat) (z : Int) : Prop := n = z.natAbs

theorem delay : StreamRefinement (paused count) (guarded count) PhaseOf Eq 2 := by
  rintro ⟨b,n⟩ s p ⟨rfl,rfl⟩
  cases b
  · exact .wait (q := 0) ⟨rfl,rfl⟩ (by simp)
  · exact .emit (q := 1) rfl ⟨rfl,rfl⟩ (by simp)

theorem readings : StreamRefinement (guarded count) (guarded signed) ReadingOf Magnitude 1 := by
  rintro n ⟨b,m⟩ p ⟨rfl,rfl⟩
  refine .emit (q := 0) ?_ ⟨rfl,rfl⟩ (by decide)
  cases b <;> simp [Magnitude, sign]

abbrev Route := Via PhaseOf ReadingOf 2

theorem source : StreamRefinement (paused count) (guarded signed) Route Magnitude 2 := by
  have e : (fun c b => ∃ a, c = a ∧ Magnitude a b) = Magnitude := by
    funext c b
    simp
  rw [← e] -- specialize the composite observation relation
  exact delay.comp readings

theorem start (b : Bool) : Route (false,0) (b,0) 1 :=
  ⟨0,1,0,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩

def odd (n : Nat) : Bool := n % 2 == 1
def keep (z : Int) : Bool := odd z.natAbs
def twice (n : Nat) := 2*n
def scale (z : Int) := 2*z

theorem tests (n : Nat) (z : Int) (h : Magnitude n z) : odd n = keep z :=
  congrArg odd h

theorem scales (n : Nat) (z : Int) (h : Magnitude n z) (_ : odd n = true) :
    Magnitude (twice n) (scale z) := by
  unfold Magnitude at *
  simp [twice, scale, Int.natAbs_mul, h]

abbrev physical := fuse odd twice (paused count)
abbrev logical := fuse keep scale (guarded signed)

theorem fused : StreamRefinement physical logical Route Magnitude 2 :=
  source.fusion tests scales

theorem square (b : Bool) :
    Related Magnitude
      ((plan odd twice ⟨Phase,(false,0),embed (paused count)⟩).fold semantic (fun _ => decode))
      ((plan keep scale ⟨Reading,(b,0),embed (guarded signed)⟩).fold semantic (fun _ => decode)) :=
  source.pipeline_related (start b) tests scales

def outputs (b : Bool) : Coalgebra Nat Int :=
  fun n => (scale (sign b (2*n+1)), n+1)

/-- One rejection and one emission per pair. -/
theorem pair (b : Bool) (i : Nat) :
    Evaluates logical (b,2*i) ((outputs b i).1,(b,2*(i+1))) 2 := by
  have mag (x : Nat) : (sign b x).natAbs = x := by cases b <;> simp [sign]
  refine .next (t := (b,2*i+1)) ?_ (.done ?_)
  · simp [logical, fuse, guarded, signed, keep, mag, odd]
  · simp [logical, fuse, guarded, signed, keep, mag, odd, outputs, Nat.mul_add,
      Nat.add_assoc, Nat.add_mod]

theorem delivers (b : Bool) (n i : Nat) :
    Delivers logical (b,2*i) (unfold (outputs b) i n) (b,2*(i+n)) (2*n) := by
  induction n generalizing i with
  | zero => exact .nil _
  | succ n ih =>
    simpa [unfold, outputs, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using Delivers.cons (pair b i) (ih (i+1))

theorem productive (b : Bool) : Productive logical (b,0) :=
  fun n => ⟨_,_,_,unfold_length (outputs b) 0 n,delivers b n 0⟩

theorem budget (b : Bool) (n : Nat) :
    ∃ xs u k, Delivers physical (false,0) xs u k ∧
      List.Forall₂ Magnitude xs (unfold (outputs b) 0 n) ∧ 2*n ≤ k ∧ k ≤ 1 + 4*n := by
  obtain ⟨xs,u,k,q,d,vs,_,lo,hi⟩ := fused.realize_prefix (start b) (delivers b n 0)
  exact ⟨xs,u,k,d,vs,lo,by omega⟩

theorem total_reading (b : Bool) :
    ∃ σ τ, observations physical (false,0) = stream σ ∧
      observations logical (b,0) = stream τ ∧
      ∀ n, List.Forall₂ Magnitude (σ.take n) (τ.take n) :=
  fused.streams (start b) (productive b)

theorem interruptions (b : Bool) (ns : List Nat) :
    ∃ ms, History (record physical) (record logical) (Logged Route Magnitude)
      2 ((false,0),[]) ((b,0),[]) 1 ns ms :=
  fused.sessions (start b) ns

/-- The same physical prefix supports both signed readings for every
length. The result includes the concrete reference streams. -/
theorem both :
    ∃ σ, observations physical (false,0) = stream σ ∧
      ∀ b, observations logical (b,0) = stream (Stream'.corec' (outputs b) 0) ∧
        ∀ n, List.Forall₂ Magnitude (σ.take n) ((Stream'.corec' (outputs b) 0).take n) := by
  obtain ⟨σ,_,hσ,_,_⟩ := total_reading false
  refine ⟨σ,hσ,?_⟩
  intro b
  constructor
  · apply observations_eq_stream
    intro n
    rw [← unfold_eq_take_corec]
    exact ⟨_,_,delivers b n 0⟩
  · intro n
    rw [← unfold_eq_take_corec]
    obtain ⟨xs,_,_,d,vs,_⟩ := budget b n
    obtain ⟨_,_,e⟩ := (openPrefix_mem_iff physical (false,0) (σ.take n)).mp
      (hσ.symm ▸ stream_observes_prefix σ n)
    have len : xs.length = (σ.take n).length := by
      rw [vs.length_eq, unfold_length, Stream'.length_take]
    exact (d.prefix_of_length_le e len.le |>.eq_of_length len) ▸ vs

theorem no_decoder : ¬ ∃ read : Nat → Int,
    ∀ b, read 2 = (outputs b 0).1 := by
  rintro ⟨read,h⟩
  exact (by decide : (outputs false 0).1 ≠ (outputs true 0).1) ((h false).symm.trans (h true))

/-- Even an aligned filter on productive inputs can starve both sides. -/
theorem starvation (b : Bool) :
    Productive (paused count) (false,0) ∧ Productive (guarded signed) (b,0) ∧
    (¬ Productive (fuse (fun _ => false) id (paused count)) (false,0)) ∧
    ¬ Productive (fuse (fun _ => false) id (guarded signed)) (b,0) := by
  have prod := guarded_productive signed (b,0)
  refine ⟨(source.productive_iff (start b)).mpr prod,prod,?_⟩
  have h : StreamRefinement (fuse (fun _ => false) id (paused count))
      (fuse (fun _ => false) id (guarded signed)) Route Magnitude 2 :=
    source.fusion (fun _ _ _ => rfl) (fun _ _ r _ => r)
  rw [h.productive_iff (start b)]
  apply and_self_iff.mpr
  exact filter_no_match (fun _ => false) signed (fun _ => rfl) (b,0)

example : PartialLoop.run (record physical) 3 (.inr ((false,0),[])) =
    .inr ((true,1),[]) := rfl

example : [3,0,2,3].foldl (fun z n => PartialLoop.run (record physical) n z)
    (.inr ((false,0),[])) = .inr ((false,4),[6,2]) := by
  rw [PartialLoop.cuts]
  rfl

example : PartialLoop.run (record logical) 4 (.inr ((true,0),[])) =
    .inr ((true,4),[-6,-2]) :=
  record_delivery (delivers true 2 0) []

end Examples.RelationalStreams
