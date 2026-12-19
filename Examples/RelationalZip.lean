import Applications.Progress.RelationalZip
import Examples.RelationalStreams

/-! Two independent filtered counters. The delayed left starts at zero.
The undelayed right starts at two. Signed readings vary independently. -/
namespace Examples.RelationalZip
open Progress StreamRefinement Sequence SpineObservations
open Examples.RelationalStreams SquareKit PartialSpine PartialLoop.RelRefinement

abbrev fast := fuse odd twice (guarded count)
def product (p : Nat × Nat) := p.1 * p.2
def signedProduct (p : Int × Int) := p.1 * p.2

abbrev machineZip := zipWith product physical fast
abbrev reference := zipWith signedProduct logical logical
abbrev Link := Paired Route ReadingOf Magnitude

def seed : Cursor Phase Nat Nat := ⟨(false,0),2,none⟩
def reading (b d : Bool) : Cursor Reading Reading Int := ⟨(b,0),(d,2),none⟩

theorem product_law (a : Nat) (b : Int) (c : Nat) (d : Int)
    (x : Magnitude a b) (y : Magnitude c d) :
    Magnitude (product (a,c)) (signedProduct (b,d)) := by
  unfold Magnitude at *
  simp [product, signedProduct, Int.natAbs_mul, x, y]

theorem machine_law : StreamRefinement machineZip reference Link Magnitude 2 :=
  fused.zip (readings.fusion tests scales) product_law

theorem initial (b d : Bool) : Link seed (reading b d) 1 :=
  paired_start (start b) (show ReadingOf 2 (d,2) 0 from ⟨rfl,rfl⟩)

def physicalPlan := binary product
  (plan odd twice ⟨Phase,(false,0),embed (paused count)⟩)
  (plan odd twice ⟨Nat,2,embed (guarded count)⟩)

def logicalPlan (b d : Bool) := binary signedProduct
  (plan keep scale ⟨Reading,(b,0),embed (guarded signed)⟩)
  (plan keep scale ⟨Reading,(d,2),embed (guarded signed)⟩)

theorem physical_square :
    observations machineZip seed = physicalPlan.fold semantic (fun _ => decode) :=
  zip_square product (fuse_square odd twice (paused count) (false,0))
    (fuse_square odd twice (guarded count) 2)

theorem logical_square (b d : Bool) :
    observations reference (reading b d) = (logicalPlan b d).fold semantic (fun _ => decode) :=
  zip_square signedProduct (fuse_square keep scale (guarded signed) (b,0))
    (fuse_square keep scale (guarded signed) (d,2))

theorem pipeline (b d : Bool) :
    Related Magnitude (physicalPlan.fold semantic (fun _ => decode))
      ((logicalPlan b d).fold semantic (fun _ => decode)) := by
  rw [← physical_square, ← logical_square]
  exact machine_law.meanings (initial b d)

theorem restarts (b d : Bool) (ns : List Nat) :
    ∃ ms, History (record machineZip) (record reference) (Logged Link Magnitude) 2
      (seed,[]) (reading b d,[]) 1 ns ms :=
  machine_law.sessions (initial b d) ns

theorem reference_delivery (b d : Bool) (n : Nat) :
    Delivers reference (reading b d)
      (((unfold (outputs b) 0 n).zip (unfold (outputs d) 1 n)).map signedProduct)
      ⟨(b,2*(0+n)),(d,2*(1+n)),none⟩ (4*n) := by
  rw [show 4*n = 2*n + 2*n by omega]
  exact zip_delivery signedProduct (delivers b n 0) (delivers d n 1) (by simp)

theorem reference_productive (b d : Bool) : Productive reference (reading b d) := by
  apply zip_productive_iff.mpr
  exact ⟨productive b, fun n => ⟨_,_,_,unfold_length (outputs d) 1 n,delivers d n 1⟩⟩

theorem total (b d : Bool) :
    ∃ σ τ, observations machineZip seed = stream σ ∧
      observations reference (reading b d) = stream τ ∧
      ∀ n, List.Forall₂ Magnitude (σ.take n) (τ.take n) :=
  machine_law.streams (initial b d) (reference_productive b d)

def values : Coalgebra Nat Nat := fun i => (twice (2*i+1),i+1)

theorem slow_next (i : Nat) :
    Evaluates physical (false,2*i) ((values i).1,(false,2*(i+1))) 4 := by
  refine .next (t := (true,2*i)) rfl (.next (t := (false,2*i+1)) ?_
    (.next (t := (true,2*i+1)) rfl (.done ?_)))
  · simp [physical, fuse, paused, count, odd]
  · simp [physical, fuse, paused, count, odd, values, Nat.mul_add, Nat.add_assoc, Nat.add_mod]

theorem fast_next (i : Nat) : Evaluates fast (2*i) ((values i).1,2*(i+1)) 2 := by
  refine .next (t := 2*i+1) ?_ (.done ?_)
  · simp [fast, fuse, guarded, count, odd]
  · simp [fast, fuse, guarded, count, odd, values, Nat.mul_add, Nat.add_assoc, Nat.add_mod]

theorem exact_cost (n i j : Nat) :
    Delivers machineZip ⟨(false,2*i),2*j,none⟩
      (((unfold values i n).zip (unfold values j n)).map product)
      ⟨(false,2*(i+n)),2*(j+n),none⟩ (6*n) := by
  induction n generalizing i j with
  | zero => exact .nil _
  | succ n ih =>
    simpa [unfold, values, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using Delivers.cons (zip_next product (slow_next i) (fast_next j)) (ih (i+1) (j+1))

theorem compiled_plan :
    physicalPlan.fold machine (fun _ => id) =
      (⟨Cursor Phase Nat Nat,seed,embed machineZip⟩ : Source Nat) :=
  compiled_binary product odd twice (paused count) (false,0) odd twice (guarded count) 2

/-- The physical and reference prefixes have identical magnitudes even
when either logical sign is chosen independently. -/
theorem prefix_law (b d : Bool) (n : Nat) :
    List.Forall₂ Magnitude (((unfold values 0 n).zip (unfold values 1 n)).map product)
      (((unfold (outputs b) 0 n).zip (unfold (outputs d) 1 n)).map signedProduct) := by
  obtain ⟨xs,_,_,_,del,vs,_⟩ := machine_law.realize_prefix (initial b d) (reference_delivery b d n)
  have len : xs.length = (((unfold values 0 n).zip (unfold values 1 n)).map product).length := by
    rw [vs.length_eq]
    simp
  have same := (del.prefix_of_length_le (exact_cost n 0 1) len.le).eq_of_length len
  exact same ▸ vs

def held : Cursor Phase Nat Nat := ⟨(false,2),3,some 2⟩

/-- At physical tick five and logical tick three the right source has
rejected two. The left reading remains available with either sign. -/
theorem held_readings (b d : Bool) :
    Link held ⟨(b,2),(d,3),some (sign b 2)⟩ 1 := by
  refine ⟨1,0,⟨2,1,0,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,⟨rfl,rfl⟩,.some ?_,rfl⟩
  cases b <;> rfl

example : ¬ Link held ⟨(false,2),(true,3),none⟩ 1 := by
  rintro ⟨_,_,_,_,e,_⟩
  cases e

example : PartialLoop.run (record reference) 3 (.inr (reading true false,[])) =
    .inr (⟨(true,2),(false,3),some (-2)⟩,[]) := rfl

theorem resume_meaning :
    observations machineZip held =
      Observations.map product (Observations.zipLeft
        (Observations.cons 2 (observations physical (false,2))) (observations fast 3)) :=
  held_square product physical fast (false,2) 3 2

theorem resume_next : Evaluates machineZip held (12,⟨(false,2),4,none⟩) 1 :=
  held_next product physical (false,2) 2 (show Evaluates fast 3 (6,4) 1 from .done rfl)

theorem lost_value :
    Evaluates machineZip ⟨(false,2),3,none⟩ (36,⟨(false,4),4,none⟩) 5 ∧
    ¬ Evaluates machineZip ⟨(false,2),3,none⟩ (12,⟨(false,2),4,none⟩) 1 := by
  have wrong : Evaluates machineZip ⟨(false,2),3,none⟩ (36,⟨(false,4),4,none⟩) 5 :=
    zip_next product (slow_next 1) (show Evaluates fast 3 (6,4) 1 from .done rfl)
  exact ⟨wrong,fun e => absurd (wrong.unique e).2 (by decide)⟩

/-- A permanently silent right input leaves the already paid left value
intact. A silent left input never asks the right for even one transition. -/
def spin : Producer Nat Nat := fun n => .inr (n+1)

theorem blocked (n : Nat) :
    PartialLoop.run (record (zipWith product physical spin)) (n+4) (.inr (seed,[])) =
      .inr (⟨(false,2),2+n,some 2⟩,[]) ∧
    PartialLoop.run (record (zipWith product spin fast)) n
      (.inr (⟨0,2,none⟩,[])) = .inr (⟨n,2,none⟩,[]) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have more {X : Type} (f : PartialLoop.Body X Empty X) (m : Nat) (z : Empty ⊕ X) :
        PartialLoop.run f (m+1) z = PartialLoop.run f 1 (PartialLoop.run f m z) := by
      rw [Nat.add_comm]
      exact Function.iterate_add_apply _ _ _ _
    rw [Nat.succ_add, more, ih.1, more _ n, ih.2]
    exact ⟨rfl,rfl⟩

/-- Prefetching the first right transition would change its cursor
even though neither schedule would have delivered an output yet. -/
example : fast 2 = .inr 3 ∧
    zipWith product spin fast ⟨0,2,none⟩ ≠ .inr ⟨1,3,none⟩ := by
  refine ⟨rfl,?_⟩
  intro eq
  cases eq

theorem starved : ¬ Productive (zipWith product physical spin) seed := by
  intro prod
  obtain ⟨xs,_,_,len,del⟩ := (zip_productive_iff.mp prod).2 1
  cases del with
  | nil => contradiction
  | cons e => exact silent_no_evaluation Nat.succ e

example : PartialLoop.run (record machineZip) 4 (.inr (seed,[])) =
    .inr (⟨(false,2),2,some 2⟩,[]) := rfl

example : PartialLoop.run (record machineZip) 5 (.inr (seed,[])) = .inr (held,[]) := rfl

example : [4,1,0,1,4,2].foldl (fun z n => PartialLoop.run (record machineZip) n z)
    (.inr (seed,[])) = .inr (⟨(false,4),6,none⟩,[60,12]) := by
  rw [PartialLoop.cuts]
  exact record_delivery (exact_cost 2 0 1) []

example : PartialLoop.run (record reference) 8 (.inr (reading true false,[])) =
    .inr (⟨(true,4),(false,6),none⟩,[-60,-12]) :=
  record_delivery (reference_delivery true false 2) []

/-! Nest the rule with a third, independent input. At tick seven both
zip nodes hold a value while only the innermost right source may run. -/
abbrev triple := zipWith product fast machineZip
abbrev tripleSpec := zipWith signedProduct logical reference
def tripleSeed : Cursor Nat (Cursor Phase Nat Nat) Nat := ⟨4,seed,none⟩
def tripleReading (a b d : Bool) : Cursor Reading (Cursor Reading Reading Int) Int :=
  ⟨(a,4),reading b d,none⟩

theorem triple_law : StreamRefinement triple tripleSpec (Paired ReadingOf Link Magnitude)
    Magnitude 2 :=
  (readings.fusion tests scales).zip machine_law product_law

theorem triple_start (a b d : Bool) :
    Paired ReadingOf Link Magnitude tripleSeed (tripleReading a b d) 1 :=
  paired_start (show ReadingOf 4 (a,4) 0 from ⟨rfl,rfl⟩) (initial b d)

theorem nested_pipeline (a b d : Bool) :
    Related Magnitude
      ((binary product (plan odd twice ⟨Nat,4,embed (guarded count)⟩)
        physicalPlan).fold semantic (fun _ => decode))
      ((binary signedProduct (plan keep scale ⟨Reading,(a,4),embed (guarded signed)⟩)
        (logicalPlan b d)).fold semantic (fun _ => decode)) := by
  rw [← zip_square product (fuse_square odd twice (guarded count) 4) physical_square,
    ← zip_square signedProduct (fuse_square keep scale (guarded signed) (a,4)) (logical_square b d)]
  exact triple_law.meanings (triple_start a b d)

theorem nested_restarts (a b d : Bool) (ns : List Nat) :
    ∃ ms, History (record triple) (record tripleSpec)
      (Logged (Paired ReadingOf Link Magnitude) Magnitude)
      2 (tripleSeed,[]) (tripleReading a b d,[]) 1 ns ms :=
  triple_law.sessions (triple_start a b d) ns

theorem triple_cost (n : Nat) :
    Delivers triple tripleSeed (((unfold values 2 n).zip
      (((unfold values 0 n).zip (unfold values 1 n)).map product)).map product)
      ⟨2*(2+n),⟨(false,2*(0+n)),2*(1+n),none⟩,none⟩ (8*n) := by
  have front (m i : Nat) : Delivers fast (2*i) (unfold values i m) (2*(i+m)) (2*m) := by
    induction m generalizing i with
    | zero => exact .nil _
    | succ m ih =>
      simpa [unfold, values, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
        using Delivers.cons (fast_next i) (ih (i+1))
  rw [show 8*n = 2*n + 6*n by omega]
  exact zip_delivery product (front n 2) (exact_cost n 0 1) (by simp)

theorem triple_streams (a b d : Bool) :
    ∃ σ τ, observations triple tripleSeed = stream σ ∧
      observations tripleSpec (tripleReading a b d) = stream τ ∧
      ∀ n, List.Forall₂ Magnitude (σ.take n) (τ.take n) := by
  have prod : Productive triple tripleSeed := fun n => ⟨_,_,_,by simp,triple_cost n⟩
  exact triple_law.streams (triple_start a b d)
    ((triple_law.productive_iff (triple_start a b d)).mp prod)

example : PartialLoop.run (record triple) 7 (.inr (tripleSeed,[])) =
    .inr (⟨6,held,some 10⟩,[]) := rfl

example : [2,4,1,0,1].foldl (fun z n => PartialLoop.run (record triple) n z)
    (.inr (tripleSeed,[])) =
      .inr (⟨6,⟨(false,2),4,none⟩,none⟩,[120]) := by
  rw [PartialLoop.cuts]
  rfl

end Examples.RelationalZip
