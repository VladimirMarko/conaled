import Applications.OracleComputation.Decision
import Examples.SelectedObservation
import SquareKit.ProgramEvidence

namespace Examples.EffectiveDecision
open Realizability Realizability.Assembly Realizability.Assembly.Decision
open Realizability.TrackedRecursion
open Nat.Partrec (Code)
open _root_.OracleComputation (observe observe_complete haltingAnswer haltingOracle)
open Progress

/-- A finite carrier with arbitrarily many encodings. -/
def tags : Assembly where
  Carrier := Bool
  Realizes n b := n.unpair.1 = Encodable.encode b
  inhabited b := ⟨Nat.pair (Encodable.encode b) 0, by simp⟩

abbrev bit := encoded Bool
def OnBit (b : Bool) : Prop := b = true

theorem read_bit : Decides bit OnBit Code.id := by
  constructor
  · intro x n _
    rw [Code.eval_id]
    trivial
  · intro x n hn b hb
    change Bool at x
    change n = Encodable.encode x at hn
    rw [Code.eval_id, Part.mem_some_iff, hn] at hb
    subst b
    cases x <;> unfold OnBit <;> decide

theorem strip : Tracks tags bit Code.left.eval (fun b => b) :=
  fun _ n h => ⟨n.unpair.1, by simp [Code.eval], h⟩

theorem unwrap : Tracks (prod tags bit) tags Code.left.eval Prod.fst :=
  fun _ n h => ⟨n.unpair.1, by simp [Code.eval], h.1⟩

def testCode := Code.comp (.comp Code.id .left) .left

theorem read_nested : Decides (prod tags bit) (fun p => OnBit p.1) testCode :=
  twice (A := bit) (B := tags) (C := prod tags bit) (f := fun x => x) (g := Prod.fst)
    read_bit strip unwrap

theorem put_back : Tracks bit tags (.pair Code.id .zero : Code).eval (fun b => b) := by
  intro b n h
  change Bool at b
  refine ⟨Nat.pair n 0, ?_, ?_⟩
  · simp only [Code.eval, Code.eval_id]
    exact Part.mem_bind_iff.mpr ⟨Nat.pair n, Part.mem_map _ (Part.mem_some _), Part.mem_some _⟩
  · change (Nat.pair n 0).unpair.1 = _
    simpa using (show n = Encodable.encode b from h)

theorem recovered : Decides bit OnBit (.comp (.comp Code.id .left) (.pair Code.id .zero)) :=
  reflect (A := bit) (B := tags) (f := fun b => b)
    ⟨read_bit.1.pull strip, read_bit.2.pull strip⟩ put_back
    (fun _ => Iff.rfl)

def erased : Assembly where
  Carrier := Bool
  Realizes n _ := n = 0
  inhabited _ := ⟨0, rfl⟩

theorem lost (c : Code) : ¬ Decides erased OnBit c := by
  intro h
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp (h.1 true 0 rfl)
  have yes := h.2 true 0 rfl b hb
  have no := h.2 false 0 rfl b hb
  simp [OnBit] at yes no
  omega

def wire (b : Bool) := Nat.pair (Nat.pair (Encodable.encode b) 0) 0


def Halts (p : Computation) := (p.val 0).Dom

theorem positive : Admissible computationAssembly Halts := by
  refine ⟨fun n => (Denumerable.ofNat Code n).eval 0, ?_, fun p n hn => ?_⟩
  · exact Partrec.nat_iff.mp (Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0))
  · change (Denumerable.ofNat Code n).eval = p.val at hn
    change ((Denumerable.ofNat Code n).eval 0).Dom ↔ _
    rw [hn]
    rfl

theorem finite_evidence : ∃ a : Code, ∀ p : Computation,
    Halts p ↔ ∃ n, (a.eval n).Dom ∧ GraphBelow (evidence n) p :=
  (admissible_iff_effective_finite_evidence Halts).mp positive

def verify (z : Code × Nat) := (observe z.2 z.1 0).isSome

theorem verifier : Primrec verify :=
  Primrec.option_isSome.comp
    (Code.primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))

theorem verified (c : Code) : (∃ k, verify (c,k)) ↔ Halts (represented c) := by
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    exact (OracleComputation.observe_sound hv).1
  · intro h
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp (show (c.eval 0).Dom from h)
    obtain ⟨k, hk⟩ := (observe_complete c 0 v).mp hv
    exact ⟨k, Option.isSome_iff_exists.mpr ⟨v, hk⟩⟩

theorem checked (c : Code) :
    Halts (represented c) ↔ ∃ b fuel cost, check (probe c 0) 0 (fuel,b,cost) = true := by
  simp only [certificate]
  exact Part.dom_iff_mem

theorem oracle_answer (p : Computation) (n : Nat) (hn : computationAssembly.Realizes n p) :
    haltingAnswer n = 1 ↔ Halts p := by
  classical
  change (Denumerable.ofNat Code n).eval = p.val at hn
  simp [OracleComputation.haltingAnswer, OracleComputation.OrdinaryHalts, hn, Halts]

theorem impossible (c : Code) : ¬ Decides computationAssembly Halts c := by
  intro h
  apply Examples.OracleComputation.no_ordinary_halting_realizer c
  funext n
  let p := represented (Denumerable.ofNat Code n)
  have hn : computationAssembly.Realizes n p := rfl
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp (h.1 p n hn)
  change c.eval n = Part.some (haltingAnswer n)
  rw [Part.eq_some_iff.mpr hb]
  have e := oracle_answer p n hn
  have bits := OracleComputation.haltingAnswer_boolean n
  rcases h.2 p n hn b hb with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · rw [e.mpr hp]
  · rw [bits.resolve_right (mt e.mp hp)]

theorem forget : Tracks bit erased Code.zero.eval (fun b => b) :=
  fun _ _ _ => ⟨0, Part.mem_some _, rfl⟩

theorem no_reflection :
    Tracks bit erased Code.zero.eval (fun b => b) ∧
    (∃ c, Decides bit (OnBit ∘ (fun b : Bool => b)) c) ∧
    ¬ ∃ c, Decides erased OnBit c :=
  ⟨forget, ⟨_, read_bit⟩, fun ⟨c, h⟩ => lost c h⟩

theorem input (b : Bool) : (prod tags bit).Realizes (wire b) (b,false) := by
  simp [prod, tags, bit, encoded, wire]

theorem choose_yes (n : Nat) (hn : (prod tags bit).Realizes n (true,false)) :
    branch testCode .succ OracleComputation.ordinaryDiverge n = Part.some (n + 1) := by
  classical
  rw [select read_nested _ _ hn]
  simp [OnBit, Code.eval]

theorem choose_no (n : Nat) (hn : (prod tags bit).Realizes n (false,false)) :
    branch testCode .succ OracleComputation.ordinaryDiverge n = Part.none := by
  classical
  rw [select read_nested _ _ hn]
  simp [OnBit, Part.eq_none_iff]
  exact fun _ ha => OracleComputation.ordinaryDiverge_never n ha.1

theorem compiled : ∃ c : Code, ∀ n v, v ∈ c.eval n ↔
    ∃ k, Evaluates (dispatch testCode .succ OracleComputation.ordinaryDiverge n) (.inl 0) v k := by
  obtain ⟨c, h⟩ := Code.exists_code.mp (effective testCode .succ OracleComputation.ordinaryDiverge)
  exact ⟨c, fun n v => by rw [h, dispatch_iff]⟩

theorem yes_run : ∃ k, Evaluates
    (dispatch testCode .succ OracleComputation.ordinaryDiverge (wire true)) (.inl 0) 7 k := by
  rw [dispatch_iff, choose_yes _ (input true)]
  exact Part.mem_some _

theorem no_run : ¬ Terminates
    (dispatch testCode .succ OracleComputation.ordinaryDiverge (wire false)) (.inl 0) := by
  rintro ⟨v, k, h⟩
  have hv := (dispatch_iff _ _ _ _ v).mp ⟨k, h⟩
  rw [choose_no _ (input false)] at hv
  exact Part.notMem_none _ hv

#guard search (dispatch testCode .succ .zero (wire true)) 32 (.inl 0) == some (7, 16)
#guard search (dispatch testCode .succ .zero (wire false)) 32 (.inl 0) == some (0, 4)

theorem relative (p : Computation) (n : Nat) (hn : computationAssembly.Realizes n p) :
    _root_.OracleComputation.eval haltingOracle
      (_root_.OracleComputation.SelectedObservation.Scalar.code
        (fun _ : Unit => _root_.OracleComputation.SelectedObservation.Source.inputCode)
        (_root_.OracleComputation.SelectedObservation.Source.normalize SelectedObservation.second))
      n = Part.some 1 ↔ Halts p := by
  rw [SelectedObservation.second_relative, Part.some_inj, oracle_answer p n hn]

theorem excluded (p : Computation) : Halts p ∨ ¬ Halts p := Classical.em _

theorem timeout :
    search (probe Code.id 0) 1 0 = none ∧
    search (probe OracleComputation.ordinaryDiverge 0) 1 0 = none ∧
    Halts (represented Code.id) ∧ ¬ Halts (represented OracleComputation.ordinaryDiverge) := by
  refine ⟨?_, ?_, ?_, OracleComputation.ordinaryDiverge_never 0⟩
  · simp [search, probe, observe, Code.evaln]
  · simp [search, probe, observe, Code.evaln]
  change (Code.id.eval 0).Dom
  rw [Code.eval_id]
  trivial

/-- Even allowing the observation budget to depend effectively on the whole code
cannot turn failure to observe a result into a correct negative answer. -/
theorem no_cutoff (limit : Code → Nat) (hl : Computable limit)
    (claims : ∀ c, Halts (represented c) → (observe (limit c) c 0).isSome) : False := by
  have hc : Computable fun c => (observe (limit c) c 0).isSome :=
    verifier.to_comp.comp (Computable.id.pair hl)
  have hp : ComputablePred fun c => (observe (limit c) c 0).isSome = true :=
    (Primrec.eq.decide.to_comp.comp hc (Computable.const true)).computablePred
  apply ComputablePred.halting_problem 0
  apply hp.of_eq
  intro c
  refine ⟨fun h => ?_, claims c⟩
  exact (verified c).mp ⟨_, h⟩

end Examples.EffectiveDecision
