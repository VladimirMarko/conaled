import Examples.LanguagePacket
import SquareKit.FirstOrderSubstitution

/-! A computed index with a separate input in its fiber. -/
namespace SquareKit.IndependentPacket
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments
open DependentPairTheoryTransport DependentPairTypedClient LanguagePacket
open DependentPairSharedFragment (Code Phase Tag indexProof compileCode Packet)
open Judgment

/-- The old input computes the index. The new input supplies a value
in the corresponding fiber, without a fixed relation to the constructor t. -/
def key (e : Input) (n : Nat) := e.meaning (fun _ => n)

def direct (e : Input) (n : Nat) (v : Fin (key e n + 2)) : Packet :=
  ⟨key e n, v⟩

def indexCode (e : Input) : Code .target .index :=
  compileCode (indexProof .target e)

section Machine
open FirstOrderCompiler

/-- Add a new input after lowering the index. Its slot is unavailable
to the old program even beneath a let. -/
def withPayload (c : Code .target .index) :
    Term Op [.base, .base] (.prod .base .base) :=
  .pair (Term.rename (fun i => .there i) (lower c)) (.var .here)

theorem eval_withPayload (c : Code .target .index) (n v : Nat) :
    eval denote (withPayload c) (((), n), v) = (c.run (fun _ => n), v) := by
  have h := Term.eval_rename (Δ := [.base, .base]) denote (lower c)
    (fun i => .there i) ((), n) (((), n), v) (fun _ => rfl)
  exact congrArg (fun k : Nat => (k, v)) (h.trans (lower_correct c n))

def machine (e : Input) (tail : List Ty) :=
  (FirstOrderCompiler.compile (StackMachine.target Op denote) (withPayload (indexCode e))).code tail

/-- Even on unchecked inputs the machine returns the actual argument.
Checking membership happens at recovery. -/
theorem execute (e : Input) (n v : Nat) {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run denote (machine e tail) ((((), n), v), z) =
      ((key e n, v), z) := by
  unfold machine
  rw [StackMachine.compile_correct, eval_withPayload]
  have h := DependentPairSharedFragment.compileCode_sound (fun _ => n) (indexProof .target e)
  have hk := h.trans (DependentPairSharedFragment.meaning_expected _ _)
  exact congrArg (fun k : Nat => ((k, v), z)) hk

def readBack (e : Input) (n v : Nat) : Option Packet :=
  recover (StackMachine.run denote (machine e []) ((((), n), v), ())).1

theorem replay (e : Input) (n : Nat) (v : Fin (key e n + 2)) :
    readBack e n v.val = some (direct e n v) := by
  unfold readBack
  rw [execute]
  exact recover_fields (direct e n v)

def twiceThenTwo : Input := .successor (.successor (.double (.var m)))

example : readBack twiceThenTwo 2 0 = some DependentPairSharedClient.wrongAnswer :=
  replay _ _ ⟨0, by decide⟩

example : readBack twiceThenTwo 2 6 = some DependentPairSharedClient.answer :=
  replay _ _ ⟨6, by decide⟩

example : readBack twiceThenTwo 2 7 = some ⟨6, ⟨7, by decide⟩⟩ :=
  replay _ _ ⟨7, by decide⟩

theorem readBack_eq_none_of_out_of_bounds (e : Input) (n v : Nat) (h : key e n + 2 ≤ v) :
    readBack e n v = none := by
  unfold readBack
  rw [execute]
  simp [recover, Nat.not_lt.mpr h]

example : readBack twiceThenTwo 2 8 = none := readBack_eq_none_of_out_of_bounds _ _ _ (by decide)

/-- No prediction from the index alone, including simply copying it,
agrees with the actual machine on all admissible second arguments. -/
theorem index_insufficient (e : Input) (n : Nat) (predict : Nat → Option Packet) :
    ¬ ∀ v : Fin (key e n + 2), predict (key e n) = readBack e n v.val := by
  intro h
  have bad := (h ⟨0, by omega⟩).symm.trans (h ⟨1, by omega⟩)
  rw [replay, replay] at bad
  exact Nat.zero_ne_one (congrArg (fun p : Packet => p.2.val) (Option.some.inj bad))

example : recover (6, 6) ≠ readBack twiceThenTwo 2 0 := by
  rw [show readBack twiceThenTwo 2 0 = some DependentPairSharedClient.wrongAnswer from
    replay _ _ ⟨0, by decide⟩]
  decide

end Machine

abbrev Slots := Fin 1 ⊕ SingleV

def inputs (e : Input) : Context projectionSignature Slots := .extend Γn (B e.expression)

def lifted (e : Input) : PExpr Slots := Expr.rename Sum.inr e.expression

def payload : PExpr Slots := .var (.inl 0)

def packed (e : Input) := Projection.pair N familyB (lifted e) payload

def source (e : Input) := Projection.snd N familyB (packed e)

def fiber (e : Input) := Elimination.instantiate familyB (Projection.fst N familyB (packed e))

/-- Weaken the original index through the dependent declaration, then
consume the newest variable at exactly its declared type. -/
def components (e : Input) :
    ∀ i : Fin (ProjectionRule.components (inputs e) N familyB (lifted e) payload).length,
      Proof ((ProjectionRule.components (inputs e) N familyB (lifted e) payload).get i) := by
  have hi := DependentPairComputedTyping.indexTyped e
  have hb : Proof (type Γn (B e.expression)) :=
    declaration (.B Γn e.expression) (Fin.cases contextN (Fin.cases hi (fun i => Fin.elim0 i)))
  have hc : Proof (ctx (inputs e)) := ctxExtend Γn _ contextN hb
  have hk : Proof (term (inputs e) (lifted e) N) := by
    have h := structural (.weaken Γn (B e.expression) (.term e.expression N))
      (Fin.cases contextN (Fin.cases hb (Fin.cases hi (fun i => Fin.elim0 i))))
    change Proof (term (inputs e) (lifted e) (Expr.rename Sum.inr (N (V := SingleV)))) at h
    rw [DependentPairDeclarations.Terms.rename_N] at h
    exact h
  have hv : Proof (term (inputs e) payload (Elimination.instantiate familyB (lifted e))) := by
    have h := varTerm (inputs e) (.inl 0) hc
    change Proof (term (inputs e) payload (Expr.rename Sum.inr (B e.expression))) at h
    rw [DependentPairDeclarations.Terms.rename_B] at h
    unfold Elimination.instantiate familyB
    rw [DependentPairDeclarations.Terms.subst_B]
    exact h
  have hn := typeN _ hc
  have he := ctxExtend _ _ hc hn
  have hx : Proof (term (.extend (inputs e) N) (.var (.inl 0)) N) := by
    simpa [Context.lookup, N] using varTerm _ (.inl 0) he
  have hf : Proof (type (.extend (inputs e) N) familyB) :=
    declaration (.B (.extend (inputs e) N) (.var (.inl 0))) (Fin.cases he (Fin.cases hx (fun i => Fin.elim0 i)))
  exact Fin.cases hc (Fin.cases hn (Fin.cases hf (Fin.cases hk (Fin.cases hv (fun i => Fin.elim0 i)))))

def native (e : Input) : Proof (term (inputs e) (source e) (fiber e)) := by
  have ps := components e
  have hp := pairRule (.pair (inputs e) N familyB (lifted e) payload) ps
  exact pairRule (.second (inputs e) N familyB (packed e))
    (Fin.cases (ps ⟨0, show 0 < 5 by decide⟩) (Fin.cases (ps ⟨1, show 1 < 5 by decide⟩)
      (Fin.cases (ps ⟨2, show 2 < 5 by decide⟩) (Fin.cases hp (fun i => Fin.elim0 i)))))

def beta (e : Input) : Proof (termEq (inputs e) (source e) payload (B (lifted e))) := by
  have h := pairRule (.secondBeta (inputs e) N familyB (lifted e) payload) (components e)
  change Proof (termEq (inputs e) (source e) payload
    (Elimination.instantiate familyB (lifted e))) at h
  unfold Elimination.instantiate familyB at h
  rw [DependentPairDeclarations.Terms.subst_B] at h
  exact h

/-- Quote the index code and the independent load in the translated telescope. -/
def target (c : Code .target .index) : EExpr Slots :=
  let A := projectionToElimination.act (N (V := Slots))
  let F := projectionToElimination.act (familyB (V := Slots))
  Elimination.second A F
    (Elimination.pack A F (Expr.rename Sum.inr c.targetQuote) (.var (.inl 0)))

theorem exact_quote (e : Input) :
    projectionToElimination.act (source e) = target (indexCode e) := by
  have hi : (indexCode e).targetQuote = projectionToElimination.act e.expression :=
    DependentPairSharedFragment.compiled_target_quote (indexProof .target e)
  unfold source packed target lifted payload
  rw [projectionToElimination_second, projectionToElimination_pair,
    projectionToElimination.rename, projectionToElimination.on_var, hi]

noncomputable def typedTarget (e : Input) :
    Derivation eliminationPresentation (fun _ => Empty)
      (term ((inputs e).map projectionToElimination) (target (indexCode e))
        (projectionToElimination.act (fiber e))) := by
  rw [← exact_quote]
  exact DependentPairJudgments.compile (native e)

noncomputable def targetBeta (e : Input) :
    Derivation eliminationPresentation (fun _ => Empty)
      (termEq ((inputs e).map projectionToElimination) (target (indexCode e)) (.var (.inl 0))
        (projectionToElimination.act (B (lifted e)))) := by
  rw [← exact_quote]
  have h := DependentPairJudgments.compile (beta e)
  change Derivation _ _ (termEq _ _ (projectionToElimination.act payload) _) at h
  unfold payload at h
  rw [projectionToElimination.on_var] at h
  exact h

section Original
open DependentPairComputedTyping

/-- Supply the old declaration for the new variable while keeping the
arithmetic input free. -/
def original (e : Input) : Slots → PExpr SingleV := Sum.elim (fun _ => t e.expression) Expr.var

def originalTyped (e : Input) :
    TypedSubstitution.Typed (R := projectionRules) (H := fun _ => Empty)
      (inputs (.successor e)) Γn (original e) :=
  TypedSubstitution.single (TypedSubstitution.fullProjectionStructural false)
    Γn (B (s e.expression)) (t e.expression) contextN
    (declaration (.t Γn e.expression)
      (Fin.cases contextN (Fin.cases (indexTyped e) (fun i => Fin.elim0 i))))

theorem source_original (e : Input) :
    Expr.subst (original e) (source (.successor e)) = secondRaw e := by
  simp [source, packed, lifted, payload, secondRaw, pairRaw, IndexTerm.expression,
    familyB, N, B, DependentPairDeclarations.Projection.N,
    DependentPairDeclarations.Projection.B, original, Expr.lift, Function.comp_def]

def specialized (e : Input) : Proof (DependentPairSharedTyping.sourceJudgment (.second e)) := by
  have h := TypedSubstitution.substituteFullProjection false (native (.successor e))
    Γn (original e) (originalTyped e)
  change Proof (term Γn (Expr.subst (original e) (source (.successor e)))
    (Expr.subst (original e) (fiber (.successor e)))) at h
  rw [source_original] at h
  simpa [DependentPairSharedTyping.sourceJudgment, fiber, Elimination.instantiate,
    packed, lifted, payload, pairRaw, IndexTerm.expression, familyB, N, B,
    DependentPairDeclarations.Projection.N, DependentPairDeclarations.Projection.B,
    original, Expr.lift, Function.comp_def] using h

theorem target_original (e : Input) :
    Expr.subst (fun v => projectionToElimination.act (original e v))
      (target (indexCode (.successor e))) = (emitted e).targetQuote := by
  rw [← exact_quote, ← projectionToElimination.substitution, source_original]
  unfold emitted
  symm
  exact DependentPairSharedFragment.compiled_target_quote
    (DependentPairSharedFragment.translate (q := .target)
      (DependentPairSharedFragment.translate (q := .extended)
        (DependentPairSharedFragment.secondProof .source e)))

theorem replay_original (e : Input) (n : Nat) :
    readBack (.successor e) n (key e n + 1) = result e n := by
  rw [LanguagePacket.replay]
  exact replay (.successor e) n ⟨key e n + 1, Nat.lt_add_of_pos_right (by decide : 0 < 2)⟩

end Original
end SquareKit.IndependentPacket
