import Examples.NativeBitTranslation

/-! Supply a native control to the old open projection and translate the resulting term. -/
namespace SquareKit.NativeBit
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments
open Judgment FlagPacket
open DependentPairTheoryTransport (N B SingleV)

theorem include_index :
    (includeOld source).act (N (V := V)) = indexTy source := by
  change Expr.app (S := Ext source) (.inl (.declaration .N)) _ = _
  congr 1
  funext i
  nomatch i

theorem include_fiber (a : PExpr V) :
    (includeOld source).act (B a) = fiber source ((includeOld source).act a) := by
  change Expr.app (S := Ext source) (.inl (.declaration .B)) _ = _
  congr 1
  funext i
  change Fin 1 at i
  fin_cases i
  exact (includeOld source).rename Sum.inr a

theorem key_context :
    DependentPairTypedClient.Γn.map (includeOld source) = keyCtx source := by
  unfold DependentPairTypedClient.Γn keyCtx
  rw [Context.map, include_index]
  rfl

variable {Γ : Context (Ext source) V}
variable {x b : Raw projectionSignature V}

def arg (x : Raw projectionSignature V) : SingleV → Raw projectionSignature V :=
  insert x Empty.elim

def key (x : Raw projectionSignature V) :=
  Expr.subst (arg x) ((includeOld source).act successor.expression)

def indexEnv (h : Proof source (ctx Γ)) (hx : Proof source (term Γ x (indexTy source))) :
    Env source (DependentPairTypedClient.Γn.map (includeOld source)) Γ (arg x) := by
  rw [key_context]
  exact keyArgs h hx

def keyTyped (h : Proof source (ctx Γ)) (hx : Proof source (term Γ x (indexTy source))) :
    Proof source (term Γ (key x) (indexTy source)) := by
  have t := specialize (retain source (DependentPairComputedTyping.indexTyped successor))
    (indexEnv h hx)
  change Proof source (term Γ (key x) (Expr.subst (arg x) ((includeOld source).act N))) at t
  rw [include_index, DependentPairDeclarations.Terms.subst_N] at t
  exact t

def args (x b : Raw projectionSignature V) (p : Policy) :=
  insert (policy (key x) b p) (arg x)

def bodyEnv (h : Proof source (ctx Γ)) (hx : Proof source (term Γ x (indexTy source)))
    (hb : Proof source (term Γ b bitTy)) (p : Policy) :
    Env source ((IndependentPacket.inputs successor).map (includeOld source)) Γ (args x b p) := by
  rw [IndependentPacket.inputs, Context.map, include_fiber]
  exact TypedSubstitution.extendSource (indexEnv h hx) _ _
    (by rw [DependentPairDeclarations.Terms.subst_B]; exact policyTyped h (keyTyped h hx) hb p)

def body (x b : Raw projectionSignature V) (p : Policy) :=
  Expr.subst (args x b p) ((includeOld source).act (IndependentPacket.source successor))

def bodyType (x b : Raw projectionSignature V) (p : Policy) :=
  Expr.subst (args x b p) ((includeOld source).act (IndependentPacket.fiber successor))

def bodyTyped (h : Proof source (ctx Γ)) (hx : Proof source (term Γ x (indexTy source)))
    (hb : Proof source (term Γ b bitTy)) (p : Policy) :
    Proof source (term Γ (body x b p) (bodyType x b p)) :=
  specialize (retain source (IndependentPacket.native successor)) (bodyEnv h hx hb p)

def bodyBeta (h : Proof source (ctx Γ)) (hx : Proof source (term Γ x (indexTy source)))
    (hb : Proof source (term Γ b bitTy)) (p : Policy) :
    Proof source (termEq Γ (body x b p) (policy (key x) b p) (fiber source (key x))) := by
  have d := specialize (retain source (IndependentPacket.beta successor)) (bodyEnv h hx hb p)
  change Proof source (termEq Γ (body x b p) (policy (key x) b p)
    (Expr.subst (args x b p) ((includeOld source).act (B (IndependentPacket.lifted successor))))) at d
  rw [include_fiber, DependentPairDeclarations.Terms.subst_B, IndependentPacket.lifted,
    (includeOld source).rename, Expr.subst_rename] at d
  exact d

def literalBeta (h : Proof source (ctx Γ)) (hx : Proof source (term Γ x (indexTy source)))
    (v : Bool) (p : Policy) :
    Proof source (termEq Γ (body x (literal v) p) (leaf (key x) (answer v p))
      (fiber source (key x))) :=
  TypedSubstitution.rule (core source) (.termTrans Γ _ _ _ (fiber source (key x)))
    (Fin.cases (bodyBeta h hx (literalTyped h v) p)
      (Fin.cases (result h (keyTyped h hx) v p) (fun i => Fin.elim0 i)))

def emittedBody (x b : Raw projectionSignature V) (p : Policy) :=
  Expr.subst (insert (policy (translate.act (key x)) (translate.act b) (emit p).quote)
    (insert (translate.act x) Empty.elim))
    ((includeOld target).act (IndependentPacket.target (IndependentPacket.indexCode successor)))

theorem exact_body (x b : Raw projectionSignature V) (p : Policy) :
    translate.act (body x b p) = emittedBody x b p := by
  rw [body, translate.substitution, old, IndependentPacket.exact_quote, emittedBody, quote_emit]
  congr 1
  funext i
  cases i with
  | inl => exact map_policy _ _ _
  | inr j =>
    cases j with
    | inl => rfl
    | inr e => exact e.elim

def emittedTyped (h : Proof source (ctx Γ)) (hx : Proof source (term Γ x (indexTy source)))
    (hb : Proof source (term Γ b bitTy)) (p : Policy) :
    Proof target (term (Γ.map translate) (emittedBody x b p) (translate.act (bodyType x b p))) := by
  rw [← exact_body]
  exact NativeBit.compile (bodyTyped h hx hb p)

def emittedBeta (h : Proof source (ctx Γ)) (hx : Proof source (term Γ x (indexTy source)))
    (v : Bool) (p : Policy) :
    Proof target (termEq (Γ.map translate) (emittedBody x (literal v) p)
      (leaf (translate.act (key x)) (answer v p)) (fiber target (translate.act (key x)))) := by
  rw [← exact_body, ← map_leaf, ← map_fiber]
  exact NativeBit.compile (literalBeta h hx v p)

def keyWF : Proof source (ctx (keyCtx source)) := by
  rw [← key_context]
  exact retain source DependentPairTypedClient.contextN

def inputs := (keyCtx source).extend bitTy

def inputsWF : Proof source (ctx inputs) :=
  TypedSubstitution.rule (core source) (.extend _ _)
    (Fin.cases keyWF (Fin.cases (bitTyped keyWF) (fun i => Fin.elim0 i)))

def openIndex : Proof source (term inputs (older recent) (indexTy source)) := by
  have d := TypedSubstitution.rule (core source) (.variable inputs (.inr (.inl 0)))
    (Fin.cases inputsWF (fun i => Fin.elim0 i))
  change Proof source (term inputs (older recent) (older (older (indexTy source)))) at d
  unfold older indexTy at d
  rw [DependentPairDeclarations.Terms.rename_N, DependentPairDeclarations.Terms.rename_N] at d
  exact d

def openBit : Proof source (term inputs recent bitTy) := by
  have d := TypedSubstitution.rule (core source) (.variable inputs (.inl 0))
    (Fin.cases inputsWF (fun i => Fin.elim0 i))
  change Proof source (term inputs recent (Expr.rename Sum.inr bitTy)) at d
  rw [← Expr.subst_vars, subst_bit] at d
  exact d

def openProgram (p : Policy) := emittedTyped inputsWF openIndex openBit p

def supply (v : Bool) := TypedSubstitution.single (core source) (keyCtx source) bitTy
  (literal v) keyWF (literalTyped keyWF v)

def underBinder (p : Policy) (v : Bool) :=
  unused inputsWF (keyTyped inputsWF openIndex) openBit p (bitTyped inputsWF) (supply v)

/-- Read the payload of the pair supplied to the split. Only the output
of this compiler on this client is covered by the round trip. -/
def readPack : Raw eliminationSignature V → Option Policy
  | .app (.inl .pack) es => observe (es (3 : Fin 4))
  | _ => none

def readBody : Raw eliminationSignature V → Option Policy
  | .app (.inl .split) es => readPack (es (4 : Fin 5))
  | _ => none

theorem read_body (x b : Raw projectionSignature V) (p : Policy) :
    readBody (translate.act (body x b p)) = some p := by
  rw [exact_body, emittedBody, quote_emit]
  change observe (zero (zero (policy (translate.act (key x)) (translate.act b) p))) = _
  unfold DependentPairPresentations.zero
  rw [rename_policy, rename_policy, observe_policy]

theorem distinct (x b : Raw projectionSignature V) {p q : Policy} (ne : p ≠ q) :
    translate.act (body x b p) ≠ translate.act (body x b q) := by
  intro eq
  have e := congrArg readBody eq
  rw [read_body, read_body] at e
  exact ne (Option.some.inj e)

example (x b : Raw projectionSignature V) :
    translate.act (body x b nested) ≠ translate.act (body x b gate) :=
  distinct _ _ (by decide)

def swapped := Policy.ifSet .zero .keep

example (x b : Raw projectionSignature V) :
    translate.act (body x b swapped) ≠ translate.act (body x b gate) :=
  distinct _ _ (by decide)

def value (k : Nat) (v : Bool) : Fin (k + 2) :=
  if v then ⟨k, by omega⟩ else ⟨0, by omega⟩

theorem answer_eq (k : Nat) (v : Bool) (p : Policy) :
    value k (answer v p) = p.select k v := by
  induction p with
  | keep | zero => rfl
  | ifSet y n hy hn =>
    cases v
    · exact hn
    · exact hy

example (x : Nat) (v : Bool) :
    value (x+1) (answer v swapped) ≠ value (x+1) (answer v gate) := by
  cases v <;> simp [value, swapped, gate, answer]

open FirstOrderCompiler

theorem execute_readback (k b : Raw projectionSignature V) (p : Policy)
    (x : Nat) (v : Bool) {tail} (z : StackMachine.Stack Nat tail) :
    (readBody (translate.act (body k b p))).map (fun q =>
      StackMachine.run interpret (code q tail) ((((), x), bit v), z)) =
      some ((x+1, (value (x+1) (answer v p)).val), z) := by
  rw [read_body, Option.map_some, FlagPacket.execute, answer_eq]
  rfl

/-- The original family can still be formed at a new argument. -/
def fiberTyped (h : Proof source (ctx Γ)) (hx : Proof source (term Γ x (indexTy source))) :
    Proof source (type Γ (fiber source x)) := by
  have oldB : DependentPairTypedClient.Proof
      (type DependentPairTypedClient.Γn (B (.var DependentPairTheoryTransport.m))) :=
    DependentPairTypedClient.declaration (.B _ _)
      (Fin.cases DependentPairTypedClient.contextN
        (Fin.cases DependentPairTypedClient.varN (fun i => Fin.elim0 i)))
  have d := specialize (retain source oldB) (indexEnv h hx)
  change Proof source (type Γ (Expr.subst (arg x)
    ((includeOld source).act (B (.var DependentPairTheoryTransport.m))))) at d
  rw [include_fiber, DependentPairDeclarations.Terms.subst_B] at d
  exact d

def pairWF : Proof source (ctx (pairCtx source)) := by
  have hk : Proof source (term (keyCtx source) recent (indexTy source)) := by
    rw [← key_context, ← include_index]
    exact retain source DependentPairTypedClient.varN
  have ht := fiberTyped keyWF hk
  have hh : Proof source (ctx (highCtx source)) :=
    TypedSubstitution.rule (core source) (.extend _ _)
      (Fin.cases keyWF (Fin.cases ht (fun i => Fin.elim0 i)))
  have d := TypedSubstitution.weaken (core source) _ _ (.type (fiber source recent)) keyWF ht ht
  change Proof source (type (highCtx source) (Expr.rename Sum.inr (fiber source recent))) at d
  rw [DependentPairDeclarations.Terms.rename_B] at d
  exact TypedSubstitution.rule (core source) (.extend _ _)
    (Fin.cases hh (Fin.cases d (fun i => Fin.elim0 i)))

def assertionWF (r : Rule) : Proof source (ctx (assertion source r).context) := by
  cases r with
  | bit | value => exact TypedSubstitution.rule (core source) .empty (fun i => Fin.elim0 i)
  | choose => exact keyWF
  | test =>
    exact TypedSubstitution.rule (core source) (.extend _ _)
      (Fin.cases pairWF (Fin.cases (bitTyped pairWF) (fun i => Fin.elim0 i)))
  | compute => exact pairWF

def targetWF (r : Rule) : Proof target (ctx (assertion target r).context) := by
  rw [← assertion_image]
  exact NativeBit.compile (assertionWF r)

/-- Weaken the whole projection, supply the original bit under the new
binder, then instantiate the unused bit with the opposite value. -/
def dropBit (v : Bool) : KY → Raw projectionSignature K := insert (literal v) Expr.var

def noCapture (v : Bool) (p : Policy) :
    Proof source (term (keyCtx source)
      (Expr.subst (dropBit v) (body (older recent) recent p))
      (Expr.subst (dropBit v) (bodyType (older recent) recent p))) := by
  let e : Raw projectionSignature KY := body (older recent) recent p
  let T : Raw projectionSignature KY := bodyType (older recent) recent p
  have wk := TypedSubstitution.weaken (core source) inputs bitTy (.term e T)
    inputsWF (bitTyped inputsWF) (bodyTyped inputsWF openIndex openBit p)
  have ext := TypedSubstitution.lift (core source) (supply v) bitTy
    (specialize (bitTyped inputsWF) (supply v))
  have d := specialize (A := source) wk ext
  change Proof source (term ((keyCtx source).extend (Expr.subst (dropBit v) bitTy))
    (Expr.subst (Expr.lift (dropBit v)) (older e))
    (Expr.subst (Expr.lift (dropBit v)) (older T))) at d
  rw [subst_bit, subst_weak, subst_weak] at d
  have out := specialize d (supply (!v))
  change Proof source (term (keyCtx source)
    (Expr.subst (dropBit (!v)) (older (Expr.subst (dropBit v) e)))
    (Expr.subst (dropBit (!v)) (older (Expr.subst (dropBit v) T)))) at out
  have id' : dropBit (!v) ∘ Sum.inr = Expr.var := rfl
  rw [subst_older, subst_older, id', Expr.subst_id, Expr.subst_id] at out
  exact out

end SquareKit.NativeBit
