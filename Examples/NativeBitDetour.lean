import Examples.NativeBitReflection
import Examples.NativeBitRetraction

/-! An old conclusion whose proof uses the new section at an index
without a definable old choice, and transitivity through a mixed projection. -/
namespace SquareKit.NativeBit.Reflection
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Judgment
open DependentPairTheoryTransport Semantics FlagPacket
open DependentPairTypedClient (contextN varN)

def x := Index.word (.var m)
def y := Payload.chosen x
def mixedIndex := inc.act (s (.var m))
def high := inc.act (t (.var m))
def low := leaf mixedIndex false
def mixed := branch mixedIndex (literal true) high low

abbrev New := Raw projectionSignature SingleV
abbrev At (u : New) := Proof source (term (keyCtx source) u (fiber source mixedIndex))
abbrev Law (u v : New) :=
  Proof source (termEq (keyCtx source) u v (fiber source mixedIndex))

def ix : Proof source (term (keyCtx source) mixedIndex (indexTy source)) := by
  have h := retain source x.step.typed
  change Proof source (term (Γ.map inc) mixedIndex (inc.act N)) at h
  rw [key_context, include_index] at h
  exact h

def highTyped : At high := by
  have h := retain source y.typed
  change Proof source (term (Γ.map inc) high (inc.act (B (s (.var m))))) at h
  rw [key_context, include_fiber] at h
  exact h

def lowTyped : At low := leafTyped keyWF ix false

def both : At mixed := branchTyped keyWF ix (literalTyped keyWF true) highTyped lowTyped

def computeHigh : Law mixed high := compute keyWF ix highTyped lowTyped true

def mixArgs : IndependentPacket.Slots → New := insert mixed Expr.var

def assigned : Env source ((IndependentPacket.inputs successor).map inc) (keyCtx source) mixArgs := by
  rw [IndependentPacket.inputs, Context.map, include_fiber, key_context]
  have idEnv : Env source (keyCtx source) (keyCtx source) Expr.var :=
    TypedSubstitution.identity (core source) _ keyWF
  exact TypedSubstitution.extendSource idEnv _ _ (by rw [Expr.subst_id]; exact both)

def inner := Expr.subst mixArgs (inc.act (IndependentPacket.source successor))

def projection : Law inner mixed := by
  have p := specialize (retain source (IndependentPacket.beta successor)) assigned
  change Proof source (termEq (keyCtx source) inner mixed
    (Expr.subst mixArgs (inc.act (B (IndependentPacket.lifted successor))))) at p
  rw [include_fiber, DependentPairDeclarations.Terms.subst_B,
    IndependentPacket.lifted, inc.rename, Expr.subst_rename] at p
  have e : mixArgs ∘ Sum.inr = Expr.var := rfl
  rw [e, Expr.subst_id] at p
  exact p

def sym {a b : New} (h : Law a b) : Law b a :=
  TypedSubstitution.rule (core source) (.termSymm _ _ _ _) (Fin.cases h fun i => Fin.elim0 i)

def join {a b c : New} (h : Law a b) (k : Law b c) : Law a c :=
  TypedSubstitution.rule (core source) (.termTrans _ _ _ _ _)
    (Fin.cases h (Fin.cases k fun i => Fin.elim0 i))

abbrev oldLaw := termEq Γ y.snd.raw y.raw (B x.step.raw)

def gap := leaf (recent (V := Empty) (S := projectionSignature)) false

def gapTyped : Proof source (term (keyCtx source) gap (fiber source recent)) := by
  have h := retain source varN
  change Proof source (term (Γ.map inc) recent (inc.act N)) at h
  rw [key_context, include_index] at h
  exact leafTyped keyWF h false

def gapArgs : KY → New := insert gap Expr.var

/-- Import a judgment in the larger telescope. The assignment for its
unused slot cannot be given by an old term at this scope. -/
def discharge : After oldLaw := by
  have f := DependentPairTypedClient.declaration (.B Γ (.var m))
    (Fin.cases contextN (Fin.cases varN fun i => Fin.elim0 i))
  have d := DependentPairTypedClient.structural (.weaken Γ (B (.var m)) oldLaw.form)
    (Fin.cases contextN (Fin.cases f (Fin.cases y.snd.law fun i => Fin.elim0 i)))
  have e : Env source ((Γ.extend (B (.var m))).map inc) (keyCtx source) gapArgs := by
    rw [Context.map, key_context, include_fiber]
    exact TypedSubstitution.single (core source) _ _ _ keyWF gapTyped
  have p := specialize (retain source d) e
  change Proof source (termEq (keyCtx source)
    (Expr.subst gapArgs (inc.act (Expr.rename Sum.inr y.snd.raw)))
    (Expr.subst gapArgs (inc.act (Expr.rename Sum.inr y.raw)))
    (Expr.subst gapArgs (inc.act (Expr.rename Sum.inr (B x.step.raw))))) at p
  have id' : gapArgs ∘ Sum.inr = Expr.var := rfl
  simp only [inc.rename, Expr.subst_rename, id', Expr.subst_id] at p
  change Proof source (termEq (Γ.map inc) (inc.act y.snd.raw) (inc.act y.raw) (inc.act (B x.step.raw)))
  rw [key_context]
  exact p

def cross : Proof source (termEq (Γ.map inc) (inc.act y.snd.raw) inner (inc.act (B x.step.raw))) := by
  have p := discharge
  change Proof source (termEq (Γ.map inc) (inc.act y.snd.raw) high (inc.act (B x.step.raw))) at p
  rw [key_context, include_fiber] at p ⊢
  exact join p (sym (join projection computeHigh))

def backToOld : Proof source (termEq (Γ.map inc) inner high (inc.act (B x.step.raw))) := by
  rw [key_context, include_fiber]
  exact join projection computeHigh

def detour : After oldLaw :=
  TypedSubstitution.rule (core source)
    (.termTrans (Γ.map inc) (inc.act y.snd.raw) inner high (inc.act (B x.step.raw)))
    (Fin.cases cross (Fin.cases backToOld fun i => Fin.elim0 i))

def query := Request.same .variable 1 .variable 0 (.step .variable)

def recovered : Old oldLaw := query.recover detour

/-- Inspect just the final inference. -/
def usedTrans : {j : Judgment (Ext source)} → Proof source j → Bool
  | _, .hyp e => e.elim
  | _, .rule r _ => match (r : Contextual.Label (row source)) with
    | .core (.termTrans ..) => true
    | _ => false

theorem changed : detour ≠ retain source recovered := by
  intro h
  have e : true = false := congrArg usedTrans h
  contradiction

theorem distinct_branches : high ≠ low := by
  intro h
  have e := congrArg (fun a => observe a) h
  have impossible : none = some Policy.zero := e
  cases impossible

theorem gap_is_new : ¬ ∃ a : RawIndex, Nonempty (Old (term Γ a (B (.var m)))) :=
  fun ⟨a, h⟩ => missing a h

def lhs := x.step.double
def rhs := x.double.step.step

theorem arithmetic (v : Nat) :
    lhs.nf.meaning (fun _ => v) = rhs.nf.meaning (fun _ => v) := by
  change 2 * (v + 1) = 2 * v + 1 + 1
  omega

theorem distinct_index : ¬ Nonempty (After (termEq Γ lhs.raw rhs.raw N)) := by
  rintro ⟨h⟩
  have ne : lhs.nf ≠ rhs.nf := by
    change IndexTerm.double _ ≠ IndexTerm.successor _
    intro he
    cases he
  exact ne (agrees lhs rhs (interpreted h).2)

end SquareKit.NativeBit.Reflection
