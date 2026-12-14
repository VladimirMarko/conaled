import Examples.NativeBitEmitted

namespace SquareKit.NativeBit.Semantics.Feeds
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual FlagPacket
open Judgment

variable {V W : Type} {Γ : Context (Ext source) V}

def bind (x b : Term V) : KY → Term V := insert b (arg x)

def env (h : Proof source (ctx Γ)) {x b : Term V}
    (hx : Proof source (term Γ x (indexTy source))) (hb : Proof source (term Γ b bitTy)) :
    Env source inputs Γ (bind x b) :=
  TypedSubstitution.extendSource (keyArgs h hx) bitTy b (by rw [subst_bit]; exact hb)

theorem subst_key (σ : V → Term W) (x : Term V) :
    Expr.subst σ (key x) = key (Expr.subst σ x) := by
  unfold key
  rw [Expr.subst_comp]
  congr 1
  funext v
  cases v with
  | inl => rfl
  | inr v => exact v.elim

theorem subst_body (σ : V → Term W) (x b : Term V) (p : Policy) :
    Expr.subst σ (body x b p) = body (Expr.subst σ x) (Expr.subst σ b) p := by
  unfold body
  rw [Expr.subst_comp]
  congr 1
  funext v
  cases v with
  | inl i =>
    change Expr.subst σ (policy (key x) b p) = _
    rw [subst_policy, subst_key]
    rfl
  | inr v =>
    cases v with
    | inl => rfl
    | inr v => exact v.elim

theorem read (σ : KY → Term V) (p : Policy) :
    readBody (translate.act (Expr.subst σ (program p))) = some p := by
  rw [program, subst_body, read_body]

def checked (σ : KY → Term V) (e : Env source inputs Γ σ) (p : Policy) :=
  NativeBit.compile (specialize (bodyTyped inputsWF openIndex openBit p) e)

theorem meaning (σ : KY → Term V) (ρ : V → D) (x : Nat) (v : Bool)
    (h : packetModel.eval ρ ∘ σ = input x v) (p : Policy) :
    (Split.extended packet pick).eval ρ (translate.act (Expr.subst σ (program p))) =
      val (.number (pick (answer v p) (x + 1))) := by
  rw [Split.translated, Algebra.subst]
  change packetModel.eval (packetModel.eval ρ ∘ σ) _ = _
  rw [h, result]

theorem supplies {ρ : V → D} {k b : Term V} {x : Nat} {v : Bool}
    (a : packetModel.eval ρ k = val (.number x))
    (f : packetModel.eval ρ b = val (.bit v)) :
    packetModel.eval ρ ∘ bind k b = input x v := by
  funext i
  rcases i with i | (i | i)
  · exact f
  · exact a
  · exact i.elim

abbrev Extra := More KY
def scope := inputs.extend bitTy

def add (h : Proof source (ctx Γ)) {x a : Term V} (d : Proof source (term Γ x a)) :
    Proof source (term (Γ.extend bitTy) (older x) (older a)) :=
  TypedSubstitution.weaken (core source) Γ bitTy (.term x a) h (bitTyped h) d

def scopeWF : Proof source (ctx scope) :=
  TypedSubstitution.rule (core source) (.extend inputs bitTy)
    (Fin.cases inputsWF (Fin.cases (bitTyped inputsWF) (fun i => Fin.elim0 i)))

def oldKey : Proof source (term scope (older (older recent)) (indexTy source)) := by
  have d := add inputsWF openIndex
  unfold older indexTy at d
  rw [DependentPairDeclarations.Terms.rename_N] at d
  exact d

inductive Switch where
  | original
  | fresh
  | lit (value : Bool)
  deriving DecidableEq, Repr

def Switch.raw : Switch → Term Extra
  | .original => older recent
  | .fresh => recent
  | .lit b => literal b

def Switch.typed (a : Switch) : Proof source (term scope a.raw bitTy) := by
  cases a with
  | original =>
    have d := add inputsWF openBit
    have e : older (bitTy (S := projectionSignature) (V := KY)) = bitTy := by
      rw [older, ← Expr.subst_vars, subst_bit]
    rw [e] at d
    exact d
  | fresh =>
    have d := TypedSubstitution.rule (core source) (.variable scope (.inl 0))
      (Fin.cases scopeWF (fun i => Fin.elim0 i))
    change Proof source (term scope recent (Expr.rename Sum.inr bitTy)) at d
    rw [← Expr.subst_vars, subst_bit] at d
    exact d
  | lit b => exact literalTyped scopeWF b

def shift : Nat → Term Extra
  | 0 => older (older recent)
  | n+1 => key (shift n)

def shiftTyped : (n : Nat) → Proof source (term scope (shift n) (indexTy source))
  | 0 => oldKey
  | n+1 => keyTyped scopeWF (shiftTyped n)

def plug (n : Nat) (a : Switch) := bind (shift n) a.raw
def supplyEnv (n : Nat) (a : Switch) : Env source inputs scope (plug n a) :=
  env scopeWF (shiftTyped n) a.typed

theorem weaken (p : Policy) : Expr.subst (plug 0 .original) (program p) = older (program p) := by
  rw [older, ← Expr.subst_vars]
  congr 1
  funext i
  rcases i with i | (i | i)
  · rw [Subsingleton.elim i 0]; rfl
  · rw [Subsingleton.elim i 0]; rfl
  · exact i.elim

def assignment (x : Nat) (a b : Bool) : Extra → D :=
  Algebra.push (input x a) (val (.bit b))

def Switch.select (a b : Bool) : Switch → Bool
  | .original => a
  | .fresh => b
  | .lit v => v

theorem Switch.read (x : Nat) (a b : Bool) (s : Switch) :
    packetModel.eval (assignment x a b) s.raw = val (.bit (s.select a b)) := by
  cases s with
  | original | fresh => rfl
  | lit v => cases v <;> rfl

theorem shifted (x : Nat) (a b : Bool) (n : Nat) :
    packetModel.eval (assignment x a b) (shift n) = val (.number (x+n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shift, key, Algebra.subst]
    have e : packetModel.eval (assignment x a b) ∘ arg (shift n) = index (x+n) := by
      funext i
      cases i with
      | inl => exact ih
      | inr v => exact v.elim
    rw [e]
    have k := eval_key (x+n) false
    rw [key, Algebra.subst] at k
    exact k

theorem plug_eq (x : Nat) (a b : Bool) (n : Nat) (s : Switch) :
    packetModel.eval (assignment x a b) ∘ plug n s = input (x+n) (s.select a b) :=
  supplies (shifted x a b n) (s.read x a b)

end SquareKit.NativeBit.Semantics.Feeds
