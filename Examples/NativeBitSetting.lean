import Examples.ChoiceSubstitution

/-! Selection using only the existing display operations. -/
namespace SquareKit.NativeBitSetting
open SquareKit.FlagPacket FirstOrderCompiler SquareKit.GuardedChoices
open FirstOrderCompiler.Display (Point Section Map)
variable {Γ : Ctx} {G : Display Prim Γ}
def tree (k f : Expr Γ) : Policy → Expr Γ
  | .zero => zero
  | .keep => k
  | .ifSet y n => mux f (tree k f n) (tree k f y)

theorem computes (k f : Expr Γ) (ρ : Val Nat (context Γ)) (b : Bool)
    (h : eval interpret f ρ = bit b) (p : Policy) :
    eval interpret (tree k f p) ρ = (p.select (eval interpret k ρ) b).val := by
  induction p with
  | keep | zero => rfl
  | ifSet y n hy hn =>
    change interpret .mux (eval interpret f ρ, eval interpret (tree k f n) ρ,
      eval interpret (tree k f y) ρ) = _
    rw [h, mux_bit, hy, hn]
    cases b <;> rfl

def selected (k : Expr Γ) (f : Section interpret G (inc one)) (p : Policy) :
    Section interpret G (inc (inc k)) where
  body := tree k f.body p
  valid x := by
    have h : eval interpret f.body x.val < 2 := f.valid x
    obtain ⟨b, hb⟩ : ∃ b, eval interpret f.body x.val = bit b := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | h
      · exact ⟨false, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)⟩
      · exact ⟨true, h⟩
    rw [computes _ _ _ _ hb]
    exact Fin.isLt _

def inputs := base.extend (inc one)
def flag : Section interpret inputs (inc one) := ⟨newest, fun x => x.property.2⟩
def key : Expr Args := inc (.var (.there .here))
def args (x : Nat) (b : Bool) : Point interpret inputs :=
  ⟨(((), x), bit b), trivial, by change bit b < 2; cases b <;> decide⟩

theorem observed (p : Policy) (x : Nat) (b : Bool) :
    (selected key flag p).observe (args x b) =
      ⟨x + 1 + 2, (direct p x b).2⟩ := by
  exact congrArg (fun z : Fin (x + 1 + 2) => (⟨x + 1 + 2, z⟩ : (n : Nat) × Fin n))
    (Fin.ext (computes key flag.body (args x b).val b rfl p))

example : (selected key flag nested).body ≠ (selected key flag gate).body := by
  intro h
  have e := congrArg sizeOf h
  exact (by decide : sizeOf (selected key flag nested).body ≠ sizeOf (selected key flag gate).body) e

example : (selected zero flag .keep).body = (selected zero flag .zero).body := rfl

theorem lost (decode : (Nat → Bool → (n : Nat) × Fin n) → Policy)
    (h : ∀ p, decode (fun x b => (selected key flag p).observe (args x b)) = p) :
    False := by
  have eq : (fun x b => (selected key flag nested).observe (args x b)) =
      (fun x b => (selected key flag gate).observe (args x b)) := by
    funext x b
    rw [observed, observed]
    cases b <;> rfl
  exact (by decide : nested ≠ gate) ((h nested).symm.trans ((congrArg decode eq).trans (h gate)))

theorem subst_tree {Δ : Ctx} (s : Term.Sub Prim Γ Δ) (k f : Expr Γ) (p : Policy) :
    Term.subst s (tree k f p) = tree (Term.subst s k) (Term.subst s f) p := by
  induction p with
  | keep | zero => rfl
  | ifSet y n hy hn =>
    exact congrArg₂ (mux (Term.subst s f)) hn hy

theorem unused {Δ : Ctx} {D : Display Prim Δ} (s : Map interpret D G)
    (k C : Expr Γ) (f : Section interpret G (inc one)) (p : Policy)
    (x : Point interpret (.extend D (Term.subst s.raw C))) :
    (((selected k f p).reindex (Map.drop G C)).reindex (s.lift C)).observe x =
      (selected k f p).observe (s.act ((Map.drop D (Term.subst s.raw C)).act x)) := by
  rw [Section.observe_weaken, Section.observe_reindex]

def swapped := Policy.ifSet .zero .keep
example : ((selected key flag swapped).observe (args 5 false)).2.val = 6 ∧
    ((selected key flag gate).observe (args 5 false)).2.val = 0 := ⟨rfl, rfl⟩

end SquareKit.NativeBitSetting

namespace SquareKit.NativeBitSetting.Declarations
open SquareKit.FlagPacket

structure DataAt (B : Nat → Type) where
  C : (k : Nat) → B k → Type
  d : Nat → Nat
  t : (m : Nat) → B (m + 1)
  u : (m : Nat) → C (m + 1) (t m)

def sparse : DataAt Fin :=
  ⟨fun _ _ => Unit, fun m => 2 * m, fun m => ⟨m, Nat.lt_succ_self m⟩, fun _ => ()⟩

theorem missing : ¬ Nonempty ((k : Nat) → Fin k) :=
  fun ⟨z⟩ => Fin.elim0 (z 0)

def packets : DataAt (fun k => Fin (k + 2)) :=
  ⟨fun _ _ => Unit, fun m => 2 * m, fun m => Policy.keep.select (m + 1) false, fun _ => ()⟩

example : Nonempty ((k : Nat) → Fin (k + 2)) :=
  ⟨fun k => Policy.zero.select k false⟩
example (k : Nat) : (Policy.keep.select k false).val = k := rfl
example : Policy.keep.select 0 true = Policy.zero.select 0 true := rfl
example : Policy.keep.select 6 true ≠ Policy.zero.select 6 true := by decide

end SquareKit.NativeBitSetting.Declarations
