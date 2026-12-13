import Replay
import Contract
import Direct
import SquareKit.FirstOrder

/-! Post-trial comparison. Compile the author's crossings to a two-element
arithmetic model and use the challenger's representation of the rows. -/
namespace Weaving.Compiled
open FirstOrderCompiler FirstOrderRelations FirstOrderCompiler.Display Wedge

def even (n : Nat) : Bool := n % 2 == 0

abbrev bits : Relational.RelRep := ⟨Bool, Nat, fun b n => b = even n⟩

def ops : Primitives bits Op meaning where
  impl p := match p with
    | .lit n => fun _ => even n
    | .add => fun (x, y) => !(x ^^ y)
    | .parity => id
  correct p := by
    cases p with
    | lit => intro _ _ _; rfl
    | parity =>
      intro b n h
      change b = even n at h
      change b = even (n % 2)
      simpa only [even, Nat.mod_mod] using h
    | add =>
      rintro ⟨x,y⟩ ⟨m,n⟩ ⟨hx,hy⟩
      change x = even m at hx
      change y = even n at hy
      change (!(x ^^ y)) = even (m + n)
      rw [hx, hy]
      unfold even
      rw [Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one n with k | k <;> rw [h, k] <;> rfl

def encode : (a : Ty) → Val Nat a → (encoding bits a).R
  | .unit, _ => ()
  | .base, n => even n
  | .prod a b, (x, y) => (encode a x, encode b y)

theorem encode_related (a : Ty) (x : Val Nat a) : (encoding bits a).Rel (encode a x) x := by
  induction a with
  | unit => trivial
  | base => rfl
  | prod a b ha hb => exact ⟨ha x.1, hb x.2⟩

variable {Γ Δ : Ctx} {G : Display Op Γ} {D : Display Op Δ}

def readBit (t : Count Γ) (x : Val Nat (context Γ)) : Bool :=
  (compile (target bits ops) t).impl (encode (context Γ) x)

theorem read_bit (t : Count Γ) (x : Val Nat (context Γ)) :
    readBit t x = even (eval meaning t x) :=
  compile_preserves bits ops t (encode_related _ x)

def strips (w : Wedge G) (x : Point meaning G) :
    WeavingContract.Sample Bool (eval meaning w.height x.val) :=
  fun i j => readBit w.body ((x.val, i.val), j.val)

def weave (w : Wedge G) (x : Point meaning G) : Draft Bool :=
  ⟨_, WeavingContract.expand (strips w x)⟩

theorem weave_eq (w : Wedge G) (x : Point meaning G) :
    weave w x = run loom w x := by
  apply congrArg (Sigma.mk _)
  funext i j
  change readBit w.body ((x.val, i.val), j.val % 2) = even (eval meaning w.body ((x.val, i.val), j.val))
  rw [← read_bit]
  change (compile (target bits ops) w.body).impl ((encode _ x.val, even i.val), even (j.val % 2)) = _
  rw [show even (j.val % 2) = even j.val by simp only [even, Nat.mod_mod]]
  rfl

theorem after_substitution (w : Wedge G) (s : Map meaning D G) (x : Point meaning D) :
    weave (w.reindex s) x = run loom w (s.act x) :=
  (weave_eq _ _).trans (run_reindex loom w s x)

/-- Compare all legal cells, including the empty draft, with both other
authors on the common repair expression. -/
theorem compare_readings (x : Nat) :
    weave sample (point x) = ⟨x, DirectWeave.repair.read id x⟩ ∧
    weave sample (point x) = ⟨x, WeavingContract.repair.read id x⟩ := by
  rw [weave_eq]
  exact ⟨rfl, rfl⟩

theorem changed_readings (x : Nat) :
    weave forward (point x) =
      ⟨DirectWeave.forward.height x, DirectWeave.forward.read id x⟩ ∧
    weave reverse (point x) =
      ⟨DirectWeave.backward.height x, DirectWeave.backward.read id x⟩ := by
  rw [forward_eq, reverse_eq, after_substitution, after_substitution]
  exact ⟨rfl, rfl⟩

theorem to_card (w : Wedge G) (s : Map meaning D G) (x : Point meaning D) :
    map punch (weave (w.reindex s) x) = run card w (s.act x) :=
  (congrArg (map punch) (after_substitution w s x)).trans (punch_preserves.run_map _ _)

example :
    repair (weave forward (point 1)) (by decide) = true ∧
    repair (weave reverse (point 1)) (by decide) = false := ⟨rfl, rfl⟩

/-- The compressed interpretation cannot replace natural height computation. -/
theorem no_height :
    ¬ ∃ f : Bool → Nat, ∀ x, f (even x) = (run loom sample (point x)).1 := by
  rintro ⟨f, h⟩
  exact (by decide : 0 ≠ 2) ((h 0).symm.trans (h 2))

end Weaving.Compiled
