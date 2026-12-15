import Examples.BoundedRecovery
import SquareKit.FiniteMonoidPower

/-! No finite prefix of overflows decides whether any test succeeds. -/
namespace BoundedProbe

def saturate : Request := fun _ _ _ x _ => FinitePower.power x

theorem stable : Natural saturate := by
  intro _ _ _ _ _ _ f x _ _ _
  exact FinitePower.natural f x

theorem overflow (n : Nat) : probe saturate n = none := by
  let k := (Fintype.card (Cap n)).factorial
  have h : probe saturate n = Cap.clip n (Word.generator ^ k) :=
    (map_pow (Cap.quotient n) Word.generator k).symm
  have idem : Cap.clip n (Word.generator ^ (k+k)) = Cap.clip n (Word.generator ^ k) := by
    rw [pow_add, show ∀ x y : Word, Cap.clip n (x*y) = Cap.clip n x * Cap.clip n y
        from fun x y => Cap.clip_cat x y, ← h]
    exact FinitePower.idem (Cap.clip n Word.generator)
  rw [h]
  by_cases hk : (Word.generator ^ k).size ≤ n
  · have e := congrArg Word.size (Cap.hit.mp (idem.trans (show
        Cap.clip n (Word.generator ^ k) = some ⟨_,hk⟩ from dite_eq_left hk)))
    change (Word.generator ^ (k+k)).size = (Word.generator ^ k).size at e
    rw [Cap.generator_size, Cap.generator_size] at e
    have : 0 < k := Nat.factorial_pos _
    omega
  · exact dite_eq_right hk

theorem no_code : ¬∃ t, Implements t saturate := by
  rw [criterion saturate stable]
  rintro ⟨n,v,h⟩
  rw [overflow] at h
  contradiction

end BoundedProbe

namespace BoundedProbe

def delay (k : Nat) : Request := fun _ _ _ a b => b^[k] a

theorem natural_delay (k : Nat) : Natural (delay k) := by
  intro _ _ _ _ _ _ f a b c h
  exact Function.Semiconj.iterate_right h k a

theorem trial (k n : Nat) :
    probe (delay k) n = Cap.clip n (Word.wrap^[k] Word.generator) := by
  have h : Function.Semiconj (Cap.clip n) Word.wrap Cap.wrap := Cap.clip_wrap
  exact (h.iterate_right k Word.generator).symm

theorem length_delay (k : Nat) : (Word.wrap^[k] Word.generator).size = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg Nat.succ ih

theorem succeeds (k : Nat) :
    probe (delay k) (k+1) = some ⟨_,(length_delay k).le⟩ :=
  (trial k _).trans (dite_eq_left (length_delay k).le)

theorem finite_prefix (k : Nat) :
    (∀ n ≤ k, probe (delay k) n = probe saturate n) ∧
    (∃ t, Implements t (delay k)) ∧ ¬∃ t, Implements t saturate := by
  refine ⟨?_, (criterion _ (natural_delay k)).mpr ⟨k+1,_,succeeds k⟩,no_code⟩
  intro n hn
  rw [overflow,trial]
  exact dite_eq_right (by rw [length_delay]; omega)

theorem Word.self (w : Word) : read generator wrap w = w := by
  induction w with
  | empty => rfl
  | seed x ih => rw [read,ih]; rfl
  | call x y ih jh => rw [read,ih,jh]; rfl

theorem profile (r : Request) (h : Natural r) {n : Nat}
    (v : {w : Word // w.size ≤ n}) (hv : probe r n = some v) (m : Nat) :
    probe r m = Cap.clip m v.val := by
  have e : Implements v.val.emit r :=
    sound r h (n := n) (Option.map_eq_some_iff.mpr ⟨v,hv,rfl⟩)
  rw [← agrees e,expand,Word.correct,Word.self]

/-- An observer who only tests for overflow cannot distinguish the
identity from the generator, even at a positive bound. -/
def visible {n : Nat} (x : Cap n) := (show Option {w : Word // w.size ≤ n} from x).isSome

private theorem visible_collision : visible (probe (delay 0) 1) = visible (1 : Cap 1) ∧
    probe (delay 0) 1 ≠ (1 : Cap 1) := by decide +kernel

/-- Cells for the point, unary body and binary operation in a full table. -/
theorem table (n : Nat) :
    1 + Fintype.card (Cap n) + Fintype.card (Cap n × Cap n) =
      1 + ((Word.list n).length + 1) + ((Word.list n).length + 1)^2 := by
  rw [Fintype.card_prod, Cap.card, pow_two]

private theorem initial_sizes : (List.range 6).map (fun n => (Word.list n).length + 1) =
    [2,4,10,32,122,516] := by decide +kernel

end BoundedProbe
