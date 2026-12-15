import Residual
import Invisible
import Pulse
import Mathlib.Data.Fintype.Fin

namespace PolicySearch
open PrefixTrial LanguageWitnesses

def zeros : Monitor Bool Bool :=
  ⟨⟨id,fun q b => q && !b⟩,true⟩

theorem valid (w : Bits) : zeros.answer w = true ↔ true ∉ w := by
  induction w using List.reverseRecOn with
  | nil => simp [Monitor.answer,zeros]
  | append_singleton w b ih =>
    unfold Monitor.answer zeros at *
    cases b <;> simp_all

private theorem cover (w : Bits) (h : true ∉ w) : Nonempty (LanguageWitnesses.Star T w) := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons b w ih =>
    obtain ⟨ps,hps⟩ := ih (fun e => h (List.mem_cons_of_mem _ e))
    cases b
    · exact ⟨⟨[false],Sum.inr ⟨rfl⟩⟩ :: ps,congrArg (List.cons false) hps⟩
    · exact False.elim (h List.mem_cons_self)

theorem recognizes (w : Bits) : zeros.answer w = true ↔ Nonempty (U w) := by
  rw [valid]
  constructor
  · intro ok
    exact ⟨w,[],List.append_nil _,(cover w ok).some,Sum.inl ⟨rfl⟩⟩
  · exact fun ⟨p⟩ => PulseReference.only_zero p

def pulse : Monitor Bool (Fin 3) := ⟨⟨Pulse.choose,Pulse.move⟩,Pulse.start⟩

def sticky : Monitor Bool (Fin 3) :=
  ⟨⟨Pulse.choose,fun q b => if b then q else Pulse.move q false⟩,0⟩

theorem hidden : agree zeros pulse sticky = true := by
  rw [agree_iff]
  intro w ok
  have same (u : Bits) (h : true ∉ u) (q : Fin 3) :
      u.foldl pulse.next q = u.foldl sticky.next q := by
    induction u generalizing q with
    | nil => rfl
    | cons b u ih =>
      cases b
      · exact ih (fun e => h (List.mem_cons_of_mem _ e)) (Pulse.move q false)
      · exact False.elim (h List.mem_cons_self)
  exact congrArg Pulse.choose (same w ((valid w).mp ok) 0)

theorem same_residual (n : Nat) (u : Bits) :
    (pulse.tag (parsed n)).continueWith u = (sticky.tag (parsed n)).continueWith u :=
  (residual_iff zeros pulse sticky recognizes parsed).mp hidden n u

def anywhere : Monitor Bool Unit := ⟨⟨fun _ => true,fun _ _ => ()⟩,()⟩

private theorem differs : agree anywhere pulse sticky = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  exact absurd ((agree_iff _ _ _).mp e [false,true] rfl) (by decide)

#eval agree zeros pulse sticky
#eval agree anywhere pulse sticky

end PolicySearch
