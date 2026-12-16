import Quotient
import Labels
import Residual

namespace PolicySearch

theorem pulse_size : minimumSize zeros pulse = 3 := by
  obtain ⟨q,h⟩ := attained zeros pulse
  exact Nat.le_antisymm (by simpa using least_le zeros pulse pulse (fun _ _ => rfl))
    (by simpa using minimum q h)

namespace Gaps

theorem cycle_size : minimumSize grammar tag = 3 := by
  obtain ⟨q,h⟩ := attained grammar tag
  exact Nat.le_antisymm (by simpa using least_le grammar tag cycle valid)
    (by simpa using lower_bound q h)

theorem pair : Clash [] [(),()] := ⟨[(),()],rfl,rfl,by decide⟩

def wider := counter 0 fun _ => true

theorem invalid : ¬ Covers wider tag cycle := fun h =>
  (by decide : tag.answer [()] ≠ cycle.answer [()]) (h [()] rfl)

theorem wider_size : minimumSize wider tag = 5 := by
  obtain ⟨q,h⟩ := attained wider tag
  apply Nat.le_antisymm (by simpa using least_le wider tag tag (fun _ _ => rfl))
  have test : ∀ i j : Fin 5, i ≠ j →
      ∃ k : Fin 5, tag.answer (List.replicate i.val () ++ List.replicate k.val ()) ≠
        tag.answer (List.replicate j.val () ++ List.replicate k.val ()) := by decide +kernel
  have bound := lower wider tag q (fun i : Fin 5 => List.replicate i.val ())
    (fun i j neq => by
      obtain ⟨k,hk⟩ := test i j neq
      exact ⟨_,rfl,rfl,hk⟩) h
  simpa using bound

open LanguageWitnesses

theorem exact_queries {P : LanguageWitnesses.Language Unit}
    (recognition : ∀ w, grammar.answer w = true ↔ Nonempty (P w))
    (t : ∀ n, WitnessTrie P n) :
    (∀ n, tag.tag (t n) = cycle.tag (t n)) ∧
      ∀ n u, (tag.tag (t n)).continueWith u = (cycle.tag (t n)).continueWith u :=
  ⟨(exact_iff grammar tag cycle recognition t).mp ((agree_iff ..).mpr valid),
    (residual_iff grammar tag cycle recognition t).mp ((agree_iff ..).mpr valid)⟩

end Gaps
end PolicySearch
