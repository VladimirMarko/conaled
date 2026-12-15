import Monitor
import Resume

namespace PolicySearch
open LanguageWitnesses IndexedCompositional

variable {I X Y Z : Type} {P : LanguageWitnesses.Language I}
    (a : Monitor I X) (b : Monitor I Y) (c : Monitor I Z)

def Monitor.tag {n : Nat} (t : WitnessTrie P n) : WitnessTrie (Amb P) n :=
  machine (mark a.nullable a.next) _ (.mk a.start t)

variable [Fintype I] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  (recognizes : ∀ w, a.answer w = true ↔ Nonempty (P w))

include recognizes

theorem exact_iff (t : ∀ n, WitnessTrie P n) :
    agree a b c = true ↔ ∀ n, b.tag (t n) = c.tag (t n) := by
  rw [agree_iff]
  have e (n : Nat) := marked_eq (t n) b.nullable b.next b.start c.nullable c.next c.start
  constructor
  · exact fun h n => (e n).mpr (fun w _ hw => h w ((recognizes w).mpr ((Decision.test_correct _).mp hw)))
  · exact fun h w hw => (e w.length).mp (h _) w le_rfl ((Decision.test_correct _).mpr ((recognizes w).mp hw))

theorem residual_iff (t : ∀ n, WitnessTrie P n) :
    agree a b c = true ↔ ∀ n u,
      (b.tag (t n)).continueWith u = (c.tag (t n)).continueWith u := by
  rw [exact_iff a b c recognizes t]
  constructor
  · intro h n u; rw [h]
  · intro h n
    have e := h n []
    rw [WitnessTrie.resume_exact _ [] (Nat.zero_le n),
      WitnessTrie.resume_exact _ [] (Nat.zero_le n)] at e
    exact WitnessTrie.ext_lookup _ _ (fun w hw => congrFun (congrFun (Option.some.inj e) w) hw)

omit [Fintype I] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem separates (w : List I) (h : a.answer w = true ∧ b.answer w ≠ c.answer w)
    {n : Nat} (t : WitnessTrie P n) (len : w.length ≤ n) :
    (b.tag t).lookup w len ≠ (c.tag t).lookup w len := by
  intro same
  have left := machine_lookup (mark b.nullable b.next) (.mk b.start t) w len
  have right := machine_lookup (mark c.nullable c.next) (.mk c.start t) w len
  have e := left.symm.trans (same.trans right)
  rw [read_mark,read_mark,choose_eq] at e
  exact h.2 (e ((Decision.test_correct _).mpr ((recognizes w).mp h.1)))

end PolicySearch
