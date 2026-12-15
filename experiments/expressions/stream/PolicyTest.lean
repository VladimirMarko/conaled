import Marked

namespace LanguageWitnesses
open IndexedCompositional
universe u v z
variable {α : Type u} {M : Type v} {N : Type z}

theorem choose_eq {A : Type u} (d : Decision A) (x y : Bool) :
    choose x d = choose y d ↔ (d.test = true → x = y) := by
  cases d <;> cases x <;> cases y <;> simp [choose, Decision.test]

/-- Two memory implementations may disagree on every rejecting input.
At a fixed budget only the tags at successful leaves and prefixes matter. -/
theorem marked_eq {P : Language α} {n} (t : WitnessTrie P n)
    (pick : M → Bool) (step : M → α → M) (m : M)
    (other : N → Bool) (next : N → α → N) (s : N) :
    machine (mark pick step) _ (.mk m t) = machine (mark other next) _ (.mk s t) ↔
      ∀ (w : List α) (h : w.length ≤ n), (t.lookup w h).test = true →
        pick (w.foldl step m) = other (w.foldl next s) := by
  have point (w : List α) (h : w.length ≤ n) :
      (machine (mark pick step) _ (.mk m t)).lookup w h =
        (machine (mark other next) _ (.mk s t)).lookup w h ↔
        ((t.lookup w h).test = true → pick (w.foldl step m) = other (w.foldl next s)) := by
    rw [machine_lookup, machine_lookup, read_mark, read_mark, choose_eq]
  exact ⟨fun e w h => (point w h).mp (congrArg (fun u => u.lookup w h) e),
    fun e => WitnessTrie.ext_lookup _ _ fun w h => (point w h).mpr (e w h)⟩

end LanguageWitnesses

namespace PrefixTrial
open LanguageWitnesses LanguageWitnesses.IndexedCompositional

private def exampleTree : WitnessTrie (atom false) 1 :=
  WitnessTrie.unfold (.atom false) 1

/-- The memory can differ initially and after a rejected letter, provided
both policies agree on the sole accepted word. -/
private theorem ignored :
    machine (mark id (fun _ b => b)) _ (.mk true exampleTree) =
      machine (mark (fun _ : Unit => false) (fun m _ => m)) _ (.mk () exampleTree) := by
  rw [marked_eq]
  rintro (_|⟨b,_|⟨x,xs⟩⟩) h ok
  · contradiction
  · cases b
    · rfl
    · contradiction
  · simp at h

private theorem visible :
    machine (mark id (fun _ b => !b)) _ (.mk true exampleTree) ≠
      machine (mark (fun _ : Unit => false) (fun m _ => m)) _ (.mk () exampleTree) := by
  intro eq
  have bad := (marked_eq _ _ _ _ _ _ _).mp eq [false] (by decide) rfl
  contradiction

end PrefixTrial
