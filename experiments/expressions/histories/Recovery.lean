import Correspondence

/-! A closed representative exists. The original source need not be unique. -/
namespace Histories
open Branches AuthorText SquareKit.Author

def Reifiable (p : Experiment) : Prop :=
  ∀ n, ∃ c : P n, ∀ v, encode c v = p

theorem reifiable (p : Experiment) (g : Generated p) : Reifiable p := by
  apply g Reifiable
  · exact fun x _ => ⟨.pure x,fun _ => rfl⟩
  · exact fun x _ => ⟨.seq (.emit false) (.pure x),fun _ => rfl⟩
  · exact fun x _ => ⟨.seq (.emit true) (.pure x),fun _ => rfl⟩
  · exact fun _ => ⟨.fail,fun _ => rfl⟩
  · intro a b ha hb n
    obtain ⟨x,hx⟩ := ha n
    obtain ⟨y,hy⟩ := hb n
    exact ⟨.alt x y,fun v => by rw [encode, hx, hy]⟩
  · intro a f ha hf n
    obtain ⟨x,hx⟩ := ha n
    obtain ⟨y,hy⟩ := hf false (n+1)
    obtain ⟨z,hz⟩ := hf true (n+1)
    refine ⟨.seq x (.branch 0 y z),?_⟩
    intro v
    have h : (fun b => encode (.branch 0 y z) (extend v b)) = f := by
      funext b
      cases b
      · exact hy (extend v false)
      · exact hz (extend v true)
    rw [encode, hx, h]

theorem generated_iff (p : Experiment) : Generated p ↔ ∃ c : P 0, encode c Fin.elim0 = p := by
  constructor
  · intro g
    obtain ⟨c,h⟩ := reifiable p g 0
    exact ⟨c,h _⟩
  · rintro ⟨c,rfl⟩
    exact generated c _

theorem different_sources : ∃ p q : P 1, p ≠ q ∧ ∀ v, encode p v = encode q v := by
  refine ⟨.read 0,.branch 0 (.pure false) (.pure true),by simp,?_⟩
  intro v
  simp only [encode]
  cases v 0 <;> rfl

/-- One collection suffices to change both event handlers and the observer. -/
theorem replay (p : Experiment) (g : Generated p) (s t : Word → Word)
    (k : Observer) (w : Word) (ys : Runs) :
    p s t k w ys = fold (prefixed s t k w) (raw p) ys := by
  obtain ⟨c,h⟩ := (generated_iff p).mp g
  rw [← h, run_raw]
  exact meaning c _ s t k w ys

theorem eq_iff (p q : Experiment) (hp : Generated p) (hq : Generated q) :
    p = q ↔ raw p = raw q := by
  refine ⟨congrArg raw, fun h => ?_⟩
  funext s t k w ys
  rw [replay p hp s t k w ys, replay q hq s t k w ys, h]

end Histories
