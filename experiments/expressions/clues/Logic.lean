import Prefix

namespace Cut
open FreeMagma Identities

def Eventual : Prop := ∀ p q : Problem, ¬ Valid p q →
  ∃ n h, search (word p) (word q) n = .witness h

theorem eventual_iff : Eventual ↔ MarkovBits := by
  rw [← findColumn_iff]
  constructor
  · intro ev p q bad
    obtain ⟨n,h,ok⟩ := ev p q bad
    unfold search start at ok
    split at ok
    · simp only [advance] at ok
      split at ok
      · contradiction
      next i e => exact ⟨i,of_decide_eq_true (found e).2.2.1⟩
    next ne => exact ⟨0,fun e => ne (by simpa using congrArg List.length e)⟩
  · intro col p q bad
    obtain ⟨i,hi⟩ := col p q bad
    obtain ⟨h,hf,_⟩ := (beginSearch p q).eventual i (i+1) hi (by omega)
    exact ⟨_,h,((beginSearch p q).more (i+1)).exact_answer.symm.trans hf⟩

/-- Every finite adaptive Boolean test. Branches may ask unrelated columns. -/
inductive Probe where
  | ret (b : Bool)
  | ask (i : Nat) (zero one : Probe)

def Probe.run : Probe → Stream → Bool
  | .ret b, _ => b
  | .ask i l r, x => if x i then r.run x else l.run x

def Probe.bound : Probe → Nat
  | .ret _ => 0
  | .ask i l r => max (i+1) (max l.bound r.bound)

theorem Probe.limited (a : Probe) : Limited a.bound a.run := by
  intro x y
  induction a with
  | ret => exact fun _ => rfl
  | ask i l r hl hr =>
    intro e
    simp only [bound] at e
    exact by rw [run,run,e i (by omega),hl (fun j hj => e j (by omega)),hr (fun j hj => e j (by omega))]

def FindProbe : Prop := ∀ p q : Problem, ¬ Valid p q →
  ∃ a : Probe, (word p).map a.run ≠ (word q).map a.run

theorem probe_iff : FindProbe ↔ MarkovBits := by
  constructor
  · intro f
    apply eventual_iff.mp
    intro p q h
    obtain ⟨a,ne⟩ := f p q h
    cases eq : search (word p) (word q) a.bound with
    | witness k => exact ⟨_,k,eq⟩
    | unknown => exact (ne (clear_iff.mp (unknown_iff.mp eq).2 _ a.limited)).elim
  · intro mp p q h
    obtain ⟨i,ne⟩ := findColumn_iff.mpr mp p q h
    let a := Probe.ask i (.ret false) (.ret true)
    have eq : a.run = readBit i := by funext x; simp [a,Probe.run,readBit]
    exact ⟨a,by rw [eq];exact ne⟩

#print axioms eventual_iff
#print axioms probe_iff
#print axioms Session.eventual

end Cut
