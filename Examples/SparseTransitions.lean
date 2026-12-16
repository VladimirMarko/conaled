import Examples.DirectTransitions

/-! A toggle records its incoming pair coordinate. Occurrences at the
same coordinate cancel in pairs when observed and remain in the list. -/
namespace Examples.SparseTransitions
open Incremental.Ordered Sequences.OrderedSummary Examples.TransitionCodes Examples.OrderedRecognition Letter

structure Events (r : Nat) where
  move : Fin r
  flips : List (Fin r)

variable {r : Nat} [NeZero r]

def Events.combine (a b : Events r) : Events r :=
  ⟨a.move+b.move,a.flips ++ b.flips.map (a.move+·)⟩

instance : Monoid (Events r) where
  one := ⟨0,[]⟩
  mul := Events.combine
  one_mul a := by change Events.combine ⟨0,[]⟩ a = a; simp [Events.combine]
  mul_one a := by change Events.combine a ⟨0,[]⟩ = a; simp [Events.combine]
  mul_assoc a b c := by
    change (a.combine b).combine c = a.combine (b.combine c)
    simp [Events.combine,List.map_append,Function.comp_def,add_assoc]

def applyAt (i : Fin r) (b : Fin 2) : List (Fin r) → Fin 2
  | [] => b
  | j::js => applyAt i (if i = j then b+1 else b) js

theorem shifted (i a : Fin r) (b : Fin 2) (xs : List (Fin r)) :
    applyAt i b (xs.map (a+·)) = applyAt (i-a) b xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,applyAt,applyAt,ih]
    simp only [sub_eq_iff_eq_add']

omit [NeZero r] in
theorem applyAt_append (i : Fin r) (b : Fin 2) (xs ys : List (Fin r)) :
    applyAt i b (xs ++ ys) = applyAt i (applyAt i b xs) ys := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,applyAt,applyAt,ih]

def read (a : Events r) (s : Fin r × Fin 2) :=
  (s.1-a.move,applyAt s.1 s.2 a.flips)

theorem sequential (a b : Events r) (s : Fin r × Fin 2) :
    read (a*b) s = read b (read a s) := by
  change read (a.combine b) s = _
  simp [read,Events.combine, applyAt_append, shifted, sub_add_eq_sub_sub]

def events : Letter → Events r
  | keep => 1
  | advance => ⟨0,[0]⟩
  | reset => ⟨1,[]⟩

def applyEvents (a : Events r) (s : Fin (r*2)) :=
  finProdFinEquiv (read a (finProdFinEquiv.symm s))

theorem read_one (s : Fin r × Fin 2) : read 1 s = s := by
  change read ⟨0,[]⟩ s = _
  simp [read,applyAt]

theorem step (a : Letter) (s : Fin (r*2)) :
    applyEvents (events a) s = (lamps r).next s a := by
  change finProdFinEquiv (read (events a) (s.divNat,s.modNat)) = _
  cases a with
  | keep =>
    rw [events,read_one]
    exact finProdFinEquiv.apply_symm_apply s
  | reset => simp [events,read,applyAt,lamps]
  | advance =>
    simp [events,read,applyAt,lamps]
    split
    · rename_i h;rw [h]
    · exact finProdFinEquiv.apply_symm_apply s

theorem events_history (s : Fin (r*2)) (w : List Letter) (ps : List (Nat × Letter)) :
    let op := observe events (fun a => (lamps r).nullable (applyEvents a s))
    op.observe (op.replay (op.init w) ps) = (lamps r).run s (ps.foldl (substitutions Letter).update w) := by
  apply direct_recognition (lamps r) events applyEvents _ _ step
  · intro i
    unfold applyEvents
    rw [read_one,Equiv.apply_symm_apply]
  · intro x y i
    simp [applyEvents,sequential]

abbrev Tree (r : Nat) := Segment Letter (Events r)
def cells (t : Tree r) := t.effect.flips.length

def retained : Tree r → Nat
  | .node _ z l u => z.flips.length + retained l + retained u
  | .leaf _ z => z.flips.length
  | .empty => 0

theorem cells_join (l u : Tree r) : cells (l.join u) = cells l + cells u := by
  change (l.effect.flips ++ u.effect.flips.map (l.effect.move+·)).length = _
  simp [cells]

theorem storage {t : Tree r} {xs : List Letter} (h : Segment.Represents events t xs) :
    retained t ≤ cells t * t.height := by
  induction h with
  | empty => exact Nat.zero_le _
  | leaf a => simp [retained,cells,Segment.effect,Segment.height]
  | @join l u xs ys _ _ ih il =>
    change cells (l.join u) + retained l + retained u ≤
      cells (l.join u) * (max l.height u.height + 1)
    rw [cells_join,Nat.mul_succ,add_mul]
    have a := ih.trans (Nat.mul_le_mul_left _ (le_max_left l.height u.height))
    have b := il.trans (Nat.mul_le_mul_left _ (le_max_right l.height u.height))
    omega

theorem cell_count {t : Tree r} {xs : List Letter} (h : Segment.Represents events t xs) :
    cells t = xs.countP (· == advance) := by
  induction h with
  | empty => rfl
  | leaf a => cases a <;> rfl
  | join _ _ ih il => rw [cells_join,ih,il,List.countP_append]

theorem same_state (s : Fin (r*2)) (w : List Letter) :
    applyEvents (summary events w) s =
      DirectTransitions.applyLamp (summary DirectTransitions.lamp w) s := by
  have a := direct_transition (lamps r) events applyEvents
    (fun i => by unfold applyEvents;rw [read_one,Equiv.apply_symm_apply])
    (fun x y i => by simp [applyEvents,sequential]) step s w
  rw [a]
  symm
  apply direct_transition (lamps r) DirectTransitions.lamp DirectTransitions.applyLamp _ _
    DirectTransitions.step
  · intro i
    unfold DirectTransitions.applyLamp
    rw [DirectTransitions.read_one,Equiv.apply_symm_apply]
  · intro x y i
    change DirectTransitions.applyLamp (x.thenDo y) i = _
    simp [DirectTransitions.applyLamp, DirectTransitions.sequential]

theorem switch {w : List Letter} {t : Tree r}
    (h : Segment.Represents events t w) (s : Fin (r*2)) :
    applyEvents t.effect s =
      DirectTransitions.applyLamp (Segment.prepare DirectTransitions.lamp w).effect s := by
  rw [h.effect_eq,(Segment.prepare_spec DirectTransitions.lamp w).1.effect_eq,same_state]

end Examples.SparseTransitions
