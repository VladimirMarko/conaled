import Examples.SparseTransitions

/-! A strictly increasing list contains exactly the pair coordinates that
toggle. Action on all incoming states determines the representation. -/
namespace Examples.OddTransitions
open Incremental.Ordered Sequences.OrderedSummary Examples.TransitionCodes Examples.OrderedRecognition Letter

variable {r : Nat} [NeZero r]
abbrev Strict (x : List (Fin r)) := x.Pairwise (· < ·)

def wrap (a i : Fin r) := decide (r ≤ a.val + i.val)

def translate (a : Fin r) (xs : List (Fin r)) :=
  (xs.filter (wrap a) ++ xs.filter (fun i => !(wrap a i))).map (a+·)

omit [NeZero r] in
theorem rotated (a : Fin r) {xs : List (Fin r)} (h : Strict xs) :
    Strict (translate a xs) := by
  unfold Strict translate
  rw [List.pairwise_map,List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · apply List.Pairwise.imp_of_mem _ (h.filter (wrap a))
    intro i j hi hj ij
    simp [wrap] at hi hj
    simp only [Fin.lt_def,Fin.val_add_eq_ite,ite_true,hi.2,hj.2]
    omega
  · apply List.Pairwise.imp_of_mem _ (h.filter _)
    intro i j hi hj ij
    simp [wrap] at hi hj
    simp only [Fin.lt_def,Fin.val_add_eq_ite,ite_false,not_le.mpr hi.2,not_le.mpr hj.2]
    omega
  · intro i hi j hj
    simp [wrap] at hi hj
    simp only [Fin.lt_def,Fin.val_add_eq_ite,ite_true,ite_false,hi.2,not_le.mpr hj.2]
    omega

theorem mem_translate (a k : Fin r) (xs : List (Fin r)) :
    k ∈ translate a xs ↔ k-a ∈ xs := by
  rw [translate,List.mem_map]
  constructor
  · rintro ⟨j,h,rfl⟩
    rw [add_sub_cancel_left]
    rcases List.mem_append.mp h with h|h <;> exact (List.mem_filter.mp h).1
  · intro h
    refine ⟨k-a,?_,add_sub_cancel _ _⟩
    cases e : wrap a (k-a) <;> simp [e,h]

def cancel : List (Fin r) → List (Fin r) → List (Fin r)
  | [],ys => ys
  | xs,[] => xs
  | x::xs,y::ys =>
    if x < y then x::cancel xs (y::ys)
    else if y < x then y::cancel (x::xs) ys
    else cancel xs ys
termination_by xs ys => xs.length + ys.length

omit [NeZero r] in
private theorem above {x y : Fin r} {ys : List (Fin r)}
    (h : Strict (y::ys)) (e : x < y) : ∀ z ∈ y::ys, x < z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact e
  · exact lt_trans e ((List.pairwise_cons.mp h).1 _ hz)

omit [NeZero r] in
theorem mem_cancel (k : Fin r) {xs ys : List (Fin r)} (hx : Strict xs) (hy : Strict ys) :
    k ∈ cancel xs ys ↔ ¬ (k ∈ xs ↔ k ∈ ys) := by
  induction xs, ys using cancel.induct with
  | case1 => simp [cancel]
  | case2 xs h => cases xs <;> simp [cancel]; tauto
  | case3 x xs y ys lt ih =>
    rw [cancel,ite_eq_left lt,List.mem_cons,ih (List.pairwise_cons.mp hx).2 hy]
    have h := above hy lt
    by_cases e : k = x
    · subst k
      have : x ∉ y::ys := fun m => lt_irrefl _ (h x m)
      simp [this]
    · simp only [List.mem_cons,e,false_or]
  | case4 x xs y ys ne lt ih =>
    rw [cancel,ite_eq_right ne,ite_eq_left lt,List.mem_cons,ih hx (List.pairwise_cons.mp hy).2]
    by_cases e : k = y
    · subst k
      have : y ∉ x::xs := fun m => lt_irrefl _ (above hx lt y m)
      simp [this]
    · simp only [List.mem_cons,e,false_or]
  | case5 x xs y ys e f ih =>
    rw [cancel,ite_eq_right e,ite_eq_right f,ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2]
    have : x = y := le_antisymm (le_of_not_gt f) (le_of_not_gt e)
    subst y
    by_cases a : k = x
    · subst k
      have i : x ∉ xs := fun m => lt_irrefl _ ((List.pairwise_cons.mp hx).1 _ m)
      have j : x ∉ ys := fun m => lt_irrefl _ ((List.pairwise_cons.mp hy).1 _ m)
      simp [i,j]
    · simp [a]

omit [NeZero r] in
theorem strict_cancel {xs ys : List (Fin r)} (hx : Strict xs) (hy : Strict ys) :
    Strict (cancel xs ys) := by
  induction xs, ys using cancel.induct with
  | case1 => rwa [cancel]
  | case2 xs h => cases xs <;> rwa [cancel]
  | case3 x xs y ys lt ih =>
    rw [cancel,ite_eq_left lt]
    obtain ⟨lo,t⟩ := List.pairwise_cons.mp hx
    refine List.pairwise_cons.mpr ⟨fun z h => ?_,ih t hy⟩
    by_cases g : z ∈ xs
    · exact lo z g
    · exact above hy lt z (by simpa only [g,false_iff,not_not] using (mem_cancel z t hy).mp h)
  | case4 x xs y ys ne lt ih =>
    rw [cancel,ite_eq_right ne,ite_eq_left lt]
    obtain ⟨lo,t⟩ := List.pairwise_cons.mp hy
    refine List.pairwise_cons.mpr ⟨fun z h => ?_,ih hx t⟩
    by_cases g : z ∈ ys
    · exact lo z g
    · exact above hx lt z (by simpa only [g,iff_false,not_not] using (mem_cancel z hx t).mp h)
  | case5 x xs y ys e f ih =>
    rw [cancel,ite_eq_right e,ite_eq_right f]
    exact ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2

structure OddMask (r : Nat) where
  move : Fin r
  flips : List (Fin r)
  strict : Strict flips

def join (x y : OddMask r) : OddMask r :=
  ⟨x.move+y.move,cancel x.flips (translate x.move y.flips),
   strict_cancel x.strict (rotated _ y.strict)⟩

def run (x : OddMask r) (s : Fin r × Fin 2) : Fin r × Fin 2 :=
  (s.1-x.move, if s.1 ∈ x.flips then s.2+1 else s.2)

theorem run_join (x y : OddMask r) (s : Fin r × Fin 2) :
    run (join x y) s = run y (run x s) := by
  simp only [run,join,mem_cancel _ x.strict (rotated _ y.strict),mem_translate,sub_add_eq_sub_sub]
  split_ifs <;> grind

theorem faithful {x y : OddMask r} (h : ∀ s, run x s = run y s) : x = y := by
  have hm : x.move = y.move := by
    simpa [run] using congrArg Prod.fst (h (0,0))
  have hf := x.strict.eq_of_mem_iff y.strict (by
    intro k
    have u := congrArg Prod.snd (h (k,0))
    simp only [run] at u
    split_ifs at u <;> first | contradiction | solve_by_elim | grind)
  cases x;cases y;congr

def unitMask : OddMask r := ⟨0,[],.nil⟩

theorem run_unit (s : Fin r × Fin 2) : run unitMask s = s := by
  simp [unitMask,run]

instance : Monoid (OddMask r) where
  mul := join
  one := unitMask
  one_mul x := faithful (fun s => by change run (join unitMask x) s = _; rw [run_join, run_unit])
  mul_one x := faithful (fun s => by change run (join x unitMask) s = _; rw [run_join, run_unit])
  mul_assoc x y z := faithful (fun s => by
    change run (join (join x y) z) s = run (join x (join y z)) s
    simp only [run_join])

def emit : Letter → OddMask r
  | keep => 1
  | reset => ⟨1,[],.nil⟩
  | advance => ⟨0,[0],by simp [Strict]⟩

def applyMask (a : OddMask r) (s : Fin (r*2)) :=
  finProdFinEquiv (run a (finProdFinEquiv.symm s))

theorem step (a : Letter) (s : Fin (r*2)) :
    applyMask (emit a) s = (lamps r).next s a := by
  rw [← SparseTransitions.step]
  unfold applyMask SparseTransitions.applyEvents
  cases a <;> simp [SparseTransitions.events,emit,
    show (1 : OddMask r) = unitMask from rfl,unitMask,SparseTransitions.read,
    show (1 : SparseTransitions.Events r) = ⟨0,[]⟩ from rfl,
    SparseTransitions.applyAt,run]

theorem read_empty (s : Fin (r*2)) : applyMask 1 s = s := by
  change finProdFinEquiv (run unitMask _) = _
  rw [run_unit,Equiv.apply_symm_apply]

theorem sequence (x y : OddMask r) (s : Fin (r*2)) :
    applyMask (x*y) s = applyMask y (applyMask x s) := by
  change applyMask (join x y) s = _
  simp [applyMask,run_join]

theorem exact_action {x y : OddMask r} :
    x = y ↔ ∀ s, applyMask x s = applyMask y s := by
  refine ⟨by rintro rfl s; rfl,fun h => faithful (fun s => ?_)⟩
  simpa [applyMask] using h (finProdFinEquiv s)

theorem recognition (s : Fin (r*2)) (w : List Letter) (es : List (Nat × Letter)) :
    let op := observe emit (fun a => (lamps r).nullable (applyMask a s))
    op.observe (op.replay (op.init w) es) = (lamps r).run s (es.foldl (substitutions Letter).update w) :=
  direct_recognition (lamps r) emit applyMask read_empty sequence step s w es

theorem full_history (s : Fin (r*2)) (w : List Letter) (es : List (Nat × Letter)) :
    let op := observe emit (fun a => applyMask a s)
    op.observe (op.replay (op.init w) es) =
      (transition (lamps r) (es.foldl (substitutions Letter).update w)).get s := by
  refine (history emit (fun a => applyMask a s) w es).trans ?_
  exact direct_transition _ emit applyMask read_empty sequence step s _

theorem switch {w : List Letter} {t : Segment Letter (OddMask r)}
    (h : Segment.Represents emit t w) (s : Fin (r*2)) :
    applyMask t.effect s =
      DirectTransitions.applyLamp (Segment.prepare DirectTransitions.lamp w).effect s := by
  rw [h.effect_eq,direct_transition _ emit applyMask read_empty sequence step s]
  symm
  rw [(Segment.prepare_spec DirectTransitions.lamp w).1.effect_eq,← SparseTransitions.same_state]
  exact direct_transition _ SparseTransitions.events SparseTransitions.applyEvents
    (fun i => by
      unfold SparseTransitions.applyEvents
      rw [SparseTransitions.read_one,Equiv.apply_symm_apply])
    (fun x y i => by simp [SparseTransitions.applyEvents,SparseTransitions.sequential])
    SparseTransitions.step s w

end Examples.OddTransitions
