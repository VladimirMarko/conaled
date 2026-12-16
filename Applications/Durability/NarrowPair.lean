import Applications.Durability.NarrowSlot

/-! Derive reservations and serialize intent across two private registers. -/
namespace Durability.Narrow

structure Duo (n : Nat) where
  focus : Slot n
  other : Job n
  deriving DecidableEq

namespace Duo
variable {n : Nat}

def swap (s : Duo n) : Duo n := ⟨{s.focus with job := s.other},s.focus.job⟩

theorem swap_swap (s : Duo n) : s.swap.swap = s := rfl

def busy : Job n → Bool
  | .intent .. => true
  | _ => false

def pool (s : Duo n) : Pool n :=
  ⟨s.focus.selected,s.focus.disk,Vector.ofFn fun i =>
    decide (s.focus.job.owner? = some i ∨ s.other.owner? = some i)⟩

def submit (s : Duo n) : Option (Duo n) := do
  if busy s.other || s.other.owner? == some s.focus.selected then none
  else return ⟨← s.focus.submit,s.other⟩

def candidates : (m : Nat) → List (Fin m)
  | 0 => []
  | 1 => [0]
  | 2 => [0,1]
  | _+3 => [0,1,2]

theorem first (x y : Option (Fin n)) :
    (candidates n).find? (fun j => !decide (x = some j ∨ y = some j)) =
    (List.finRange n).find? (fun j => !decide (x = some j ∨ y = some j)) := by
  match n with
  | 0 | 1 | 2 => rfl
  | k+3 =>
    rw [List.finRange_succ,List.finRange_succ,List.finRange_succ]
    have miss : ¬ ((x = some 0 ∨ y = some 0) ∧ (x = some 1 ∨ y = some 1) ∧
        (x = some 2 ∨ y = some 2)) := by
      intro h
      rcases h with ⟨h|h,i|i,j|j⟩ <;> simp_all [Fin.ext_iff,Nat.mod_eq_of_lt (show 2 < k+3 by omega)]
    simp only [candidates,List.map_cons,List.find?_cons,List.find?_nil]
    simp only [show (Fin.succ (0 : Fin (k+2))) = (1 : Fin (k+3)) from rfl,
      show (Fin.succ (Fin.succ (0 : Fin (k+1)))) = (2 : Fin (k+3)) from rfl]
    by_cases a : x = some 0 ∨ y = some 0
    · by_cases b : x = some 1 ∨ y = some 1
      · have c : ¬ (x = some 2 ∨ y = some 2) := fun e => miss ⟨a,b,e⟩
        simp only [a,b,c,decide_true,decide_false,Bool.not_true,Bool.not_false]
      · simp only [a,b,decide_true,decide_false,Bool.not_true,Bool.not_false]
    · simp only [a,decide_false,Bool.not_false]

def restore (s : Duo n) (d : Disk) : Option (Duo n) := do
  if busy s.focus.job || busy s.other then none
  else
    let i ← (candidates n).find? fun j =>
      !decide (s.focus.job.owner? = some j ∨ s.other.owner? = some j)
    return ⟨⟨i,d,s.focus.job⟩,s.other⟩

def applyHere (s : Duo n) : Service.Action → Duo n
  | .hold => s.submit.getD s
  | .rollback d => (s.restore d).getD s
  | a => if busy s.other then s else ⟨s.focus.perform a,s.other⟩

def step (s : Duo n) (c : Bool × Service.Action) :=
  if c.1 then (s.swap.applyHere c.2).swap else s.applyHere c.2

theorem mirror (s : Duo n) (b : Bool) (a : Service.Action) :
    (s.step (b,a)).swap = s.swap.step (!b,a) := by cases b <;> rfl

theorem mirror_history (s : Duo n) (xs : List (Bool × Service.Action)) :
    (xs.foldl step s).swap =
      (xs.map (fun c => (!c.1,c.2))).foldl step s.swap := by
  rw [List.foldl_map]
  exact (List.foldl_hom swap (g₁ := step) (g₂ := fun u c => u.step (!c.1,c.2))
    (fun u c => (mirror u c.1 c.2).symm)).symm

theorem occupied (s : Duo n) (i : Fin n) :
    s.pool.held[i] = true ↔ s.focus.job.owner? = some i ∨ s.other.owner? = some i := by
  simp [pool]

theorem admission (s : Duo n) :
    (∃ u, s.submit = some u) ↔ busy s.other = false ∧ s.focus.job = .idle ∧
      s.other.owner? ≠ some s.focus.selected ∧
      ∃ t, capture ⟨s.focus.selected.val,s.focus.disk⟩ = some t := by
  rcases s with ⟨⟨i,d,j⟩,u⟩
  cases j <;> cases e : capture ⟨i.val,d⟩ <;>
    simp [submit,Slot.submit,e]

theorem projected (s : Duo n) (d : Disk) (a : busy s.focus.job = false)
    (b : busy s.other = false) :
    (s.restore d).map pool = s.pool.restore d := by
  simp only [restore,a,b,Bool.or_false,Bool.false_eq_true,ite_false,first]
  simp [Pool.restore,pool,Option.map]
  generalize List.find? _ _ = k
  cases k <;> rfl

theorem stalled (s : Duo n) (d : Disk) :
    s.restore d = none ↔ busy s.focus.job ∨ busy s.other ∨
      ∀ i, s.focus.job.owner? = some i ∨ s.other.owner? = some i := by
  by_cases a : busy s.focus.job
  · simp [restore,a]
  by_cases b : busy s.other
  · simp [restore,b]
  have e := projected s d (by simpa using a) (by simpa using b)
  have h := Pool.blocked s.pool d
  rw [← e] at h
  simp only [Option.map_eq_none_iff] at h
  rw [h];simp [a,b,pool]

def Fits (i : Fin n) (d : Disk) : Job n → Prop
  | .pending j t => t.owner = j.val ∧ (i = j → capture ⟨i.val,d⟩ = some t)
  | .intent j _ e => i ≠ j → e = d
  | _ => True

structure Safe (s : Duo n) : Prop where
  left : Fits s.focus.selected s.focus.disk s.focus.job
  right : Fits s.focus.selected s.focus.disk s.other
  apart : ∀ i, s.focus.job.owner? = some i → s.other.owner? ≠ some i
  lock : busy s.focus.job → busy s.other = false

variable {s : Duo n}

theorem Safe.swap (h : s.Safe) : s.swap.Safe where
  left := h.right
  right := h.left
  apart := fun i a b => h.apart i b a
  lock := fun a => Bool.eq_false_iff.mpr fun b => by
    have := h.lock b
    change busy s.other = true at a
    simp_all

theorem stale {i j : Fin n} {d : Disk} {t : Ticket} (ht : t.owner = j.val) (neq : i ≠ j) :
    publish full t ⟨i.val,d⟩ .complete = (.stale,d) := by
  have miss : t.expected ≠ some ⟨i.val,d⟩ := by
    unfold Ticket.expected
    generalize recover _ = out
    cases out <;>
      simp [ht,Fin.val_ne_of_ne (Ne.symm neq)]
  simp [publish,full,miss]

theorem Fits.away {i : Fin n} {d : Disk} {j : Job n} (h : Fits i d j)
    (idle : busy j = false) (k : Fin n) (e : Disk)
    (ok : j.owner? ≠ some k) : Fits k e j := by
  cases j <;> simp [Job.owner?,Fits,busy] at *
  exact ⟨h.1, fun eq => False.elim (ok eq.symm)⟩

theorem Safe.submit (h : s.Safe) {u : Duo n} (eq : s.submit = some u) : u.Safe := by
  rcases s with ⟨⟨i,d,j⟩,w⟩
  have a := (admission _).mp ⟨u,eq⟩
  simp only at a
  obtain ⟨e,rfl,free,t,captured⟩ := a
  simp [Duo.submit,Slot.submit,e,free,captured] at eq
  subst u
  exact ⟨⟨(capture_fields captured).1.symm,fun _ => captured⟩,h.right,
    fun k he => by simpa [Job.owner?] using (show w.owner? ≠ some k from
      Option.some.inj he ▸ free),fun _ => e⟩

theorem Safe.restore (h : s.Safe) {u : Duo n} {d : Disk} (eq : s.restore d = some u) :
    u.Safe := by
  have ok := mt (stalled s d).mpr (show s.restore d ≠ none by simp [eq])
  simp only [not_or,Bool.not_eq_true] at ok
  have p := projected s d ok.1 ok.2.1
  rw [eq,Option.map_some] at p
  have cell := (Pool.vacant p.symm).2.2
  have free := mt (occupied s u.focus.selected).mpr (Bool.eq_false_iff.mp cell)
  simp only [not_or] at free
  simp [Duo.restore,ok.1,ok.2.1] at eq
  generalize List.find? _ _ = k at eq
  cases k <;> simp at eq
  subst u
  exact ⟨h.left.away ok.1 _ _ free.1,h.right.away ok.2.1 _ _ free.2,h.apart,h.lock⟩

theorem Safe.update (h : s.Safe) (e : busy s.other = false)
    (a : Service.Action) (no : a ≠ .hold) (skip : ∀ d, a ≠ .rollback d) :
    Safe ⟨s.focus.perform a,s.other⟩ := by
  rcases s with ⟨⟨i,d,j⟩,w⟩
  obtain ⟨l,r,sep,_⟩ := h
  have stable (k : Fin n) (owns : j.owner? = some k) (disk : Disk)
      (ok : i ≠ k → disk = d) : Fits i disk w := by
    by_cases eq : i = k
    · subst k
      exact r.away e _ _ (sep i owns)
    · rw [ok eq];exact r
  refine ⟨?_,?_,?_,fun _ => e⟩
  · cases a <;> try contradiction
    all_goals try exact False.elim (skip _ rfl)
    all_goals cases j <;> first | exact l | trivial | simp [Slot.perform,Fits] at l ⊢
    all_goals intro neq; rw [stale l.1 neq]
  · cases a <;> try contradiction
    all_goals try exact False.elim (skip _ rfl)
    all_goals cases j <;> first | exact r | exact stable _ rfl _ l
  · cases a <;> try contradiction
    all_goals try exact False.elim (skip _ rfl)
    all_goals cases j <;> first | exact sep | simp [Slot.perform,Job.owner?]

theorem Safe.here (h : s.Safe) (a : Service.Action) : (s.applyHere a).Safe := by
  cases a with
  | hold =>
    rw [applyHere]
    cases eq : s.submit with
    | none => exact h
    | some u => exact h.submit eq
  | rollback d =>
    rw [applyHere]
    cases eq : s.restore d with
    | none => exact h
    | some u => exact h.restore eq
  | _ =>
    rw [applyHere] <;> try simp
    split
    · exact h
    · rename_i e
      exact h.update (by simpa using e) _ (by simp) (by simp)

theorem Safe.step (h : s.Safe) (c : Bool × Service.Action) : (s.step c).Safe := by
  rw [Duo.step]
  split
  · exact (h.swap.here c.2).swap
  · exact h.here c.2

theorem Safe.history (h : s.Safe) (cs : List (Bool × Service.Action)) :
    (cs.foldl Duo.step s).Safe := by
  exact List.foldlRecOn (motive := Duo.Safe) cs Duo.step h (fun _ safe c _ => safe.step c)

theorem Safe.decision (h : s.Safe) {i : Fin n} {t : Ticket}
    (pending : s.focus.job = .pending i t) (b : busy s.other = false) :
    let z := s.applyHere .decide
    let u := z.applyHere .restart
    let d := s.focus.disk
    let ok := s.focus.selected = i
    z.focus.poll = none ∧ u.focus.poll = some (if ok then .switched else .stale) ∧
      u.focus.disk = (if ok then ⟨true,d.rev+1,.bytes t.frame⟩ else d) ∧
      u.other = s.other := by
  have l := h.left
  rw [pending] at l
  simp only [Fits] at l
  by_cases e : s.focus.selected = i
  · have c := l.2 e
    have fields := capture_fields c
    dsimp only at fields
    have yes := (full_iff c _).mpr rfl
    simp [applyHere,Slot.poll,Slot.perform,b,pending,e,publish,install,
      show full t ⟨i.val,s.focus.disk⟩ = true by simpa [e] using yes,fields.2.1,fields.2.2]
  · simp [applyHere,Slot.poll,Slot.perform,b,pending,e,stale l.1 e]

theorem locked (h : busy s.other) (a : Service.Action) : s.applyHere a = s := by
  cases a <;> simp [applyHere,submit,restore,h]

theorem Safe.frozen (h : s.Safe) (b : busy s.focus.job)
    (xs : List (Bool × Service.Action)) (keep : (false,.restart) ∉ xs) :
    (xs.foldl Duo.step s).applyHere .restart = s.applyHere .restart := by
  induction xs generalizing s with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons,not_or] at keep
    have same : busy (s.step c).focus.job ∧
        (s.step c).applyHere .restart = s.applyHere .restart := by
      rcases c with ⟨_|_,a⟩
      · have e := h.lock b
        rcases s with ⟨⟨i,d,j⟩,w⟩
        change busy w = false at e
        unfold busy at e
        cases j <;> simp [busy] at b
        cases a <;> simp [Duo.step,applyHere,Duo.submit,Duo.restore,Slot.submit,Slot.perform,busy,e] at keep ⊢
      · simp [Duo.step,locked (s := s.swap) b,swap_swap,b]
    exact (ih (h.step c) same.1 keep.2).trans same.2

theorem other_same (s : Duo n) (a : Service.Action) : (s.applyHere a).other = s.other := by
  cases a <;> simp [applyHere,submit,restore] <;> split_ifs <;> try rfl
  all_goals try cases s.focus.submit <;> rfl
  all_goals generalize List.find? _ _ = k; cases k <;> rfl

theorem receipt {i : Fin n} {a : Answer} (r : s.focus.job = .ready i a)
    (xs : List (Bool × Service.Action)) (save : (false,.clear) ∉ xs) :
    (xs.foldl step s).focus.job = .ready i a := by
  induction xs generalizing s with
  | nil => exact r
  | cons c xs ih =>
    simp only [List.mem_cons,not_or] at save
    apply ih _ save.2
    rcases c with ⟨_|_,b⟩
    · cases b <;> simp [step,applyHere,submit,restore,Slot.submit,Slot.perform,r] at save ⊢
      all_goals split_ifs <;> try simp [r]
      all_goals generalize List.find? _ _ = k; cases k <;> first | rfl | exact r
    · simpa [step,swap] using (other_same s.swap b).trans r

theorem Safe.release (h : s.Safe) {i : Fin n} {a : Answer}
    (r : s.focus.job = .ready i a) (e : busy s.other = false) (d : Disk) :
    let z := s.applyHere .clear
    z.focus.job = .idle ∧ z.other = s.other ∧ z.pool.held[i] = false ∧ z.restore d ≠ none := by
  have ne := h.apart i (by simp [r,Job.owner?])
  intro z
  have eq : z.focus.job = .idle := by simp [z,applyHere,e,Slot.perform,r]
  have same : z.other = s.other := other_same s _
  refine ⟨eq,same,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro k
    rcases (occupied z i).mp k with q|q
    · simp [eq,Job.owner?] at q
    · exact ne (same ▸ q)
  rw [Ne,stalled]
  simp only [eq,same,e]
  simpa [busy,Job.owner?] using (show ∃ j, s.other.owner? ≠ some j from ⟨i,ne⟩)

end Duo
end Durability.Narrow
