import Applications.Incremental.Matching.History

/-! A common row invariant lets us scan or repair after grouping and checking.
The selector may change between commands, including after rejection. -/
namespace Incremental.Matching
open Dijkstra.Store
variable {S : Type} {r : Rule S} {b : Body} {n : Nat}

/-- Reconstruct one row payload, then read a contribution from a canonical row. -/
structure Scan (S : Type) where
  save : Counts → S
  read : Counts × S → ℤ

structure Agrees (b : Body) (r : Rule S) (a : Scan S) : Prop where
  restore : ∀ x, a.save x = (r.start x).1
  read : ∀ x, a.read (x,a.save x) = denote b x

variable {a : Scan S} {x : Input n}

def install (a : Scan S) (rows : Store n (Counts × S)) (u : Fin n × Counts) :=
  let x := (lookup rows u.1).1 + u.2
  write rows u.1 (x,a.save x)

def Canonical (a : Scan S) (x : Input n) (v : Store n (Counts × S)) :=
  ∀ i, lookup v i = (x i,a.save (x i))

theorem install_spec (v : Store n (Counts × S)) (q : Batch n) (h : Canonical a x v) :
    Canonical a (adjust x q) (q.foldl (install a) v) := by
  induction q generalizing x v with
  | nil => exact h
  | cons u q ih =>
    apply ih (x := increment x u)
    intro i
    unfold Canonical at h
    by_cases e : i = u.1 <;> simp [install,lookup_write,h,increment,e,eq_comm]

def scan (a : Scan S) (t : Index S n) (q : Batch n) : Index S n :=
  let v := q.foldl (install a) t.rows
  ⟨v,v.foldl (fun z p => z + a.read p) 0⟩

theorem scan_valid (ha : Agrees b r a) {t : Index S n} (h : Valid b r x t) (q : Batch n) :
    Valid b r (adjust x q) (scan a t q) := by
  have v := install_spec (a := a) t.rows q (x := x) (by intro i; rw [h.1,ha.restore])
  constructor
  · intro i
    exact (v i).trans (congrArg _ (ha.restore _))
  · let rows := q.foldl (install a) t.rows
    have e : rows = Vector.ofFn fun i => (adjust x q i,a.save (adjust x q i)) := by
      apply Vector.ext
      intro i hi
      rw [Vector.getElem_ofFn]
      exact v ⟨i,hi⟩
    change rows.foldl (fun z p => z + a.read p) 0 = _
    rw [← Vector.foldl_toList,e,Vector.toList_ofFn]
    have sum (ps : List (Counts × S)) : ps.foldl (fun z p => z + a.read p) (0 : ℤ) =
        (ps.map a.read).sum := by rw [List.sum_eq_foldl,List.foldl_map]
    rw [sum,List.map_ofFn,List.sum_ofFn]
    simp [score,VectorSum.total,ha.read]

theorem Valid.unique {t u : Index S n} (ht : Valid b r x t) (hu : Valid b r x u) : t = u := by
  have rows : t.rows = u.rows := Vector.ext fun i hi =>
    (ht.1 ⟨i,hi⟩).trans (hu.1 ⟨i,hi⟩).symm
  have tot := ht.2.trans hu.2.symm
  cases t; cases u
  simp_all

def select (a : Scan S) (r : Rule S) (choose : Batch n → Bool) (t : Index S n)
    (q : Batch n) : Index S n :=
  if q.isEmpty then t else
  if choose q then q.foldl (tick r) t else scan a t q

theorem select_eq (ha : Agrees b r a) (hr : Sound b r) (choose : Batch n → Bool)
    {t : Index S n} (h : Valid b r x t) (q : Batch n) :
    select a r choose t q = q.foldl (tick r) t := by
  unfold select
  split
  · rename_i e; simp at e; simp [e]
  split
  · rfl
  exact (scan_valid ha h q).unique (apply_valid hr h q)

def adaptive (a : Scan S) (r : Rule S) (choose : Batch n → Bool)
    (s : State S n) (p : Batch n) : State S n × ℤ :=
  let (w,q) := group s.scratch p
  if check s.input q then
    let t := select a r choose s.index q
    (⟨t,w,true⟩, t.total - s.index.total)
  else (⟨s.index,w,false⟩,0)

theorem adaptive_eq (ha : Agrees b r a) (hr : Sound b r) (choose : Batch n → Bool)
    {s : State S n} {x : World n} (h : Ready b r x s) (p : Batch n) :
    adaptive a r choose s p = attempt r s p := by
  simp only [adaptive, attempt, select_eq ha hr choose h.1]

abbrev Command (n : Nat) := (Batch n → Bool) × Batch n
abbrev Output := Bool × ℤ × ℤ × Bool

/-- Forward the emitted difference to positivity and expose all four outputs. -/
def respond (a : Scan S) (r : Rule S) (s : (pipeline n r).State)
    (p : Command n) : (pipeline n r).State × Output :=
  let z := adaptive a r p.1 s.1 p.2
  let u := testPositive.repair s.2 z.2
  ((z.1,u.1),z.1.accepted,z.1.index.total,z.2,u.2)

def play (a : Scan S) (r : Rule S) (l u : Bag n) (ps : List (Command n)) :=
  ps.foldl (fun z p => (respond a r z p).1) (start r l u)

theorem play_eq (ha : Agrees b r a) (hr : Sound b r) (l u : Bag n) (ps : List (Command n)) :
    play a r l u ps = (pipeline n r).replay (start r l u) (ps.map Prod.snd) := by
  induction ps using List.reverseRecOn with
  | nil => rfl
  | append_singleton ps p ih =>
    have ok := (history hr l u (ps.map Prod.snd) p.2).1
    rw [play,List.foldl_append,List.foldl_cons,List.foldl_nil]
    unfold play at ih
    rw [ih,respond, adaptive_eq ha hr _ ok]
    rw [List.map_append,List.map_singleton]
    simp only [Stateful.Ops.replay,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem respond_spec (ha : Agrees cross r a) (hr : Sound cross r)
    (l u : Bag n) (ps : List (Command n)) (p : Command n) :
    let x := (ps.map Prod.snd).foldl submit (bags l u)
    let y := submit x p.2
    let v := respond a r (play a r l u ps) p
    Ready cross r y v.1.1 ∧
      (v.2.1 = true ↔ Legal (adjust x.val p.2)) ∧
      v.2.2.1 = (fresh y.val : ℤ) ∧
      (fresh x.val : ℤ) + v.2.2.2.1 = (fresh y.val : ℤ) ∧
      v.2.2.2.2 = positive (fresh y.val) := by
  obtain ⟨ok,total,_,flag,delta,obs⟩ := history hr l u (ps.map Prod.snd) p.2
  rw [play_eq ha hr,respond,adaptive_eq ha hr _ ok]
  have ready := (attempt_spec hr ok p.2).1
  rw [total] at delta
  simp only [← score_cross]
  exact ⟨ready,flag,ready.1.2,delta,obs⟩

def plain : Scan Unit := ⟨fun _ => (),fun x => x.1.1*x.1.2⟩

theorem plain_agrees : Agrees cross (algebra (lower cross)) plain :=
  ⟨fun _ => rfl,fun _ => rfl⟩

theorem direct_agrees : Agrees cross direct plain :=
  ⟨fun _ => rfl,fun _ => rfl⟩

def rebuild (e : Expr) : Scan Trace := ⟨fun c => save c e, fun x => x.2.result⟩

theorem rebuild_agrees (b : Body) : Agrees b (cached (lower b)) (rebuild (lower b)) :=
  ⟨fun _ => rfl,(cached_sound b).1⟩

end Incremental.Matching
