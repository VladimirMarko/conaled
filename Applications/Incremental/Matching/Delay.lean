import Applications.Incremental.Matching.Policy

/-! Only a warm row index carries the canonical trace law. Every mode preserves counts and delivery. -/
namespace Incremental.Matching.Delay
open Dijkstra.Store VectorSum
variable {n : Nat}

variable {x : Input n} {t : Index Trace n}

abbrev warmRule := cached (lower cross)
def Fits (x : Input n) (t : Index Trace n) :=
  (∀ i, (lookup t.rows i).1 = x i) ∧ t.total = score cross x

def Safe (x : Input n) (w : Bool) (t : Index Trace n) :=
  Fits x t ∧ (w = true → Valid cross warmRule x t)

theorem warm (h : Valid cross warmRule x t) : Safe x true t :=
  ⟨⟨fun i => congrArg Prod.fst (h.1 i),h.2⟩,fun _ => h⟩

def reserve : Scan Trace := ⟨fun _ => .lit 0,fun p => p.1.1*p.1.2⟩

def cold (t : Index Trace n) (q : Batch n) := scan reserve t q

def restoreRows (e : Expr) (rows : Store n (Counts × Trace)) :=
  rows.map fun p => (p.1, save p.1 e)

def renewAll (e : Expr) (t : Index Trace n) (q : Batch n) :=
  let u := q.foldl (install reserve) t.rows
  let v := restoreRows e u
  (⟨v, v.foldl (fun z p => z + p.2.result) 0⟩ : Index Trace n)

theorem rows_eq (q : Batch n) (h : ∀ i, (lookup t.rows i).1 = x i) :
    ∀ i, (lookup (q.foldl (install reserve) t.rows) i).1 = adjust x q i := by
  induction q generalizing t x with
  | nil => exact h
  | cons u q ih =>
    apply ih (t := ⟨install reserve t.rows u,t.total⟩) (x := increment x u)
    intro i
    by_cases e : i = u.1 <;> simp [install,lookup_write,h,increment,e,eq_comm]

theorem sum_eq {S : Type} (rows : Store n S) (f : S → ℤ)
    (h : ∀ i, f (lookup rows i) = denote cross (x i)) :
    rows.foldl (fun z p => z + f p) 0 = score cross x := by
  have e : rows.map f = Vector.ofFn fun i => denote cross (x i) := by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_map,Vector.getElem_ofFn]
    exact h ⟨i,hi⟩
  rw [← Vector.foldl_toList, ← List.foldl_map (f := f) (g := (· + ·)), ← List.sum_eq_foldl,
    ← Vector.toList_map,e,Vector.toList_ofFn,List.sum_ofFn]
  rfl

theorem cold_ok (h : Fits x t) (q : Batch n) : Safe (adjust x q) false (cold t q) := by
  refine ⟨⟨rows_eq q h.1,sum_eq _ reserve.read ?_⟩,by simp⟩
  intro i
  change (_ * _ : ℤ) = _
  rw [← rows_eq q h.1 i]
  rfl

theorem renew_ok (h : Fits x t) (q : Batch n) :
    Safe (adjust x q) true (renewAll (lower cross) t q) := by
  apply warm
  let v := (q.foldl (install reserve) t.rows).map fun p => (p.1, save p.1 (lower cross))
  have e (i : Fin n) : lookup v i = (adjust x q i, save (adjust x q i) (lower cross)) := by
    rw [← rows_eq q h.1 i]
    simp [v,lookup]
  refine ⟨e,sum_eq v (fun p => p.2.result) ?_⟩
  intro i
  rw [e]
  exact (result_save _ _).trans (lower_eq _ _)

def products (t : Index Trace n) (u : Fin n × Counts) : Index Trace n :=
  let a := (lookup t.rows u.1).1
  let b := a + u.2
  ⟨write t.rows u.1 (b,.lit 0),t.total+(b.1*b.2-a.1*a.2)⟩

theorem products_ok (h : Fits x t) (u : Fin n × Counts) :
    Fits (increment x u) (products t u) := by
  constructor
  · intro i
    by_cases e : i = u.1 <;> simp [products,lookup_write,h.1,increment,e,eq_comm]
  · let f := fun i => denote cross (x i)
    have e : (fun j => denote cross (increment x u j)) =
        assign f (u.1,denote cross (x u.1 + u.2)) := by
      funext i
      by_cases eq : i = u.1 <;> simp [assign,f,increment,eq]
    simp only [products,h.1,h.2,score,e,total_assign]
    change total f + (denote cross (x u.1+u.2) - f u.1) = _
    abel

theorem compact_ok (h : Fits x t) (q : Batch n) :
    Safe (adjust x q) false (q.foldl products t) := by
  refine ⟨?_,by simp⟩
  induction q generalizing x t with
  | nil => exact h
  | cons u q ih => exact ih (products_ok h u)

inductive Move where
  | scan
  | keep
  | compact
  deriving DecidableEq, Repr

def Move.active : Move → Bool
  | .keep => true
  | _ => false

def run (e : Expr) (w : Bool) (m : Move) (t : Index Trace n) (q : Batch n) :=
  match m with
  | .scan => cold t q
  | .keep => if w then q.foldl (retotal e) t else renewAll e t q
  | .compact => q.foldl products t

theorem run_ok {w : Bool} (h : Safe x w t) (m : Move) (q : Batch n) :
    Safe (adjust x q) m.active (run (lower cross) w m t q) := by
  cases m with
  | scan => exact cold_ok h.1 q
  | keep =>
    cases w
    · exact renew_ok h.1 q
    · exact warm (retotal_valid (h.2 rfl) q)
  | compact => exact compact_ok h.1 q

structure Device (n : Nat) where
  index : Index Trace n
  live : Bool
  scratch : Slots n
  downstream : ℤ

def Correct (x : World n) (d : Device n) :=
  Safe x.val d.live d.index ∧ Clear d.scratch ∧ d.downstream = d.index.total

def inactive : Rule Trace where
  start x := (.lit 0,x.1*x.2)
  step x d _ :=
    let y := x+d
    (.lit 0,y.1*y.2-x.1*x.2)

theorem inactive_sound : Sound cross inactive := by
  refine ⟨fun _ => rfl,fun x d => ⟨rfl,?_⟩⟩
  change x.1*x.2+((x+d).1*(x+d).2-x.1*x.2) = (x+d).1*(x+d).2
  abel

def load (w : Bool) (l u : Bag n) :=
  let z := start (if w then warmRule else inactive) l u
  (⟨z.1.index,w,z.1.scratch,z.2⟩ : Device n)

theorem load_ok (w : Bool) (l u : Bag n) : Correct (bags l u) (load w l u) := by
  refine ⟨?_,clear_blank _,rfl⟩
  simp only [load,start_eq]
  cases w
  · have h := init_valid inactive_sound (bags l u).val
    exact ⟨⟨fun i => congrArg Prod.fst (h.1 i),h.2⟩,by simp⟩
  · exact warm (init_valid (cached_sound cross) _)

abbrev Pick (n : Nat) := Bool → Batch n → Move

def update (e : Expr) (choose : Pick n) (d : Device n) (q : Batch n) :=
  if q.isEmpty then (d.index,d.live)
  else
    let m := choose d.live q
    (run e d.live m d.index q,m.active)

/-- Apply a grouped batch after checking its rows against this device. -/
def finishStep (e : Expr) (choose : Pick n) (d : Device n) (w : Slots n) (q : Batch n)
    (ok : Bool) : Device n × Output :=
  let z := if ok then update e choose d q else (d.index,d.live)
  let delta := z.1.total - d.index.total
  let r := testPositive.repair d.downstream delta
  (⟨z.1,z.2,w,r.1⟩,ok,z.1.total,delta,r.2)

/-- Consume grouped changes with the scratch returned by the producer. -/
def prepared (e : Expr) (choose : Pick n) (d : Device n) (w : Slots n) (q : Batch n) :
    Device n × Output :=
  let ok := check (fun i => (lookup d.index.rows i).1) q
  finishStep e choose d w q ok

def fire (e : Expr) (choose : Pick n) (d : Device n) (p : Batch n) : Device n × Output :=
  let (w,q) := group d.scratch p
  prepared e choose d w q

theorem update_ok {d : Device n} (h : Safe x d.live d.index) (f : Pick n) (q : Batch n) :
    let z := update (lower cross) f d q
    Safe (adjust x q) z.2 z.1 := by
  cases q with
  | nil => exact h
  | cons a q => exact run_ok h _ _

theorem fire_ok {d : Device n} {x : World n} (h : Correct x d) (f : Pick n) (p : Batch n) :
    let z := fire (lower cross) f d p
    let y := submit x p
    Correct y z.1 ∧ (z.2.1 = true ↔ Legal (adjust x.val p)) ∧
      z.2.2.1 = (fresh y.val : ℤ) ∧
      (fresh x.val : ℤ) + z.2.2.2.1 = (fresh y.val : ℤ) ∧
      z.2.2.2.2 = positive (fresh y.val) := by
  obtain ⟨clear,nd,_,eq⟩ := group_spec h.2.1 p
  have ok := check_iff x.property nd
  rw [eq] at ok
  have read : (fun i => (lookup d.index.rows i).1) = x.val := funext h.1.1.1
  have v := update_ok h.1 f (group d.scratch p).2
  dsimp only [group] at v
  rw [eq] at v
  conv_lhs at ok => rw [← read]
  simp only [fire,prepared,finishStep,group,← score_cross,h.2.2,add_sub_cancel,ok]
  unfold submit
  split
  · rename_i l
    simp [ok.mpr l,Correct,v,v.1.2,clear,h.1.1.2]
  · rename_i l
    simp [mt ok.mp l,Correct,h.1,h.1.1.2,clear]

def playWith (e : Expr) (d : Device n) (ps : List (Pick n × Batch n)) :=
  ps.foldl (fun s p => (fire e p.1 s p.2).1) d

theorem play_ok {d : Device n} {x : World n} (h : Correct x d)
    (ps : List (Pick n × Batch n)) :
    Correct ((ps.map Prod.snd).foldl submit x) (playWith (lower cross) d ps) := by
  induction ps generalizing x d with
  | nil => exact h
  | cons p ps ih => exact ih (fire_ok h p.1 p.2).1

theorem history_ok (w : Bool) (l u : Bag n) (ps : List (Pick n × Batch n)) (f : Pick n)
    (p : Batch n) :
    let x := (ps.map Prod.snd).foldl submit (bags l u)
    let d := playWith (lower cross) (load w l u) ps
    let z := fire (lower cross) f d p
    let y := submit x p
    Correct y z.1 ∧ (z.2.1 = true ↔ Legal (adjust x.val p)) ∧
      z.2.2.1 = (fresh y.val : ℤ) ∧
      (fresh x.val : ℤ) + z.2.2.2.1 = (fresh y.val : ℤ) ∧
      z.2.2.2.2 = positive (fresh y.val) :=
  fire_ok (play_ok (load_ok w l u) ps) f p

end Incremental.Matching.Delay
