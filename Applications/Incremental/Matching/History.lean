import Applications.Incremental.Matching.Index
import Applications.Incremental.Pass

/-! Validate before installation. A rejected batch leaves the logical
input unchanged and emits zero. The flag distinguishes it from success. -/
namespace Incremental.Matching
open Stateful Dijkstra.Store
variable {n : Nat} {S : Type} {r : Rule S} {b : Body}

abbrev World (n : Nat) := {x : Input n // Legal x}

def submit (x : World n) (p : Batch n) : World n :=
  letI : Decidable (Legal (adjust x.val p)) := by unfold Legal; infer_instance
  if h : Legal (adjust x.val p) then ⟨adjust x.val p,h⟩ else x

abbrev edits (n : Nat) : ChangeObj := ⟨World n,Batch n,submit⟩

structure State (S : Type) (n : Nat) where
  index : Index S n
  scratch : Slots n
  accepted : Bool

def State.input (s : State S n) : Input n := fun i => (lookup s.index.rows i).1

def Ready (b : Body) (r : Rule S) (x : World n) (s : State S n) :=
  Valid b r x.val s.index ∧ Clear s.scratch

def attempt (r : Rule S) (s : State S n) (p : Batch n) : State S n × ℤ :=
  let (w,q) := group s.scratch p
  if check s.input q then
    let t := q.foldl (tick r) s.index
    (⟨t,w,true⟩,t.total-s.index.total)
  else (⟨s.index,w,false⟩,0)

theorem attempt_spec (h : Sound b r) {x : World n} {s : State S n}
    (v : Ready b r x s) (p : Batch n) :
    let z := attempt r s p
    Ready b r (submit x p) z.1 ∧
      (z.1.accepted = true ↔ Legal (adjust x.val p)) ∧
      s.index.total + z.2 = z.1.index.total ∧
      (z.1.accepted = false → z.1.index = s.index ∧ z.2 = 0) := by
  have read : s.input = x.val := funext fun i => congrArg Prod.fst (v.1.1 i)
  obtain ⟨clear,nd,_,same⟩ := group_spec v.2 p
  have ok := check_iff x.property nd
  rw [same] at ok
  simp only [attempt,group,read,ok,submit]
  split
  · have good := apply_valid h v.1 (group s.scratch p).2
    simp only [group,same] at good
    rename_i hp
    simp [Ready,read,ok,good,clear,hp]
  · rename_i hp
    simp [Ready,read,ok,v.1,clear,hp]

abbrev maintain (n : Nat) (r : Rule S) : Ops (edits n) (additive ℤ) where
  State := State S n
  init x := ⟨init r x.val,blank n,true⟩
  repair := attempt r
  observe s := s.index.total

theorem maintain_laws (h : Sound b r) :
    Laws (fun x : World n => score b x.val) (maintain n r) (Ready b r) where
  init x := ⟨init_valid h x.val,clear_blank n⟩
  repair _ _ p v := (attempt_spec h v p).1
  observe _ _ v := v.1.2
  boundary _ _ p v := (attempt_spec h v p).2.2.1

def positive (z : ℤ) := decide (0 < z)

abbrev testPositive : Ops (additive ℤ) (replacement Bool) where
  State := ℤ
  init := id
  repair z d := let u := z+d; (u,positive u)
  observe := positive

theorem positive_laws : Laws positive testPositive (fun z t => t = z) where
  init _ := rfl
  repair _ _ _ e := congrArg (· + _) e
  observe _ _ e := congrArg positive e
  boundary _ _ _ _ := rfl

abbrev pipeline (n : Nat) (r : Rule S) := Stateful.comp testPositive (maintain n r)

def start (r : Rule S) (l u : Bag n) : (pipeline n r).State :=
  let counts := countBags l u
  let index := init r (lookup counts)
  (⟨index,blank n,true⟩,index.total)

def bags (l u : Bag n) : World n := ⟨profile l u,legal_profile l u⟩

theorem start_eq (r : Rule S) (l u : Bag n) :
    start r l u = (pipeline n r).init (bags l u) := by
  simp only [start,countBags_eq]
  rfl

private theorem replay_valid {A B : ChangeObj} {f : A.X → B.X} {op : Ops A B}
    {P : A.X → op.State → Prop} (h : Laws f op P) (x : A.X) (s : op.State)
    (v : P x s) (ds : List A.Delta) :
    P (ds.foldl A.update x) (op.replay s ds) := by
  induction ds generalizing x s with
  | nil => exact v
  | cons d ds ih => exact ih _ _ (h.repair x s d v)

/-- Any prefix followed by any command. The downstream stage sees
only the emitted integer change. -/
theorem history (h : Sound b r) (l u : Bag n) (ps : List (Batch n)) (p : Batch n) :
    let x := ps.foldl submit (bags l u)
    let s := (pipeline n r).replay (start r l u) ps
    let z := attempt r s.1 p
    Ready b r x s.1 ∧ s.1.index.total = score b x.val ∧
      (pipeline n r).observe s = positive (score b x.val) ∧
      (z.1.accepted = true ↔ Legal (adjust x.val p)) ∧
      s.1.index.total + z.2 = score b (submit x p).val ∧
      ((pipeline n r).repair s p).2 = positive (score b (submit x p).val) := by
  have laws := (maintain_laws (n := n) h).comp positive_laws
  rw [start_eq]
  have v := replay_valid laws _ _ (laws.init (bags l u)) ps
  have z := attempt_spec h v.1 p
  exact ⟨v.1,v.1.1.2,laws.replay _ _ (laws.init _) ps,z.2.1,
    z.2.2.1.trans z.1.1.2,laws.observe _ _ (laws.repair _ _ p v)⟩

def selfPairs (x : Input n) :=
  let l := expand fun i => (x i).1
  pairs l l

theorem score_cross (x : World n) : score cross x.val = (fresh x.val : ℤ) :=
  (fresh_eq x.property).symm

theorem score_square (x : World n) : score square x.val = (selfPairs x.val : ℤ) := by
  let y : Input n := fun i => ((x.val i).1,(x.val i).1)
  have hy : Legal y := fun i => ⟨(x.property i).1,(x.property i).1⟩
  exact (fresh_eq hy).symm

end Incremental.Matching
