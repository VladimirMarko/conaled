import InstalledPlans
import Costs

namespace Recent
open Resources Feedback Feedback.Accounting
open SquareKit.GuardedStreams SquareKit.GuardedStreamCompiler

variable {A B S : Type}

def seek (a : A) : List A → Nat → Counted A
  | [], _ => Resources.pure a
  | x::_, 0 => (x,(0,0,0,1,0))
  | _::xs, i+1 => Resources.bind ((),((0,0,0,1,0) : Cost)) fun _ => seek a xs i

def copy : Nat → List A → Counted (List A)
  | 0, _ | _+1, [] => Resources.pure []
  | k+1, x::xs => Resources.bind (copy k xs) fun ys => (x::ys,(0,0,0,1,1))

def access (a : A) (xs : List A) (n i : Nat) := seek a xs (n-1-i)

def save (k : Nat) (a : A) (xs : List A) : Counted (List A) :=
  match k with
  | 0 => Resources.pure []
  | m+1 => Resources.bind (copy m xs) fun ys => (a::ys,(0,0,0,0,1))

theorem seek_value (a : A) (xs : List A) (i : Nat) :
    (seek a xs i).1 = xs[i]?.getD a := by
  induction xs generalizing i with
  | nil => simp [seek,Resources.pure]
  | cons x xs ih => cases i <;> simp [seek,Resources.bind_value,ih]

theorem copy_value (k : Nat) (xs : List A) : (copy k xs).1 = xs.take k := by
  induction k generalizing xs with
  | zero => rfl
  | succ n ih => cases xs <;> simp [copy,Resources.bind_value,Resources.pure,ih]

theorem save_value (k : Nat) (a : A) (xs : List A) : (save k a xs).1 = push k a xs := by
  cases k <;> simp [save,Resources.pure,Resources.bind_value,copy_value,push]

def fetch (a : A) (xs : List A) (n i : Nat) : Counted A :=
  if i = n then Resources.pure a else access a xs n i

def inspect (seed : B) (ys : List B) (pick : Stream B → A → B)
    (a : A) (xs : List A) (n : Nat) : Code B → Nat → Counted B
  | .recur, i => visit (access seed ys n i)
  | .ref r, i => Resources.bind (fetch a xs n i) fun v => (pick r v,(0,1,1,0,0))
  | .param p, _ => Empty.elim p
  | .delay b _, 0 => (b,(0,1,1,0,0))
  | .delay _ t, i+1 => visit (inspect seed ys pick a xs n t i)
  | .app f t, i =>
    Resources.bind (inspect seed ys pick a xs n t i) fun x => (f x,(0,1,1,0,0))
  | .zip f t u, i =>
    Resources.bind (inspect seed ys pick a xs n t i) fun x =>
    Resources.bind (inspect seed ys pick a xs n u i) fun y => (f x y,(0,1,1,0,0))

theorem fetch_value (a : A) (xs : List A) (n i : Nat) :
    (fetch a xs n i).1 = prior a xs n i := by
  unfold fetch prior
  split
  · rfl
  · exact seek_value _ _ _

theorem inspect_value (seed : B) (ys : List B) (pick : Stream B → A → B)
    (a : A) (xs : List A) (n : Nat) (t : Code B) (i : Nat) :
    (inspect seed ys pick a xs n t i).1 =
      Execution.eval { operations B with reference := fun r j => pick r (prior a xs n j) }
        t (read seed n ys) i := by
  induction t generalizing i with
  | recur => exact seek_value _ _ _
  | param p => exact Empty.elim p
  | ref r => simp [inspect,Resources.bind_value,fetch_value,Execution.eval]
  | delay c t ih => cases i <;> simp [inspect,visit,Resources.bind_value,ih,Execution.eval,operations]
  | app o t ih => simp [inspect,Resources.bind_value,ih,Execution.eval,operations]
  | zip f t u ih jh => simp [inspect,Resources.bind_value,ih,jh,Execution.eval,operations]

abbrev Meter (S A : Type) := Nat → S → Counted (A × S)

def linked (cost : Meter S A) (t : Code B) (pick : Stream B → A → B) (seed : B) :
    Meter (Store S A B) (A × B) :=
  let l := earlier t
  let k := own t
  fun n (x,xs,ys) =>
    Resources.bind (cost n x) fun (a,x') =>
    Resources.bind (inspect seed ys pick a xs n t n) fun b =>
    Resources.bind (save l a xs) fun as' =>
    Resources.bind (save k b ys) fun bs' =>
      Resources.pure ((a,b),x',as',bs')

def Erases (cost : Meter S A) (e : Machine S A) :=
  ∀ n x, (cost n x).1 = e.step n x

theorem link_value {cost : Meter S A} {e : Machine S A} (h : Erases cost e)
    (t : Code B) (pick : Stream B → A → B) (seed : B) :
    Erases (linked cost t pick seed) (append e (operations B) t pick seed) := by
  rintro n ⟨x,xs,ys⟩
  simp only [linked,Resources.bind_value,h _ _,inspect_value,save_value,append]
  rfl

def nilMeter : Meter Unit Unit := fun _ _ => Resources.pure ((),())

def firstMeter (t : Code A) (a : A) :=
  linked nilMeter t (fun _ _ => a) a

theorem first_erases (t : Code A) (a : A) : Erases (firstMeter t a) (first t a) :=
  link_value (e := Recent.tick) (cost := nilMeter) (fun _ _ => rfl) _ _ _

theorem plan_erases (t : Code Pair) (u : Code Nat) (total : Pair → Nat) :
    Erases (linked (firstMeter t (0,0)) u (fun _ row => total row.2) 0) (plan t u total) :=
  link_value (first_erases _ _) _ _ _

end Recent
