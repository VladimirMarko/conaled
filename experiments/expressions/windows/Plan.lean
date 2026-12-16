import Lags
namespace Recent
open SquareKit.GuardedStreams SquareKit.GuardedStreamCompiler

variable {S A B R C P O F : Type}

structure Machine (S A : Type) where
  init : S
  step : Nat → S → A × S

structure Simulates (e : Machine S A) (s : Stream A) (inv : Nat → S → Prop) : Prop where
  start : inv 0 e.init
  tick : ∀ n x, inv n x → (e.step n x).1 = s n ∧ inv (n+1) (e.step n x).2

def prior (a : A) (xs : List A) (n i : Nat) :=
  if i = n then a else read a n xs i

theorem prior_exact {s : Stream A} {xs : List A} {n k i : Nat}
    (h : RecentAt s n k xs) (le : i ≤ n) (ok : n ≤ i+k) :
    prior (s n) xs n i = s i := by
  unfold prior
  split
  · next e => rw [e]
  · simp [read,h.2 i (by omega) ok]

abbrev Store (S A B : Type) := S × List A × List B

def append (e : Machine S A) (E : Execution C P R O F B)
    (t : Body C P R O F) (pick : R → A → B) (seed : B) :
    Machine (Store S A B) (A × B) :=
  let k := own t
  let l := earlier t
  ⟨(e.init,[],[]),fun n (x,xs,ys) =>
    let (a,x') := e.step n x
    let f := fun r i => pick r (prior a xs n i)
    let b := Execution.eval { E with reference := f } t (read seed n ys) n
    ((a,b),x',push l a xs,push k b ys)⟩

def Keeps (inv : Nat → S → Prop) (s : Stream A) (z : Stream B)
    (t : Body C P R O F) (n : Nat) (st : Store S A B) :=
  inv n st.1 ∧ RecentAt s n (earlier t) st.2.1 ∧ RecentAt z n (own t) st.2.2

theorem ordered {e : Machine S A} {s : Stream A} {inv : Nat → S → Prop}
    (ok : Simulates e s inv)
    {E : Execution C P R O F B} {M : Meaning C P R O F B}
    (real : E.Realizes M) {t : Body C P R O F} (g : guarded t = true)
    {z : Stream B} (fixed : z = denote M t z) (seed : B)
    {pick : R → A → B} (link : ∀ r i, Uses r t → pick r (s i) = E.reference r i) :
    Simulates (append e E t pick seed) (fun n => (s n,z n)) (Keeps inv s z t) := by
  constructor
  · exact ⟨ok.start,empty _ _,empty _ _⟩
  · rintro n ⟨x,xs,ys⟩ ⟨a,b,c⟩
    obtain ⟨e₁,e₂⟩ := ok.tick n x a
    have tick := exact_tick real g fixed seed c (le_refl _)
      (fun r i => pick r (prior (s n) xs n i)) (fun r i a le h => by
        rw [prior_exact b le h,link r i a])
    dsimp only [append,Keeps]
    rw [e₁,tick]
    exact ⟨rfl,e₂,update b,update c⟩

def run (e : Machine S A) : Progress.Coalgebra (Nat × S) A :=
  fun (n,x) =>
    let (a,y) := e.step n x
    (a,n+1,y)

theorem deliver {e : Machine S A} {s : Stream A} {inv : Nat → S → Prop}
    (ok : Simulates e s inv) (k n : Nat) (x : S) (h : inv n x) :
    let last := Progress.advance (run e) (n,x) k
    Progress.unfold (run e) (n,x) k = (List.range k).map (fun i => s (n+i)) ∧
    Progress.Delivers (Progress.guarded (run e)) (n,x)
      ((List.range k).map fun i => s (n+i)) last k ∧
    last.1 = n+k ∧ inv (n+k) last.2 := by
  have step (m : Nat) (y : S) (a : inv m y) (l : Nat) :
      Progress.unfold (run e) (m,y) l = (List.range l).map (fun i => s (m+i)) ∧
      (Progress.advance (run e) (m,y) l).1 = m+l ∧
      inv (m+l) (Progress.advance (run e) (m,y) l).2 := by
    induction l generalizing m y with
    | zero => exact ⟨rfl,rfl,a⟩
    | succ l ih =>
      obtain ⟨v,w⟩ := ok.tick m y a
      obtain ⟨r,len,g⟩ := ih _ _ w
      simp only [Progress.unfold, Progress.advance, run, v]
      rw [r, len, show m+l.succ = m+1+l by omega]
      exact ⟨by simp [List.range_succ_eq_map,Nat.add_comm,Nat.add_left_comm],rfl,g⟩
  obtain ⟨r,q⟩ := step n x h k
  exact ⟨r,r ▸ Progress.guarded_delivery _ _ _,q⟩

end Recent
