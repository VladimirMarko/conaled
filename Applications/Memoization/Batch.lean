import Applications.Memoization.Representation

/-! A batch requests a finite function at an ordered list of keys. The sparse
cache grows only on misses. Its key projection predicts work without forcing
any values. Each new input starts a new batch with empty storage. -/
namespace Applications.Memoization.Batch
variable {K V : Type} [DecidableEq K]

structure Work where
  requests : Nat
  misses : Nat
  probes : Nat
  deriving DecidableEq, Repr

def Work.more (w : Work) (hit : Bool) (p : Nat) : Work :=
  ⟨w.requests + 1, w.misses + (!hit).toNat, w.probes + p⟩

def probe (k : K) : List (K × V) → Option V × Nat
  | [] => (none,0)
  | (j,v)::rest =>
    if k = j then (some v,1)
    else let r := probe k rest; (r.1,r.2+1)

def sparse (f : K → V) (cache : List (K × V)) : List K → List V × Work
  | [] => ([],⟨0,0,0⟩)
  | k::ks =>
    let p := probe k cache
    let v := match p.1 with | some old => old | none => f k
    let tail := sparse f (if p.1.isSome then cache else (k,v)::cache) ks
    (v::tail.1,tail.2.more p.1.isSome p.2)

def predict (keys : List (K × Unit)) : List K → Work
  | [] => ⟨0,0,0⟩
  | k::ks =>
    let p := probe k keys
    let moreKeys := if p.1.isSome then keys else (k,())::keys
    (predict moreKeys ks).more p.1.isSome p.2

private def fill (f : K → V) (ks : List (K × Unit)) := ks.map fun t => (t.1,f t.1)

private theorem projected (f : K → V) (k : K) (ks : List (K × Unit)) :
    probe k (fill f ks) = ((probe k ks).1.map (fun _ => f k),(probe k ks).2) := by
  induction ks with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨j,⟨⟩⟩ := t
    by_cases h : k = j
    · simp [fill,probe,h]
    · simp [fill] at ih ⊢
      simp [probe,h,ih]

private theorem simulate (f : K → V) (xs : List K) (ks : List (K × Unit)) :
    sparse f (fill f ks) xs = (xs.map f,predict ks xs) := by
  induction xs generalizing ks with
  | nil => rfl
  | cons k xs ih =>
    have push : (k,f k)::fill f ks = fill f ((k,())::ks) := rfl
    cases h : (probe k ks).1 <;> simp [sparse,projected,predict,h,push,ih]

theorem sparse_eq (f : K → V) (xs : List K) :
    sparse f [] xs = (xs.map f,predict [] xs) := simulate f xs []

private theorem probe_bound (k : K) (ks : List (K × Unit)) : (probe k ks).2 ≤ ks.length := by
  induction ks with
  | nil => exact Nat.le_refl 0
  | cons t ts ih =>
    simp only [probe,List.length_cons]
    split <;> simp [ih]

theorem bounds (xs : List K) (ks : List (K × Unit)) :
    (predict ks xs).requests = xs.length ∧ (predict ks xs).misses ≤ xs.length ∧
      (predict ks xs).probes ≤ xs.length * (ks.length + xs.length) := by
  induction xs generalizing ks with
  | nil => simp [predict]
  | cons k xs ih =>
    have p := probe_bound k ks
    cases h : (probe k ks).1
    · specialize ih ((k,())::ks)
      simp [predict,Work.more,h,Nat.add_mul,Nat.mul_add] at ih ⊢
      omega
    · specialize ih ks
      simp [predict,Work.more,h,Nat.add_mul,Nat.mul_add] at ih ⊢
      omega

end Applications.Memoization.Batch
