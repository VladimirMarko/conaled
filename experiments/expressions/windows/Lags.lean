import Delivery

namespace Recent
open SquareKit.GuardedStreams SquareKit.GuardedStreamCompiler

variable {C P R O B A : Type}
local notation "Syntax" => Body C P R O B

/-- Largest index distance requested, ignoring leaves outside the selected group.
A zero bound includes same-tick reads. -/
def lag (select : Option R → Bool) : Syntax → Nat → Nat
  | .recur, d => if select none then d else 0
  | .ref r, d => if select (some r) then d else 0
  | .param _, _ => 0
  | .delay _ t, d => lag select t (d+1)
  | .app _ t, d => lag select t d
  | .zip _ t u, d => max (lag select t d) (lag select u d)

def own (t : Syntax) := lag Option.isNone t 0
def earlier (t : Syntax) := lag Option.isSome t 0

def RecentAt (s : Stream A) (n k : Nat) (xs : List A) :=
  xs.length = min n k ∧ ∀ i, i < n → n ≤ i+k → xs[n-1-i]? = some (s i)

theorem empty (s : Stream A) (k : Nat) : RecentAt s 0 k [] :=
  ⟨by simp,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

def push (k : Nat) (a : A) (xs : List A) :=
  match k with
  | 0 => []
  | m+1 => a :: xs.take m

theorem push_eq (k : Nat) (a : A) (xs : List A) : push k a xs = (a :: xs).take k := by
  cases k <;> rfl

theorem update {s : Stream A} {n k : Nat} {xs : List A}
    (h : RecentAt s n k xs) : RecentAt s (n+1) k (push k (s n) xs) := by
  obtain ⟨len,ok⟩ := h
  constructor
  · simp only [push_eq,List.length_take,List.length_cons,len]
    omega
  · intro i hi d
    rw [push_eq]
    rw [List.getElem?_take_of_lt (by omega)]
    by_cases e : i = n
    · subst i; simp
    · rw [show n + 1 - 1 - i = n - 1 - i + 1 by omega,List.getElem?_cons_succ]
      exact ok i (by omega) (by omega)


def Uses (r : R) : Syntax → Prop
  | .param _ | .recur => False
  | .ref r' => r = r'
  | .delay _ t | .app _ t => Uses r t
  | .zip _ t u => Uses r t ∨ Uses r u

theorem local_eval (E : Execution C P R O B A) (s x : Stream A) (f : R → Stream A)
    (t : Syntax) (n d : Nat) (g : d = 0 → guarded t = true)
    (self : ∀ j, 0 < j → j ≤ n+d → j ≤ lag Option.isNone t d → x (n+d-j) = s (n+d-j))
    (prior : ∀ r j, Uses r t → j ≤ lag Option.isSome t d → f r (n+d-j) = E.reference r (n+d-j)) :
    Execution.eval { E with reference := f } t x n = E.eval t s n := by
  induction t generalizing n d with
  | param => rfl
  | recur =>
    have pos : 0 < d := Nat.pos_of_ne_zero fun h => by simpa [guarded] using g h
    simpa [Execution.eval] using self d pos (by omega) (by simp [lag])
  | ref r => simpa [Execution.eval] using prior r d rfl (by simp [lag])
  | delay c t ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have k : n+(d+1) = n+1+d := by omega
      exact ih n (d+1) (by simp)
        (fun j h h₁ l => by rw [k]; exact self j h (by omega) l)
        (fun r j a l => by rw [k]; exact prior r j a l)
  | app o t ih =>
    exact congrArg (E.operation o n) (ih n d g self prior)
  | zip b t u ih jh =>
    exact congrArg₂ (E.binary b)
      (ih n d (fun e => (Bool.and_eq_true _ _ |>.mp (g e)).1)
        (fun j p le h => self j p le (le_max_of_le_left h))
        (fun r j a h => prior r j (.inl a) (le_max_of_le_left h)))
      (jh n d (fun e => (Bool.and_eq_true _ _ |>.mp (g e)).2)
        (fun j p le h => self j p le (le_max_of_le_right h))
        (fun r j a h => prior r j (.inr a) (le_max_of_le_right h)))

def read (seed : A) (n : Nat) (xs : List A) (i : Nat) := xs[n-1-i]?.getD seed

theorem exact_tick {E : Execution C P R O B A} {M : Meaning C P R O B A}
    (real : E.Realizes M) {t : Syntax} (g : guarded t = true)
    {s : Stream A} (fixed : s = denote M t s) (seed : A)
    {n k : Nat} {xs : List A} (valid : RecentAt s n k xs) (enough : own t ≤ k)
    (f : R → Stream A) (env : ∀ r i, Uses r t → i ≤ n → n ≤ i + earlier t → f r i = E.reference r i) :
    Execution.eval { E with reference := f } t (read seed n xs) n = s n := by
  rw [local_eval E s _ f t n 0 (fun _ => g), E.eval_realizes M real, ← fixed]
  · intro j pos le small
    have eq := valid.2 (n+0-j) (by omega) (by unfold own at enough; omega)
    simp only [read, eq, Option.getD_some]
  · intro r j a small
    exact env r _ a (by omega) (by unfold earlier; omega)

end Recent
