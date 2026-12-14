import Examples.SharedChoices

/-! Two binding orders and a count of references in the repeated mux. -/
namespace SquareKit.NamedChoices.Sharing
open FirstOrderCompiler GuardedChoices FlagPacket
open FirstOrderCompiler.Term (Sub)
variable {Γ Δ : Ctx}

def before : List String :=
  ["family","n","given","v","below","succ:n","let","saved","v","let","v","succ:v",
    "return","v","saved"]

theorem shadow : Uniform before (fun _ => True) := by
  apply (shared_iff _ _).mpr
  change ∀ n v : Nat, True → v < n + 1 →
    ∀ saved : Nat, saved = v → ∀ fresh : Nat, fresh = v + 1 → saved < fresh
  rintro n v _ _ _ rfl _ rfl
  exact Nat.lt_succ_self _

def after : List String :=
  ["family","n","given","v","below","succ:n","let","v","succ:v","let","saved","v",
    "return","v","saved"]

theorem captured : ¬ Uniform after (fun _ => True) := by
  apply reject_at _ 3 1 [] 15 none 2 2
  apply (failure_iff ..).mp
  exact ⟨by decide,rfl⟩

/-- Count occurrences of marked input slots in an expression of the file grammar. -/
def occurrences : {a b : Ty} → Prim a b → Val Nat a → Val Nat b
  | _, _, .old .succ, x | _, _, .old .twice, x => x
  | _, _, .zero, _ => 0
  | _, _, .mux, (f, lo, hi) => f + lo + hi

def copies : (k : Nat) → {Γ : Ctx} → Nat → Expr (.base :: Γ) → Program (.base :: Γ)
  | 0, _, pos, b => .result (pos+2) b newest
  | k+1, _, pos, b =>
    .bind (mux newest newest newest) (copies k (pos+3) (Term.rename (fun v => .there v) b))

def expanded (ρ : Val Nat (context Γ)) : Plan Γ → Nat
  | .last _ _ v => eval occurrences v ρ
  | .guard _ _ _ v rest => eval occurrences v ρ + expanded ρ rest

def shared : {G : Ctx} → Program G → Val Nat (context G) → Nat
  | _, .result _ _ v, ρ => eval occurrences v ρ
  | _, .bind v p, ρ | _, .take _ _ _ v p, ρ => eval occurrences v ρ + shared p (ρ,1)

theorem shared_copies (k pos : Nat) (b : Expr (.base :: Γ)) (ρ : Val Nat (context Γ)) :
    shared (copies k pos b) (ρ,1) = 3*k + 1 := by
  induction k generalizing Γ pos with
  | zero => rfl
  | succ k ih =>
    rw [copies, shared, ih]
    change 3 + (3*k + 1) = _
    omega

theorem expanded_copies (k pos : Nat) (b : Expr (.base :: Γ))
    (s : Sub Prim (.base :: Γ) Δ) (ρ : Val Nat (context Δ)) :
    expanded ρ (requirements (copies k pos b) s) =
      3^k * eval occurrences newest (Sub.pull occurrences s ρ) := by
  induction k generalizing Γ pos with
  | zero =>
    rw [copies, requirements, expanded, Sub.eval_substitution, pow_zero, one_mul]
  | succ k ih =>
    rw [copies, requirements, ih, Sub.pull_pair, Sub.eval_substitution]
    generalize Sub.pull occurrences s ρ = e
    change 3^k * (e.2 + e.2 + e.2) = 3^(k+1) * e.2
    rw [pow_succ, Nat.mul_assoc]
    congr 1
    rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul]

def repeated (k : Nat) : List String :=
  ["family","n","given","v","below","succ:n"] ++
  (List.replicate k ["let","v","mux:v:v:v"]).flatten ++ ["return","succ:n","v"]

def repeatedFamily (k : Nat) : Family :=
  ⟨inc newest, copies k 7 (inc (.var (.there .here)))⟩

example : parseFamily (repeated 6) = .ok (repeatedFamily 6) := by rfl

theorem counts (k : Nat) :
    shared (repeatedFamily k).body (((),0),1) = 3*k + 1 ∧
    expanded (((),0),1) (requirements (repeatedFamily k).body Term.Sub.ident) = 3^k := by
  refine ⟨shared_copies (Γ := [.base]) k 7 (inc (.var (.there .here))) ((),0), ?_⟩
  unfold repeatedFamily
  dsimp only
  rw [expanded_copies, Term.Sub.pull_ident]
  exact Nat.mul_one _

theorem copies_ok (k pos : Nat) (b : Expr (.base :: Γ)) (ρ : Val Nat (context Γ)) (v : Nat)
    (h : v < eval interpret b (ρ,v)) :
    (copies k pos b).trace (ρ,v) = .ok ([],eval interpret b (ρ,v),v) := by
  induction k generalizing Γ pos with
  | zero =>
    rw [copies, Program.trace]
    exact ite_eq_left h
  | succ k ih =>
    have e : eval interpret (mux newest newest newest) (ρ,v) = v := by
      change (if v = 0 then v else v) = v
      exact ite_self _
    have hb := Term.eval_rename (Δ := .base :: .base :: Γ) interpret b
      (fun x => .there x) (ρ,v) ((ρ,v),v) (fun _ => rfl)
    rw [copies, Program.trace, e, ← hb]
    apply ih
    rw [hb]
    exact h

theorem selected (k n v : Nat) (hv : v < n+1) :
    (repeatedFamily k).trace n v = .ok ([],n+1,v) :=
  copies_ok (Γ := [.base]) k 7 (inc (.var (.there .here))) ((),n) v hv

end SquareKit.NamedChoices.Sharing
