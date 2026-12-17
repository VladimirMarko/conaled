import Reduction

set_option autoImplicit false
set_option warningAsError true

namespace StreamBlocks.Pull
open FirstOrderCompiler
variable {Γ : Ctx}
abbrev N (Γ : Ctx) := Expr Γ .base

def plus (x y : N Γ) : N Γ := .prim .add (.pair x y)

def offset (x : N Γ) : Nat → N Γ
  | 0 => x
  | 1 => .prim .inc x
  | n+2 => plus x (num (n+2))

def scale (x : N Γ) : Nat → N Γ
  | 0 => num 0
  | 1 => x
  | n+2 => plus x (scale x (n+1))

theorem offset_eq (x : N Γ) (n : Nat) (ρ : V (context Γ)) :
    eval denote (offset x n) ρ = eval denote x ρ + n := by
  match n with
  | 0 | 1 | _+2 => rfl

theorem scale_eq (x : N Γ) (n : Nat) (ρ : V (context Γ)) :
    eval denote (scale x n) ρ = n * eval denote x ρ := by
  induction n with
  | zero => simp [scale,num,eval,denote]
  | succ n ih =>
    cases n with
    | zero => simp [scale]
    | succ n =>
      change eval denote x ρ + eval denote (scale x (n+1)) ρ = _
      rw [ih,Nat.succ_mul (n+1),Nat.add_comm]

structure Row where
  x : Nat
  y : Nat
  bias : Nat

def Row.value (r : Row) (z : Nat × Nat) := r.x * z.1 + r.y * z.2 + r.bias

def Row.term (r : Row) : Fn two .base :=
  let a := scale (.fst (.var .here) : Fn two .base) r.x
  let b := scale (.snd (.var .here) : Fn two .base) r.y
  offset (if r.x = 0 then b else if r.y = 0 then a else plus a b) r.bias

theorem Row.sound (r : Row) (z : Nat × Nat) :
    applyTo r.term z = r.value z := by
  unfold applyTo term value
  rw [offset_eq]
  split_ifs with hx hy <;> simp [plus,eval,denote,scale_eq,lookup, *]

structure Counter where
  start : Nat × Nat
  a : Row
  b : Row
  gate : Demand

def Counter.rich (c : Counter) : Loop two where
  seed := .pair (num c.start.1) (num c.start.2)
  read := .prim .add (.var .here)
  update := .pair c.a.term c.b.term
  policy := c.gate

def Counter.small (c : Counter) : Loop .base where
  seed := num (c.start.1 + c.start.2)
  read := .var .here
  update := offset (scale (.var .here) (c.a.x+c.b.x)) (c.a.bias+c.b.bias)
  policy := c.gate

def total (z : Nat × Nat) := z.1 + z.2

def Counter.Eligible (c : Counter) := c.a.x+c.b.x = c.a.y+c.b.y

theorem Counter.commutes (c : Counter) (h : c.Eligible) (z : Nat × Nat) :
    applyTo c.small.update (total z) = total (applyTo c.rich.update z) := by
  change eval denote (offset (scale (.var .here : Fn .base .base) _) _) ((),total z) =
    applyTo c.a.term z + applyTo c.b.term z
  rw [offset_eq,scale_eq,Row.sound,Row.sound]
  simp only [eval,lookup,total,Nat.mul_add]
  unfold Eligible at h
  have eq := congrArg (fun n => n * z.2) h
  simp only [Nat.add_mul] at eq ⊢
  unfold Row.value
  rw [eq]
  ac_rfl

theorem Counter.necessary (c : Counter) (f : Nat → Nat)
    (h : ∀ z, f (total z) = total (applyTo c.rich.update z)) : c.Eligible := by
  have e : ∀ z, f (total z) = c.a.value z + c.b.value z := by
    intro z
    rw [h,← Row.sound,← Row.sound]
    rfl
  have a := e (1,0)
  have b := e (0,1)
  simp [total,Row.value] at a b
  unfold Eligible
  omega

def Counter.reduce (c : Counter) (h : c.Eligible) : Reduction c.rich .base where
  target := c.small
  project := total
  seed := rfl
  step := by
    intro z
    have a : applyTo c.small.read (total z) = total z := rfl
    have b : applyTo c.rich.read z = total z := rfl
    simp only [Loop.tick,Loop.source,Progress.Sequence.through,a,b,c.commutes h,
      show c.small.policy = c.gate from rfl, show c.rich.policy = c.gate from rfl]
    cases e : c.gate.more (total z) <;> cases g : c.gate.keep (total z) <;> simp [g]

def Counter.select (c : Counter) : Σ t, Reduction c.rich t :=
  if h : c.a.x+c.b.x = c.a.y+c.b.y then ⟨.base,c.reduce h⟩
  else ⟨two,retainLoop _⟩

end StreamBlocks.Pull
