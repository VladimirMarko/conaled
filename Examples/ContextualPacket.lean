import Examples.PacketInteraction

/-! The common fragment of the packet LF signature and the original
compiler. Variables are numbered from the newest binder. -/
namespace SquareKit.ContextualPacket
open FirstOrderCompiler LanguagePacket PacketInteraction

def scope : Nat → Ctx
  | 0 => []
  | n + 1 => .base :: scope n

def slot : {n : Nat} → Fin n → Var (scope n) .base
  | 0, i => Fin.elim0 i
  | _ + 1, i => Fin.cases .here (fun j => .there (slot j)) i

inductive Index (n : Nat) where
  | var (i : Fin n)
  | succ (x : Index n)
  | twice (x : Index n)

inductive Body : Nat → Type where
  | standard {n} (x : Index n) : Body n
  | last {n} (x : Index n) : Body n
  | bind {n} (x : Index n) (body : Body (n + 1)) : Body n

variable {n m k : Nat}

abbrev Sub (n m : Nat) := Fin n → Index m

def Index.lower : Index n → OpenPacket.Index (scope n)
  | .var i => .var (slot i)
  | .succ x => .prim .succ x.lower
  | .twice x => .prim .twice x.lower

def Index.weaken : Index n → Index (n+1)
  | .var i => .var i.succ
  | .succ x => .succ x.weaken
  | .twice x => .twice x.weaken

theorem Index.lower_weaken (x : Index n) :
    x.weaken.lower = Term.rename (fun v => .there v) x.lower := by
  induction x with
  | var i => rfl
  | succ x ih => exact congrArg (Term.prim .succ) ih
  | twice x ih => exact congrArg (Term.prim .twice) ih

def Index.subst (s : Sub n m) : Index n → Index m
  | .var i => s i
  | .succ x => .succ (x.subst s)
  | .twice x => .twice (x.subst s)

namespace Sub

def lift (s : Sub n m) : Sub (n+1) (m+1) :=
  Fin.cases (.var 0) (fun i => (s i).weaken)

def lower : {n : Nat} → Sub n m → Term.Sub Op (scope n) (scope m)
  | 0, _ => Term.Sub.terminal
  | _ + 1, s => Term.Sub.pair (lower (fun i => s i.succ)) (s 0).lower

theorem lower_slot (s : Sub n m) (i : Fin n) : lower s (slot i) = (s i).lower := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => s j.succ) i

theorem ext {S T : Term.Sub Op (scope n) (scope m)}
    (h : ∀ i, S (slot i) = T (slot i)) : @Eq (Term.Sub Op (scope n) (scope m)) S T := by
  induction n with
  | zero => exact (Term.Sub.terminal_unique S).trans (Term.Sub.terminal_unique T).symm
  | succ n ih =>
    have rest := ih (S := Term.Sub.comp Term.Sub.drop S) (T := Term.Sub.comp Term.Sub.drop T)
      (fun i => h i.succ)
    rw [← Term.Sub.pair_unique S, ← Term.Sub.pair_unique T, rest]
    rw [show S .here = T .here from h 0]

theorem lower_lift (s : Sub n m) :
    @Eq (Term.Sub Op (scope (n+1)) (scope (m+1))) (lower (lift s))
      (Term.liftSub (lower s)) := by
  apply ext
  intro i
  rw [lower_slot]
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change (s i).weaken.lower = Term.rename (fun v => .there v) (lower s (slot i))
    rw [lower_slot, Index.lower_weaken]

end Sub

theorem Index.lower_subst (s : Sub n m) (x : Index n) :
    (x.subst s).lower = Term.subst s.lower x.lower := by
  induction x with
  | var i => exact (s.lower_slot i).symm
  | succ x ih => exact congrArg (Term.prim .succ) ih
  | twice x ih => exact congrArg (Term.prim .twice) ih

def Sub.comp (s : Sub n m) (t : Sub m k) : Sub n k := fun i => (s i).subst t

theorem Sub.lower_comp (s : Sub n m) (t : Sub m k) :
    @Eq (Term.Sub Op (scope n) (scope k)) (s.comp t).lower (Term.Sub.comp s.lower t.lower) := by
  apply Sub.ext
  intro i
  rw [Sub.lower_slot, Term.Sub.comp, Sub.lower_slot]
  exact Index.lower_subst _ _

def Body.lower : {n : Nat} → Body n → Tree (scope n)
  | _, .standard x => .host x.lower
  | _, .last x => .extra x.lower
  | _, .bind x b => .bind x.lower b.lower

def Body.subst : {n m : Nat} → Sub n m → Body n → Body m
  | _, _, s, .standard x => .standard (x.subst s)
  | _, _, s, .last x => .last (x.subst s)
  | _, _, s, .bind x b => .bind (x.subst s) (b.subst s.lift)

theorem Body.lower_subst (s : Sub n m) (b : Body n) :
    (b.subst s).lower = b.lower.subst s.lower := by
  induction b generalizing m with
  | standard x => exact congrArg Tree.host (x.lower_subst s)
  | last x => exact congrArg Tree.extra (x.lower_subst s)
  | bind x b ih =>
    simp only [subst, lower, Index.lower_subst, ih, Sub.lower_lift, Tree.subst]
    rfl

theorem Body.quotation (s : Sub n m) (b : Body n) :
    (b.subst s).lower.emit = Term.subst s.lower b.lower.emit := by
  rw [lower_subst, Tree.emit_subst]

theorem Body.execute (s : Sub n m) (b : Body n) (ρ : OpenPacket.Env (scope m))
    {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run denote
      ((compile (StackMachine.target Op denote) (Term.subst s.lower b.lower.emit)).code tail)
      (ρ, z) = (fields (b.lower.meaning (Term.Sub.pull denote s.lower ρ)), z) := by
  rw [← quotation, StackMachine.compile_correct, Tree.correct, lower_subst, Tree.meaning_subst]

theorem slot_injective {i j : Fin n} (h : slot i = slot j) : i = j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · cases h
    · cases h
    · exact congrArg Fin.succ (ih (Var.there.inj h))

theorem Index.lower_injective (x y : Index n) (h : x.lower = y.lower) : x = y := by
  induction x generalizing y with
  | var i =>
    cases y with
    | var j => exact congrArg Index.var (slot_injective (Term.var.inj h))
    | _ => cases h
  | succ x ih | twice x ih =>
    cases y <;> simp [Index.lower] at h
    all_goals exact congrArg _ (ih _ h)

theorem Body.lower_injective (b c : Body n) (h : b.lower = c.lower) : b = c := by
  induction b with
  | standard x | last x =>
    cases c <;> simp [lower] at h
    all_goals exact congrArg _ (Index.lower_injective _ _ h)
  | bind x b ih =>
    cases c <;> simp [lower] at h
    have h := Tree.bind.inj h
    exact congrArg₂ Body.bind (Index.lower_injective _ _ h.1) (ih _ h.2)

theorem Body.subst_comp (b : Body n) (s : Sub n m) (t : Sub m k) :
    (b.subst s).subst t = b.subst (s.comp t) := by
  apply Body.lower_injective
  rw [lower_subst, lower_subst, lower_subst, Sub.lower_comp, Tree.subst_comp]

private def emptyModel : {a b : Ty} → Op a b → Val Empty a → Val Empty b
  | _, _, .succ, x => x
  | _, _, .twice, x => x

/-- Even with arbitrary first-order lets and products this target
has no closed term denoting a ground value. -/
theorem no_zero (t : OpenPacket.Index []) : False := (eval emptyModel t ()).elim

end SquareKit.ContextualPacket
