import SquareKit.Internal.CoreTyping

/-! Change universe arguments and constant references without changing term binders.
Structural level substitution preserves typing in the bounded core.
A general replacement of symbols carries no such guarantee. -/
namespace SquareKit.Internal.CoreSyntax

structure Symbols where
  sort : Lean.Level → Lean.Level
  atom : Lean.Name → List Lean.Level → Lean.Name × List Lean.Level

def Symbols.universes (f : Lean.Level → Lean.Level) : Symbols :=
  ⟨f, fun name us => (name, us.map f)⟩

def Symbols.comp (g f : Symbols) : Symbols :=
  ⟨g.sort ∘ f.sort, fun n us => g.atom (f.atom n us).1 (f.atom n us).2⟩

def Expr.mapSymbols (f : Symbols) : Expr → Expr
  | .bvar n => .bvar n
  | .sort u => .sort (f.sort u)
  | .const c us => .const (f.atom c us).1 (f.atom c us).2
  | .app x y => .app (x.mapSymbols f) (y.mapSymbols f)
  | .lam x y => .lam (x.mapSymbols f) (y.mapSymbols f)
  | .all x y => .all (x.mapSymbols f) (y.mapSymbols f)

theorem Expr.mapSymbols_rename (t : Expr) (f : Symbols) (r : Nat → Nat) :
    (t.rename r).mapSymbols f = (t.mapSymbols f).rename r := by
  induction t generalizing r <;> simp_all only [rename, mapSymbols]

theorem Expr.mapSymbols_subst (t : Expr) (f : Symbols) (σ : Nat → Expr) :
    (t.subst σ).mapSymbols f = (t.mapSymbols f).subst (fun n => (σ n).mapSymbols f) := by
  induction t generalizing σ with
  | bvar | sort | const => rfl
  | app _ _ a b => simp only [subst, mapSymbols, a, b]
  | lam _ _ a b | all _ _ a b =>
    have step : (fun n => (liftSub σ n).mapSymbols f) =
        liftSub (fun n => (σ n).mapSymbols f) := by
      funext n
      cases n <;> simp only [liftSub, shift, mapSymbols, mapSymbols_rename]
    simp only [subst, mapSymbols, a, b, step]

theorem Expr.mapSymbols_id (t : Expr) : t.mapSymbols (Symbols.universes id) = t := by
  induction t <;> simp_all [mapSymbols, Symbols.universes]

theorem Expr.mapSymbols_comp (t : Expr) (g f : Symbols) :
    (t.mapSymbols f).mapSymbols g =
      t.mapSymbols (g.comp f) := by
  induction t <;> simp_all only [Symbols.comp, mapSymbols, Function.comp_apply]

theorem mapSymbols_instantiate (b a : Expr) (f : Symbols) :
    (instantiate b a).mapSymbols f = instantiate (b.mapSymbols f) (a.mapSymbols f) := by
  unfold instantiate
  rw [Expr.mapSymbols_subst]
  apply congrArg (b.mapSymbols f).subst
  funext i
  cases i <;> rfl

open Lean (Name Level)

/-- Simultaneous, structural replacement. In particular, retain the raw imax
constructor used by the pi rule, even when its new arguments simplify. -/
def replaceParams (ρ : Name → Level) : Level → Level
  | .zero => .zero
  | .succ u => .succ (replaceParams ρ u)
  | .max u v => .max (replaceParams ρ u) (replaceParams ρ v)
  | .imax u v => .imax (replaceParams ρ u) (replaceParams ρ v)
  | .param n => ρ n
  | .mvar i => .mvar i

theorem Lookup.mapSymbols (s : Symbols) (h : Lookup Γ n a) :
    Lookup (Γ.map (Expr.mapSymbols s)) n (a.mapSymbols s) := by
  induction h with
  | zero => rw [Expr.shift, Expr.mapSymbols_rename]; exact .zero
  | succ _ ih => rw [Expr.shift, Expr.mapSymbols_rename]; exact .succ ih

theorem HasType.replaceLevels (ρ : Name → Level) (h : HasType Γ x a) :
    let s := Symbols.universes (replaceParams ρ)
    HasType (Γ.map (Expr.mapSymbols s)) (x.mapSymbols s) (a.mapSymbols s) := by
  induction h with
  | var h => exact .var (h.mapSymbols _)
  | sort => exact .sort
  | weaken _ ih =>
    dsimp only
    simp only [Expr.shift, Expr.mapSymbols_rename]
    exact .weaken ih
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j
  | app _ _ i j => dsimp only; rw [mapSymbols_instantiate]; exact .app i j
  | eq_type _ _ _ i j k => exact .eq_type i j k
  | and_type _ _ i j => exact .and_type i j
  | exists_type _ _ i j => exact .exists_type i j
  | and_left _ _ _ i j k => exact .and_left i j k
  | and_right _ _ _ i j k => exact .and_right i j k
  | and_intro _ _ _ _ i j k l => exact .and_intro i j k l
  | eq_refl _ _ i j => exact .eq_refl i j
  | eq_symm _ _ _ _ i j k l => exact .eq_symm i j k l
  | eq_trans _ _ _ _ _ _ i j k l m n => exact .eq_trans i j k l m n
  | congrArg _ _ _ _ _ _ i j k l m n =>
    dsimp only [Expr.mapSymbols, Expr.shift] at m
    rw [Expr.mapSymbols_rename] at m
    exact .congrArg i j k l m n
  | exists_intro _ _ _ _ i j k l =>
    dsimp only at l
    rw [mapSymbols_instantiate] at l
    exact .exists_intro i j k l
  | exists_elim _ _ _ _ _ i j k l m =>
    dsimp only [Expr.shift] at m
    simp only [Expr.mapSymbols_rename] at m
    exact .exists_elim i j k l m

end SquareKit.Internal.CoreSyntax
