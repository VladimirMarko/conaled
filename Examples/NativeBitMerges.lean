import Examples.NativeBitQueries

/-! Checked substitutions identifying earlier variables, including below a dependent binder. -/
namespace SquareKit.NativeBit.Reflection.Telescope
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics
variable {V W : Type}

variable {G : Frame V} {H : Frame W}

def Binder.merge (a : Binder G) (v : V) (p : Old (term G.ctx (.var v) a.ty))
    (reads : ∀ f, G.env f v = a.choose f (f v)) : Action a.push G where
  name := Sum.elim (fun _ => v) id
  typed := by
    have h := TypedSubstitution.single (TypedSubstitution.fullProjectionStructural false) _ _ _ G.wf p
    have e : (Sum.elim (fun _ => Expr.var v) Expr.var : More V → PExpr V) =
        Expr.var ∘ Sum.elim (fun _ => v) id := by
      funext i
      cases i <;> rfl
    rw [e] at h
    exact h
  restrict f := by
    funext i
    cases i with
    | inl i => exact reads f
    | inr => rfl

def Binder.map (u : Action G H) (a : Binder G) : Binder H where
  ty := Expr.rename u.name a.ty
  formed := u.act (.type _) a.formed
  choose f b := a.choose (f ∘ u.name) b
  accepts f b := by rw [Algebra.rename, u.restrict]; exact a.accepts _ _

def Action.lift (u : Action G H) (a : Binder G) : Action a.push (a.map u).push where
  name := Sum.map id u.name
  typed := by
    have e : Expr.lift (n := 1) (Expr.var ∘ u.name : V → PExpr W) =
        Expr.var ∘ Sum.map id u.name := by
      funext i
      cases i <;> rfl
    have ty : Old (type H.ctx (Expr.subst (Expr.var ∘ u.name) a.ty)) := by
      rw [as_rename]
      exact (a.map u).formed
    have h := TypedSubstitution.lift (TypedSubstitution.fullProjectionStructural false) u.typed _ ty
    rw [as_rename, e] at h
    exact h
  restrict f := by
    funext i
    cases i with
    | inl => rfl
    | inr v => exact congrFun (u.restrict (f ∘ Sum.inr)) v

end SquareKit.NativeBit.Reflection.Telescope
