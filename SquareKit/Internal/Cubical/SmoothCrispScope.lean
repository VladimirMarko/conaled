import SquareKit.Internal.Cubical.SmoothCrispSyntax

/-! Extend either zone by a variable. Substitution lifts through the
extension and commutes with instantiation of the bound variable. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
open CategoryTheory Limits IndexedTree Points StageFilling Flat.Source
universe v
variable {α β : Type v} {V W : Names.{v}} {i j : Zone} {a b : Ty α}
    {σ : Sub α β V W} {Γ : Context α V} {Δ : Context β W} {x : Raw α V i}

inductive More (V : Names.{v}) (j : Zone) : Names.{v} where
  | old {i : Zone} : V i → More V j i
  | fresh : More V j j

def extend (Γ : Context α V) (j : Zone) (a : Ty α) : Context α (More V j)
  | _, .old x => Γ _ x
  | _, .fresh => a

def wk (j : Zone) : Sub α α V (More V j) :=
  ⟨Ty.var, fun _ y => .var (.old y)⟩

def HasType.wk (t : HasType Γ x a) (j : Zone) (b : Ty α) :
    HasType (extend Γ j b) (x.subst (Syntax.wk j)) a := by
  have h : (Syntax.wk j).Typed Γ (extend Γ j b) := by
    intro i x
    change HasType _ _ ((Γ i x).subst Ty.var)
    rw [Ty.unit]
    exact HasType.var (Γ := extend Γ j b) (.old x)
  have v := t.subst h
  change HasType _ _ (a.subst Ty.var) at v
  rwa [Ty.unit] at v

def Sub.lift (σ : Sub α β V W) (j : Zone) : Sub α β (More V j) (More W j) where
  types := σ.types
  terms
    | _, .old x => (σ.terms _ x).subst (wk j)
    | _, .fresh => .var .fresh

def Sub.Typed.lift (h : σ.Typed Γ Δ) (j : Zone) (a : Ty α) :
    (σ.lift j).Typed (extend Γ j a) (extend Δ j (a.subst σ.types)) := by
  intro i x
  cases x with
  | old y => exact (h _ y).wk j _
  | fresh => exact HasType.var (Γ := extend Δ j (a.subst σ.types)) .fresh

def plug (x : Raw α V j) : Sub α α (More V j) V where
  types := Ty.var
  terms
    | _, .old y => .var y
    | _, .fresh => x

def HasType.plug (t : HasType Γ x a) :
    (Syntax.plug x).Typed (extend Γ i a) Γ := by
  intro k y
  change HasType _ _ ((extend Γ i a k y).subst Ty.var)
  rw [Ty.unit]
  cases y with
  | old z => exact HasType.var z
  | fresh => exact t

theorem Raw.wk_plug (x : Raw α V i) (y : Raw α V j) :
    (x.subst (wk j)).subst (plug y) = x := by
  rw [paste]
  exact x.unit

theorem Raw.lift_wk (x : Raw α V i) (j : Zone) (σ : Sub α β V W) :
    (x.subst (wk j)).subst (σ.lift j) = (x.subst σ).subst (wk j) := by
  rw [paste, paste]
  have t : (wk j).thenSub (σ.lift j) = σ.thenSub (wk j) := by
    have k : (fun x => (σ.types x).subst Ty.var) = σ.types := funext fun _ => Ty.unit _
    unfold Sub.thenSub
    change Sub.mk σ.types _ = Sub.mk (fun x => (σ.types x).subst Ty.var) _
    rw [k]
    rfl
  rw [t]

theorem Sub.ext (s t : Sub α β V W) (e : s.types = t.types)
    (h : ∀ i x, s.terms i x = t.terms i x) : s = t := by
  cases s
  cases t
  exact congrArg₂ Sub.mk e (funext fun i => funext (h i))

theorem Raw.lift_plug (x : Raw α (More V j) i) (y : Raw α V j) (σ : Sub α β V W) :
    (x.subst (σ.lift j)).subst (plug (y.subst σ)) = (x.subst (plug y)).subst σ := by
  rw [paste, paste]
  apply congrArg (fun s => x.subst s)
  apply Sub.ext
  · exact funext fun _ => Ty.unit _
  · intro k z
    cases z with
    | old w => exact Raw.wk_plug _ _
    | fresh => rfl

theorem Sub.lift_paste {ι : Type v} {Z : Names.{v}} (σ : Sub α β V W) (τ : Sub β ι W Z) :
    (σ.lift j).thenSub (τ.lift j) = (σ.thenSub τ).lift j := by
  apply Sub.ext
  · rfl
  intro k z
  cases z with
  | old w => exact Raw.lift_wk _ _ _
  | fresh => rfl

def Raw.shape {i : Zone} : Raw α V i → Shape
  | .var _ => .var i
  | .box x => .box x.shape
  | .weaken x => x.shape
  | .counit _ x => .counit x.shape

theorem Raw.legal (x : Raw α V i) (h : i = .crisp) : x.shape.legal := by
  induction x <;> simp_all [shape, Shape.legal]

theorem Raw.no_ordinary (x : Raw α V i) :
    x.shape ≠ .box (.var .ordinary) := by
  induction x with
  | box x =>
    intro e
    have k := x.legal rfl
    rw [Shape.box.inj e] at k
    cases k
  | weaken _ ih => exact ih
  | _ => simp [shape]

end SquareKit.Cubical.SmoothModes.Crisp.Syntax
