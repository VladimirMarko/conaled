import SquareKit.Internal.Cubical.SmoothMatchAssignment

/-! Code-valued functions of a crisp argument. In a body, a contextual
variable denotes the corresponding function at the fresh argument. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
open CategoryTheory Limits IndexedTree Points StageFilling Mixed CodeTerm SectionSpace
universe u v
variable {α β : Type v} {V W : Names.{v}} {Γ : Context α V} {Δ : Context β W}
    {b : Ty α} {I J : Type v}

inductive CodeFunction (Γ : Context α V) (b : Ty α) (I : Type v) where
  | var (i : I)
  | lam (body : CodeTerm (extend Γ .crisp b) I)

namespace CodeFunction
variable {b' : Ty β} {P : I → Boundary (extend Γ .crisp b)}
    {Q : J → Boundary (extend Δ .crisp b')}
    {θ : Sub α β (More V .crisp) (More W .crisp)}
    {k : θ.Typed (extend Γ .crisp b) (extend Δ .crisp b')}

def body : CodeFunction Γ b I → CodeTerm (extend Γ .crisp b) I
  | .var i => .var i
  | .lam m => m

structure Replacement (P : I → Boundary (extend Γ .crisp b))
    (Q : J → Boundary (extend Δ .crisp b'))
    (k : θ.Typed (extend Γ .crisp b) (extend Δ .crisp b')) where
  value : I → CodeFunction Δ b' J
  typed : ∀ i, Boundary.Same ((value i).body.boundary Q) ((P i).subst k)

variable (r : Replacement P Q k)

def Replacement.under : Assignment P Q k := ⟨fun i => (r.value i).body, r.typed⟩

def subst : CodeFunction Γ b I → CodeFunction Δ b' J
  | .var i => r.value i
  | .lam m => .lam (m.subst r.under)

theorem body_subst (f : CodeFunction Γ b I) : (f.subst r).body = f.body.subst r.under := by
  cases f <;> rfl

theorem typed (f : CodeFunction Γ b I) :
    Boundary.Same ((f.subst r).body.boundary Q) ((f.body.boundary P).subst k) := by
  rw [body_subst]
  exact CodeTerm.typed r.under f.body

def Replacement.identity (P : I → Boundary (extend Γ .crisp b)) :
    Replacement P P (Boundary.identity _) where
  value := .var
  typed := (Assignment.identity P).typed

theorem unit (P : I → Boundary (extend Γ .crisp b)) (f : CodeFunction Γ b I) :
    f.subst (Replacement.identity P) = f := by
  cases f with
  | var => rfl
  | lam m => exact congrArg lam (CodeTerm.unit P m)

variable {γ : Type v} {Z : Names.{v}} {Θ : Context γ Z} {b'' : Ty γ} {M : Type v}
    {T : M → Boundary (extend Θ .crisp b'')}
    {τ : Sub β γ (More W .crisp) (More Z .crisp)}
    {g : τ.Typed (extend Δ .crisp b') (extend Θ .crisp b'')} (s : Replacement Q T g)

def Replacement.paste : Replacement P T (k.paste g) where
  value i := (r.value i).subst s
  typed i := by
    rw [body_subst]
    exact (r.under.paste s.under).typed i

theorem paste (f : CodeFunction Γ b I) :
    (f.subst r).subst s = f.subst (r.paste s) := by
  cases f with
  | var => rfl
  | lam m =>
    change lam ((m.subst r.under).subst s.under) = lam (m.subst (r.paste s).under)
    rw [CodeTerm.paste]
    have e : r.under.paste s.under = (r.paste s).under := by
      have t : (r.under.paste s.under).value = (r.paste s).under.value :=
        funext fun i => (body_subst s (r.value i)).symm
      generalize r.under.paste s.under = a at t ⊢
      generalize (r.paste s).under = c at t ⊢
      cases a; cases c; cases t; rfl
    rw [e]

variable (P) (f : CodeFunction Γ b I) {x : Raw α V .crisp} (t : HasType Γ x b)

def app := f.body.subst (Assignment.plug t P)

theorem app_typed :
    Boundary.Same ((f.app P t).boundary (fun i => (P i).subst t.plug))
      ((f.body.boundary P).subst t.plug) :=
  CodeTerm.typed (Assignment.plug t P) f.body

variable {F : FlatCodes.{u+1}} {K : Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : α → (K ⟶ F.codes)) (η : Env F ρ D Γ)
    (N : PathCode F)

abbrev family (c : Boundary (extend Γ .crisp b)) :=
  pullback.snd N.code.outerCode.display (argsAt _ _ (Binder.valuation F ρ D η b) c)

abbrev Values := ∀ i, Sections (productMap (Binder.forget F ρ D b) (family ρ D η N (P i)))

variable {P N} (R : Reflexivity N) (w : Values P ρ D η N)

def read : Maps N (pullback ρ (delta (Binder.project F D b))) I :=
  fun i => (unapply _ _ (w i)).val ≫ pullback.fst _ _

theorem valid : Valid _ _ (Binder.valuation F ρ D η b) P (read ρ D η w) := by
  intro i
  unfold read
  rw [Category.assoc, pullback.condition, ← Category.assoc,
    (unapply _ _ (w i)).property, Category.id_comp]

abbrev run :=
  CodeTerm.eval _ _ (Binder.valuation F ρ D η b) R (read ρ D η w) f.body

def graph : Sections (family ρ D η N (f.body.boundary P)) :=
  ⟨pullback.lift (f.run ρ D η R w) (𝟙 _)
    ((eval_over _ _ _ R _ (valid ρ D η w) f.body).trans (Category.id_comp _).symm),
    pullback.lift_snd _ _ _⟩

def denote := currySection (Binder.forget F ρ D b) _ (f.graph ρ D η R w)

theorem denote_var (i : I) : (var (Γ := Γ) (b := b) i).denote ρ D η R w = w i := by
  apply unapply_injective (Binder.forget F ρ D b) (family ρ D η N (P i))
  unfold denote
  refine (unapply_abstract _ _ (graph (.var i) ρ D η R w)).trans ?_
  apply Subtype.ext
  apply pullback.hom_ext
  · exact pullback.lift_fst _ _ _
  · exact (graph (.var i) ρ D η R w).property.trans (unapply _ _ (w i)).property.symm

def apply := applySection (Binder.forget F ρ D b) _ (f.denote ρ D η R w)
    (given ρ D η b t) ≫ pullback.fst _ _

theorem beta : f.apply t ρ D η R w = given ρ D η b t ≫ f.run ρ D η R w := by
  unfold apply denote
  rw [apply_curry, Category.assoc]
  exact congrArg (given ρ D η b t ≫ ·) (pullback.lift_fst _ _ _)

theorem application : f.apply t ρ D η R w =
    CodeTerm.eval ρ D η R (CodeElim.Body.atArgument ρ b η (read ρ D η w) t) (f.app P t) :=
  (f.beta t ρ D η R w).trans (CodeElim.Body.eval_plug ρ b P R η _ t f.body).symm

theorem apply_over : f.apply t ρ D η R w ≫ N.code.outerCode.display =
    argsAt ρ D η ((f.body.boundary P).subst t.plug) := by
  rw [application]
  exact (eval_over ρ D η R _ (CodeElim.Body.valid_at ρ b P η _ t (valid ρ D η w))
    (f.app P t)).trans (congr_args ρ D η (f.app_typed P t))

end CodeFunction
end SquareKit.Cubical.SmoothModes.Crisp.Syntax
