import SquareKit.Lawvere.Quotients
import SquareKit.Lawvere.Restriction

/-! Closed equation systems of a fixed clone, their quotient theories and separating free algebras. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.Lawvere.Operations
open CategoryTheory
universe u v w

/-- Raw equations have no closure requirements. -/
abbrev Equations (O : Operations.{u}) := ∀ n, O.Op n → O.Op n → Prop

/-- Equivalence at each arity, closed under substitution in both the operation and its arguments. -/
structure Extension (O : Operations.{u}) where
  setoid : ∀ n, Setoid (O.Op n)
  subst : ∀ {m n} {s t : O.Op n} {σ τ : Fin n → O.Op m},
    (setoid n).r s t → (∀ i, (setoid m).r (σ i) (τ i)) →
    (setoid m).r (O.subst s σ) (O.subst t τ)

namespace Extension
variable {O : Operations.{u}}

abbrev Rel (c : Extension O) {n} : O.Op n → O.Op n → Prop := (c.setoid n).r

theorem setoid_injective : Function.Injective (setoid (O := O)) := by
  intro c d h
  cases c; cases d; cases h; rfl

@[ext] theorem ext {c d : Extension O} (h : ∀ n (s t : O.Op n), c.Rel s t ↔ d.Rel s t) : c = d :=
  setoid_injective (funext (fun n => Setoid.ext (h n)))

instance : PartialOrder (Extension O) := PartialOrder.lift setoid setoid_injective

instance : InfSet (Extension O) where
  sInf C :=
    { setoid n := sInf ((fun c : Extension O => c.setoid n) '' C)
      subst := by
        intro m n s t σ τ h hστ d hd
        obtain ⟨d, hd, rfl⟩ := hd
        exact d.subst (h (d.setoid n) ⟨d, hd, rfl⟩)
          (fun i => hστ i (d.setoid m) ⟨d, hd, rfl⟩) }

instance : CompleteLattice (Extension O) := completeLatticeOfInf _ (fun C =>
  ⟨fun c hc n s t h => h (c.setoid n) ⟨c, hc, rfl⟩,
   fun c hc n s t h d hd => by
     obtain ⟨d, hd, rfl⟩ := hd
     exact hc hd n h⟩)

@[simp] theorem sInf_rel (C : Set (Extension O)) {n} (s t : O.Op n) :
    (sInf C).Rel s t ↔ ∀ c ∈ C, c.Rel s t := by
  constructor
  · intro h c hc; exact h (c.setoid n) ⟨c, hc, rfl⟩
  · rintro h d ⟨c, hc, rfl⟩; exact h c hc

/-- Deductive closure is intersection of all substitution congruences containing the raw equations. -/
def closure (R : Equations O) : Extension O := sInf {c | ∀ n s t, R n s t → c.Rel s t}

theorem subset_closure (R : Equations O) {n s t} (h : R n s t) : (closure R).Rel s t :=
  (sInf_rel _ _ _).2 (fun _ hc => hc n s t h)

@[simp] theorem closure_le (R : Equations O) (c : Extension O) :
    closure R ≤ c ↔ ∀ n s t, R n s t → c.Rel s t :=
  ⟨fun h n _ _ hr => h n (subset_closure R hr), fun h => sInf_le h⟩

theorem sSup_eq_closure (C : Set (Extension O)) :
    sSup C = closure (fun _ s t => ∃ c ∈ C, c.Rel s t) := by
  apply le_antisymm
  · exact sSup_le (fun c hc n _ _ h => subset_closure _ ⟨c, hc, h⟩)
  · exact (closure_le _ _).2 (fun n _ _ ⟨c, hc, h⟩ => le_sSup hc n h)

def diagonal (O : Operations.{u}) : Extension O where
  setoid _ := ⊥
  subst h hστ := by cases h; rw [funext hστ]

@[simp] theorem bot_rel {n} (s t : O.Op n) : (⊥ : Extension O).Rel s t ↔ s = t :=
  ⟨fun h => (bot_le : (⊥ : Extension O) ≤ diagonal O) n h,
   fun h => h ▸ ((⊥ : Extension O).setoid n).refl s⟩

/-- Satisfaction permits empty carriers and includes equations in zero variables. -/
def Satisfies (c : Extension O) (A : O.Algebra.{u,w}) : Prop :=
  ∀ n (s t : O.Op n), c.Rel s t → ∀ x : Fin n → A.Carrier, A.act s x = A.act t x

/-- The equations valid in an algebra are deductively closed. -/
def valid (A : O.Algebra.{u,w}) : Extension O where
  setoid n := Setoid.ker (fun t : O.Op n => A.act t)
  subst := by
    intro m n s t σ τ h hστ
    funext x
    change A.act (O.subst s σ) x = A.act (O.subst t τ) x
    change A.act s = A.act t at h
    rw [A.subst_act, A.subst_act, h]
    exact congrArg (A.act t) (funext (fun i => congrFun (hστ i) x))

theorem satisfies_iff_le_valid (c : Extension O) (A : O.Algebra.{u,w}) :
    c.Satisfies A ↔ c ≤ valid A :=
  ⟨fun h n s t hr => funext (h n s t hr), fun h n _ _ hr x => congrFun (h n hr) x⟩

theorem satisfies_closure (R : Equations O) (A : O.Algebra.{u,w}) :
    (closure R).Satisfies A ↔ ∀ n s t, R n s t → ∀ x, A.act s x = A.act t x := by
  rw [satisfies_iff_le_valid, closure_le]
  constructor
  · intro h n s t hr x; exact congrFun (h n s t hr) x
  · intro h n s t hr; exact funext (h n s t hr)

/-- The free algebra on a finite set is the corresponding operation sort. -/
abbrev free (O : Operations.{u}) (n : Nat) : O.Algebra.{u,u} where
  Carrier := O.Op n
  act := O.subst
  var_act := O.var_subst
  subst_act := O.subst_assoc

/-- Evaluation is the unique map from the finite free algebra extending its generator tuple. -/
def freeLift (A : O.Algebra.{u,u}) {n} (x : Fin n → A.Carrier) : free O n ⟶ A where
  toFun t := A.act t x
  map_act t σ := A.subst_act t σ x

@[simp] theorem freeLift_var (A : O.Algebra.{u,u}) {n} (x : Fin n → A.Carrier) (i : Fin n) :
    (freeLift A x).toFun (O.var i) = x i := A.var_act i x

theorem freeLift_unique (A : O.Algebra.{u,u}) {n} (x : Fin n → A.Carrier)
    (f : free O n ⟶ A) (h : ∀ i, f.toFun (O.var i) = x i) : f = freeLift A x := by
  apply Algebra.Hom.ext
  funext t
  change f.toFun t = A.act t x
  have he := f.map_act t O.var
  change f.toFun (O.subst t O.var) = A.act t (fun i => f.toFun (O.var i)) at he
  simpa only [O.subst_var, funext h] using he

/-- Each closed equation system is a congruence on every finite free algebra. -/
def freeCongruence (c : Extension O) (n : Nat) : Algebra.Congruence (free O n) where
  toSetoid := c.setoid n
  compatible t _ _ h := c.subst ((c.setoid _).refl t) h

def freeQuotient (c : Extension O) (n : Nat) : O.Algebra.{u,u} := (c.freeCongruence n).quotient

theorem freeQuotient_satisfies (c : Extension O) (n : Nat) : c.Satisfies (c.freeQuotient n) := by
  intro m s t h x
  induction x using Quotient.induction_on_fintype_pi with
  | _ x =>
    change (c.freeCongruence n).quotient.act s (fun i => Quotient.mk _ (x i)) =
      (c.freeCongruence n).quotient.act t (fun i => Quotient.mk _ (x i))
    exact ((c.freeCongruence n).quotient_act_mk s x).trans
      ((Quotient.sound (c.subst h (fun i => (c.setoid n).refl (x i)))).trans
        ((c.freeCongruence n).quotient_act_mk t x).symm)

/-- The generic tuple in the quotient free algebra detects precisely the closed equations. -/
theorem freeQuotient_separates (c : Extension O) {n} (s t : O.Op n) :
    (c.freeQuotient n).act s (fun i => Quotient.mk _ (O.var i)) =
      (c.freeQuotient n).act t (fun i => Quotient.mk _ (O.var i)) ↔ c.Rel s t := by
  have eval (r : O.Op n) :
      (c.freeQuotient n).act r (fun i => Quotient.mk _ (O.var i)) =
        Quotient.mk (c.setoid n) r :=
    ((c.freeCongruence n).quotient_act_mk r O.var).trans
      (congrArg (Quotient.mk (c.setoid n)) (O.subst_var r))
  exact (congrArg₂ Eq (eval s) (eval t)) ▸ Quotient.eq

/-- Completeness uses actual quotient free models in the operation universe. -/
theorem complete (c : Extension O) {n} (s t : O.Op n) :
    c.Rel s t ↔ ∀ A : O.Algebra.{u,u}, c.Satisfies A → ∀ x, A.act s x = A.act t x := by
  constructor
  · intro h A hA x; exact hA n s t h x
  · intro h
    exact (c.freeQuotient_separates s t).1 (h _ (c.freeQuotient_satisfies n) _)

/-- Quotient operations; the simultaneous substitution is independent of representatives. -/
noncomputable def quotient (c : Extension O) : Operations.{u} where
  Op n := Quotient (c.setoid n)
  var i := Quotient.mk _ (O.var i)
  subst t σ := Quotient.liftOn t (fun s => Quotient.mk _ (O.subst s (fun i => (σ i).out)))
    (fun s t h => Quotient.sound (c.subst h (fun i => (c.setoid _).refl _)))
  var_subst i σ := by
    change Quotient.mk _ (O.subst (O.var i) _) = σ i
    rw [O.var_subst]; exact Quotient.out_eq (σ i)
  subst_var t := by
    induction t using Quotient.inductionOn with
    | _ t =>
      apply Quotient.sound
      have h := c.subst ((c.setoid _).refl t)
        (fun i => Quotient.exact (Quotient.out_eq (Quotient.mk (c.setoid _) (O.var i))))
      simpa only [O.subst_var] using h
  subst_assoc t σ τ := by
    induction t using Quotient.inductionOn with
    | _ t =>
      apply Quotient.sound
      rw [O.subst_assoc]
      apply c.subst ((c.setoid _).refl t)
      intro i
      have he : (σ i).liftOn (fun s => Quotient.mk (c.setoid _) (O.subst s (fun j => (τ j).out)))
          (fun s t h => Quotient.sound (c.subst h (fun j => (c.setoid _).refl _))) =
          Quotient.mk (c.setoid _) (O.subst (σ i).out (fun j => (τ j).out)) := by
        conv_lhs => rw [← Quotient.out_eq (σ i)]
        rfl
      dsimp only
      rw [he]
      exact (c.setoid _).symm (Quotient.exact (Quotient.out_eq _))

noncomputable def projection (c : Extension O) : O.Map c.quotient where
  map := Quotient.mk _
  map_var _ := rfl
  map_subst t σ := Quotient.sound (c.subst ((c.setoid _).refl t)
    (fun i => (c.setoid _).symm (Quotient.exact (Quotient.out_eq (Quotient.mk (c.setoid _) (σ i))))))

@[simp] theorem projection_eq (c : Extension O) {n} (s t : O.Op n) :
    c.projection.map s = c.projection.map t ↔ c.Rel s t := Quotient.eq

/-- The projection is generator-preserving and preserves all finite products. -/
noncomputable def theoryProjection (c : Extension O) : Hom O.theory c.quotient.theory :=
  c.projection.theoryHom

/-- Universal descent to another clone, with no quotient data supplied by the caller. -/
noncomputable def lift (c : Extension O) {P : Operations.{v}} (F : O.Map P)
    (h : ∀ n (s t : O.Op n), c.Rel s t → F.map s = F.map t) : c.quotient.Map P where
  map t := Quotient.liftOn t F.map (h _)
  map_var := F.map_var
  map_subst t σ := by
    induction t using Quotient.inductionOn with
    | _ t =>
      change F.map (O.subst t _) = _
      rw [F.map_subst]
      congr 1
      funext i
      exact congrArg (fun q => Quotient.liftOn q F.map (h _)) (Quotient.out_eq (σ i))

@[simp] theorem projection_lift (c : Extension O) {P : Operations.{v}} (F : O.Map P)
    (h : ∀ n (s t : O.Op n), c.Rel s t → F.map s = F.map t) : c.projection.comp (c.lift F h) = F := rfl

theorem lift_unique (c : Extension O) {P : Operations.{v}} (F : O.Map P)
    (h : ∀ n (s t : O.Op n), c.Rel s t → F.map s = F.map t) (G : c.quotient.Map P)
    (hg : c.projection.comp G = F) : G = c.lift F h := by
  apply Map.ext
  intro n t
  induction t using Quotient.inductionOn with
  | _ t => exact congrArg (fun f : O.Map P => f.map t) hg

/-- Descent also targets a nonskeletal theory, via its existing finite-power normalization. -/
noncomputable def categoricalLift (c : Extension O) {T : Theory.{v,w}}
    (F : Hom O.theory T)
    (h : ∀ n (s t : O.Op n), c.Rel s t → (operationMap F).map s = (operationMap F).map t) :
    Hom c.quotient.theory T :=
  Hom.comp (c.lift (operationMap F) h).theoryHom T.skeletonHom

noncomputable def categoricalFactorization (c : Extension O) {T : Theory.{v,w}}
    (F : Hom O.theory T)
    (h : ∀ n (s t : O.Op n), c.Rel s t → (operationMap F).map s = (operationMap F).map t) :
    F.toFunctor ≅ c.projection.toFunctor ⋙ (c.categoricalLift F h).toFunctor :=
  normalizationIso F

/-- Uniqueness is up to the normalized natural isomorphism in a nonskeletal target. -/
noncomputable def categoricalUnique (c : Extension O) {T : Theory.{v,w}}
    (F : Hom O.theory T)
    (h : ∀ n (s t : O.Op n), c.Rel s t → (operationMap F).map s = (operationMap F).map t)
    (G : Hom c.quotient.theory T)
    (hg : c.projection.comp (operationMap G) = operationMap F) :
    G.toFunctor ≅ (c.categoricalLift F h).toFunctor :=
  normalizationIso G ≪≫ eqToIso (congrArg
    (fun φ : c.quotient.Map T.operations => φ.toFunctor ⋙ T.skeletonFunctor)
    (c.lift_unique (operationMap F) h (operationMap G) hg))

/-- The generated extension of one equation, retaining its arity. -/
def generated {n} (s t : O.Op n) : Extension O :=
  closure (fun m a b => ∃ h : n = m, h ▸ s = a ∧ h ▸ t = b)

theorem generating_rel {n} (s t : O.Op n) : (generated s t).Rel s t :=
  subset_closure _ ⟨rfl, rfl, rfl⟩

theorem satisfies_generated {n} (s t : O.Op n) (A : O.Algebra.{u,w}) :
    (generated s t).Satisfies A ↔ ∀ x, A.act s x = A.act t x := by
  rw [generated, satisfies_closure]
  constructor
  · intro h x; exact h n s t ⟨rfl, rfl, rfl⟩ x
  · rintro h m a b ⟨rfl, rfl, rfl⟩ x; exact h x

end Extension
end SquareKit.Lawvere.Operations
