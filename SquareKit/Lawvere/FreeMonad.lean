import SquareKit.Lawvere.CanonicalPresentation
import SquareKit.Lawvere.MonadOperations

/-! The free term monad of an equational presentation, with arbitrary variables. -/
namespace SquareKit.Lawvere.Presentation
universe u v w z
variable (P : Presentation.{u})

abbrev FreeTerm (X : Type v) := FinitaryTerm P.Symbol P.arity X

/-- Equations are instantiated by arbitrary terms, including open terms. -/
inductive FreeEqual {X : Type v} : P.FreeTerm X → P.FreeTerm X → Prop
  | refl (t) : FreeEqual t t
  | symm {s t} : FreeEqual s t → FreeEqual t s
  | trans {r s t} : FreeEqual r s → FreeEqual s t → FreeEqual r t
  | node (op) {s t : Fin (P.arity op) → P.FreeTerm X} :
      (∀ i, FreeEqual (s i) (t i)) → FreeEqual (.node op s) (.node op t)
  | equation (e : P.Equation) (σ : Fin (P.variableCount e) → P.FreeTerm X) :
      FreeEqual ((P.lhs e).bind σ) ((P.rhs e).bind σ)

namespace FreeEqual
variable {P} {X : Type v} {Y : Type w}

theorem bind {s t : P.FreeTerm X} (h : P.FreeEqual s t) (f : X → P.FreeTerm Y) :
    P.FreeEqual (s.bind f) (t.bind f) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | node op _ ih => exact .node op ih
  | equation e σ =>
    simpa only [FinitaryTerm.bind_assoc] using
      (FreeEqual.equation (P := P) e (fun i => (σ i).bind f))

theorem bind_congr (t : P.FreeTerm X) (f g : X → P.FreeTerm Y)
    (h : ∀ x, P.FreeEqual (f x) (g x)) : P.FreeEqual (t.bind f) (t.bind g) := by
  induction t with
  | leaf x => exact h x
  | node op ts ih => exact .node op ih

theorem sound (A : P.EquationModel.{u,z}) (x : X → A.Carrier)
    {s t : P.FreeTerm X} (h : P.FreeEqual s t) :
    FinitaryTerm.fold A.operation x s = FinitaryTerm.fold A.operation x t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | node op _ ih => exact congrArg (A.operation op) (funext ih)
  | equation e σ =>
    simp only [FinitaryTerm.fold_bind]
    exact A.laws e _
end FreeEqual

def freeSetoid (X : Type v) : Setoid (P.FreeTerm X) where
  r := P.FreeEqual
  iseqv := ⟨FreeEqual.refl, FreeEqual.symm, FreeEqual.trans⟩

def Free (X : Type v) := Quotient (P.freeSetoid X)

namespace Free
variable {P} {X : Type v} {Y : Type w} {Z : Type z}

def mk (t : P.FreeTerm X) : P.Free X := Quotient.mk _ t

@[simp] theorem mk_out (q : P.Free X) : mk (Quotient.out q) = q := Quotient.out_eq q

noncomputable def bind (q : P.Free X) (f : X → P.Free Y) : P.Free Y :=
  Quotient.liftOn q (fun t => mk (t.bind (fun x => Quotient.out (f x))))
    (fun _ _ h => Quotient.sound (FreeEqual.bind h _))

def pure (x : X) : P.Free X := mk (.leaf x)

@[simp] theorem bind_mk (t : P.FreeTerm X) (f : X → P.Free Y) :
    bind (mk t) f = mk (t.bind (fun x => Quotient.out (f x))) := rfl

@[simp] theorem pure_bind (x : X) (f : X → P.Free Y) : bind (pure x) f = f x :=
  Quotient.out_eq (f x)

@[simp] theorem bind_pure (q : P.Free X) : bind q pure = q := by
  induction q using Quotient.inductionOn with
  | _ t =>
    change mk (t.bind (fun x => Quotient.out (pure (P := P) x))) = mk t
    calc
      _ = mk (t.bind FinitaryTerm.leaf) := Quotient.sound
        (FreeEqual.bind_congr t _ _ (fun x => Quotient.exact (mk_out (pure x))))
      _ = mk t := congrArg mk (FinitaryTerm.bind_leaf t)

theorem bind_assoc (q : P.Free X) (f : X → P.Free Y) (g : Y → P.Free Z) :
    bind (bind q f) g = bind q (fun x => bind (f x) g) := by
  induction q using Quotient.inductionOn with
  | _ t =>
    change mk ((t.bind (fun x => Quotient.out (f x))).bind
      (fun y => Quotient.out (g y))) =
      mk (t.bind (fun x => Quotient.out (bind (f x) g)))
    rw [FinitaryTerm.bind_assoc]
    apply Quotient.sound
    apply FreeEqual.bind_congr
    intro x
    have h := congrArg (fun q => bind q g) (mk_out (f x))
    exact @Quotient.exact _ (P.freeSetoid Z) _ _
      (h.trans (mk_out (bind (f x) g)).symm)

def eval (A : P.EquationModel.{u,z}) (x : X → A.Carrier) (q : P.Free X) : A.Carrier :=
  Quotient.liftOn q (FinitaryTerm.fold A.operation x)
    (fun _ _ h => FreeEqual.sound A x h)

@[simp] theorem eval_mk (A : P.EquationModel.{u,z}) (x : X → A.Carrier)
    (t : P.FreeTerm X) : eval A x (mk t) = FinitaryTerm.fold A.operation x t := rfl

@[simp] theorem eval_pure (A : P.EquationModel.{u,z}) (x : X → A.Carrier) (i : X) :
    eval A x (pure i) = x i := rfl

theorem eval_bind (A : P.EquationModel.{u,z}) (q : P.Free X)
    (f : X → P.Free Y) (x : Y → A.Carrier) :
    eval A x (bind q f) = eval A (fun i => eval A x (f i)) q := by
  induction q using Quotient.inductionOn with
  | _ t =>
    change FinitaryTerm.fold A.operation x (t.bind (fun i => Quotient.out (f i))) = _
    rw [FinitaryTerm.fold_bind]
    apply congrArg (fun y => FinitaryTerm.fold A.operation y t)
    funext i
    exact congrArg (eval A x) (mk_out (f i))

noncomputable def node (op : P.Symbol) (q : Fin (P.arity op) → P.Free X) : P.Free X :=
  mk (.node op (fun i => Quotient.out (q i)))

theorem node_mk (op : P.Symbol) (t : Fin (P.arity op) → P.FreeTerm X) :
    node op (fun i => mk (t i)) = mk (.node op t) :=
  Quotient.sound (.node op (fun i => Quotient.exact (mk_out (mk (t i)))))

theorem bind_node (op : P.Symbol) (q : Fin (P.arity op) → P.Free X)
    (f : X → P.Free Y) : bind (node op q) f = node op (fun i => bind (q i) f) := by
  apply Quotient.sound
  apply FreeEqual.node
  intro i
  have h := congrArg (fun q => bind q f) (mk_out (q i))
  exact @Quotient.exact _ (P.freeSetoid Y) _ _
    (h.trans (mk_out (bind (q i) f)).symm)

theorem eval_node (A : P.EquationModel.{u,z}) (x : X → A.Carrier)
    (op : P.Symbol) (q : Fin (P.arity op) → P.Free X) :
    eval A x (node op q) = A.operation op (fun i => eval A x (q i)) := by
  apply congrArg (A.operation op)
  funext i
  exact congrArg (eval A x) (mk_out (q i))

noncomputable instance : Monad (P.Free : Type v → Type (max u v)) where
  pure := pure
  bind := bind

noncomputable instance : LawfulMonad (P.Free : Type v → Type (max u v)) := LawfulMonad.mk' _
  (fun q => bind_pure q) (fun x f => pure_bind x f) (fun q f g => bind_assoc q f g)

end Free

noncomputable def monad : CategoryTheory.Monad (Type u) :=
  CategoryTheory.ofTypeMonad P.Free

end SquareKit.Lawvere.Presentation

namespace SquareKit.Lawvere.Presentation
universe u v w
variable (P : Presentation.{u})

theorem equal_iff_freeEqual {n} {s t : P.Term n} : P.Equal s t ↔ P.FreeEqual s t := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'
    | node op _ ih => exact .node op ih
    | equation e => simpa only [FinitaryTerm.bind_leaf] using
        (FreeEqual.equation (P := P) e FinitaryTerm.leaf)
    | subst _ σ ih => exact ih.bind σ
  · intro h
    induction h with
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'
    | node op _ ih => exact .node op ih
    | equation e σ => exact .subst (.equation e) σ

/-- The unrestricted free construction recovers the original finite-context quotient. -/
def finiteFreeEquiv (n : Nat) : P.Free (Fin n) ≃ P.operations.Op n where
  toFun := Quotient.map id (fun _ _ h => (P.equal_iff_freeEqual).mpr h)
  invFun := Quotient.map id (fun _ _ h => (P.equal_iff_freeEqual).mp h)
  left_inv q := by induction q using Quotient.inductionOn; rfl
  right_inv q := by induction q using Quotient.inductionOn; rfl

namespace Free
variable {P} {X : Type v} {Y : Type w}

noncomputable def rename (f : X → Y) (q : P.Free X) : P.Free Y :=
  bind q (fun x => pure (f x))

@[simp] theorem rename_pure (f : X → Y) (x : X) : rename f (pure (P := P) x) = pure (f x) :=
  pure_bind _ _

theorem rename_bind {Z : Type*} (f : Y → Z) (q : P.Free X) (g : X → P.Free Y) :
    rename f (bind q g) = bind q (fun x => rename f (g x)) := bind_assoc q g _

noncomputable def renameEquiv (e : X ≃ Y) : P.Free X ≃ P.Free Y where
  toFun := rename e
  invFun := rename e.symm
  left_inv q := by
    simp only [rename, bind_assoc, pure_bind, Equiv.symm_apply_apply]
    exact bind_pure q
  right_inv q := by
    simp only [rename, bind_assoc, pure_bind, Equiv.apply_symm_apply]
    exact bind_pure q
end Free

/-- The universe lift in native type monads changes no finite operations. -/
noncomputable def monadOperationsEquiv (n : Nat) :
    (TypeMonad.operations P.monad).Op n ≃ P.operations.Op n :=
  (Free.renameEquiv (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)).trans (P.finiteFreeEquiv n)

end SquareKit.Lawvere.Presentation

namespace SquareKit.Lawvere.Presentation
noncomputable section
universe u
variable (P : Presentation.{u})

theorem finiteFreeEquiv_bind {m n} (q : P.Free (Fin n)) (f : Fin n → P.Free (Fin m)) :
    P.finiteFreeEquiv m (Free.bind q f) =
      P.operations.subst (P.finiteFreeEquiv n q) (fun i => P.finiteFreeEquiv m (f i)) := by
  induction q using Quotient.inductionOn with
  | _ t =>
    apply Quotient.sound
    apply P.bind_congr
    intro i
    apply (P.equal_iff_freeEqual).mpr
    apply @Quotient.exact _ (P.freeSetoid (Fin m))
    have h := (P.finiteFreeEquiv m).left_inv (f i)
    change Free.mk (Quotient.out (f i)) = Free.mk (Quotient.out (P.finiteFreeEquiv m (f i)))
    rw [Free.mk_out]
    exact h.symm.trans (congrArg (P.finiteFreeEquiv m).symm
      (Quotient.out_eq (P.finiteFreeEquiv m (f i)))).symm

theorem monad_bind {X Y : Type u} (q : P.Free X) (f : X → P.Free Y) :
    TypeMonad.bind P.monad q f = Free.bind q f := by
  change Free.bind (Free.bind q (fun x => Free.pure (f x))) id = _
  simp only [Free.bind_assoc, Free.pure_bind, id_eq]

def monadOperationsMap : (TypeMonad.operations P.monad).Map P.operations where
  map {n} := P.monadOperationsEquiv n
  map_var i := by
    change P.finiteFreeEquiv _ (Free.rename ULift.down (Free.pure (ULift.up i))) = _
    rw [Free.rename_pure]
    rfl
  map_subst {m n} q f := by
    change P.Free (ULift.{u} (Fin n)) at q
    change Fin n → P.Free (ULift.{u} (Fin m)) at f
    change P.finiteFreeEquiv m (Free.rename ULift.down
      (TypeMonad.bind P.monad q (fun i => f i.down))) = _
    rw [P.monad_bind, Free.rename_bind]
    change _ = P.operations.subst
      (P.finiteFreeEquiv n (Free.rename ULift.down q))
      (fun i => P.finiteFreeEquiv m (Free.rename ULift.down (f i)))
    rw [← P.finiteFreeEquiv_bind]
    congr 1
    simp only [Free.rename, Free.bind_assoc, Free.pure_bind]

end
end SquareKit.Lawvere.Presentation

namespace SquareKit.Lawvere.Operations.Map
universe u v
variable {O : Operations.{u}} {R : Operations.{v}}

/-- Inverting an aritywise bijection retains both clone laws. -/
noncomputable def inverse (F : O.Map R) (h : ∀ n, Function.Bijective (@F.map n)) : R.Map O where
  map {n} := (Equiv.ofBijective (@F.map n) (h n)).symm
  map_var {n} i := by
    apply (h n).1
    exact ((Equiv.ofBijective (@F.map n) (h n)).apply_symm_apply _).trans
      (F.map_var i).symm
  map_subst {m n} t σ := by
    apply (h m).1
    rw [F.map_subst]
    change (Equiv.ofBijective (@F.map m) (h m)) _ =
      R.subst ((Equiv.ofBijective (@F.map n) (h n)) _)
      (fun i => (Equiv.ofBijective (@F.map m) (h m)) _)
    simp only [Equiv.apply_symm_apply]
end SquareKit.Lawvere.Operations.Map

namespace SquareKit.Lawvere.Operations
universe u
variable (O : Operations.{u})

noncomputable def freeMonad : CategoryTheory.Monad (Type u) := O.canonicalPresentation.monad

noncomputable def freeMonadRecovery : (TypeMonad.operations O.freeMonad).Map O :=
  O.canonicalPresentation.monadOperationsMap.comp O.decode

noncomputable def freeMonadOperationsEquiv (n : Nat) :
    (TypeMonad.operations O.freeMonad).Op n ≃ O.Op n where
  toFun := O.freeMonadRecovery.map
  invFun t := (O.canonicalPresentation.monadOperationsEquiv n).symm (O.encode.map t)
  left_inv t := by
    change (O.canonicalPresentation.monadOperationsEquiv n).symm
      (O.encode.map (O.decode.map (O.canonicalPresentation.monadOperationsEquiv n t))) = t
    rw [show O.encode.map (O.decode.map (O.canonicalPresentation.monadOperationsEquiv n t)) =
      O.canonicalPresentation.monadOperationsEquiv n t from
      congrArg (fun F : O.canonicalPresentation.operations.Map _ => F.map _) O.encode_decode]
    exact Equiv.symm_apply_apply _ t
  right_inv t := by
    change O.decode.map (O.canonicalPresentation.monadOperationsEquiv n
      ((O.canonicalPresentation.monadOperationsEquiv n).symm (O.encode.map t))) = t
    rw [Equiv.apply_symm_apply, decode_encode]

noncomputable def freeMonadRecoveryInverse : O.Map (TypeMonad.operations O.freeMonad) :=
  O.freeMonadRecovery.inverse (fun n => (O.freeMonadOperationsEquiv n).bijective)

end SquareKit.Lawvere.Operations
