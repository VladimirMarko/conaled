import SquareKit.SheafFunction
import SquareKit.AmbientSubstitution

/-! The supported compiler's environment-first operations from ordinary sheaf functions. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SquareKit.SheafCompiler
open CategoryTheory Limits
open SheafRelation
universe u v
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
abbrev Ambient := Sheaf J (Type (max u v))
abbrev ops : CategoryOps (Ambient J) := ofCategory _
variable {J}

def terminal : TerminalOps (ops J) where
  unit := ⊤_ Ambient J
  terminal := terminal.from _

def products : ProductOps (ops J) where
  prod := product
  fst := SheafRelation.fst _ _
  snd := SheafRelation.snd _ _
  pair := lift

/-- Exchange argument-first sheaf products and environment-first compiler products. -/
def flip (A B : Ambient J) : product A B ⟶ product B A :=
  lift (SheafRelation.snd A B) (SheafRelation.fst A B)

@[simp, reassoc] theorem flip_flip (A B : Ambient J) : flip A B ≫ flip B A = 𝟙 _ := by
  ext U x
  rfl

def closed : ClosedOps (ops J) products where
  exp := SheafFunction.exponential
  evaluation := flip _ _ ≫ SheafFunction.evaluation _ _
  curry f := SheafFunction.curry (flip _ _ ≫ f)

theorem product_laws : ProductLaws (equality (ops J)) products where
  fst_pair f g := by dsimp [equality, ops, ofCategory]; ext U x; rfl
  snd_pair f g := by dsimp [equality, ops, ofCategory]; ext U x; rfl
  pair_eta f := by dsimp [equality, ops, ofCategory]; ext U x; rfl

theorem terminal_laws : TerminalLaws (equality (ops J)) terminal where
  unique _f := terminal.hom_ext _ _

/-- The comparison with the existing sheaf uncurrying includes the product symmetry. -/
theorem uncurry_comparison {X A B : Ambient J} (f : X ⟶ closed.exp A B) :
    closed.uncurry f = flip X A ≫ SheafFunction.uncurry f := by
  rw [SheafFunction.uncurry_evaluation]
  change lift (SheafRelation.fst X A ≫ f) (SheafRelation.snd X A) ≫
      flip _ _ ≫ SheafFunction.evaluation A B = _
  rw [← Category.assoc, ← Category.assoc]
  congr 1

theorem closed_beta {X A B : Ambient J} (f : product X A ⟶ B) :
    closed.uncurry (closed.curry f) = f := by
  rw [uncurry_comparison]
  change flip X A ≫ SheafFunction.uncurry (SheafFunction.curry (flip A X ≫ f)) = f
  rw [SheafFunction.beta, ← Category.assoc, flip_flip, Category.id_comp]

theorem closed_eta {X A B : Ambient J} (f : X ⟶ closed.exp A B) :
    closed.curry (closed.uncurry f) = f := by
  change SheafFunction.curry (flip A X ≫ closed.uncurry f) = f
  rw [uncurry_comparison, ← Category.assoc, flip_flip, Category.id_comp, SheafFunction.eta]

theorem closed_laws : ClosedLaws (equality (ops J)) products closed :=
  ClosedLaws.of_beta_eta (equality_congr _) (ofCategory_laws _)
    ⟨by intros; subst_vars; rfl⟩ product_laws ⟨by intros; subst_vars; rfl⟩ closed_beta closed_eta

/-- Parameter substitution uses the shared closed law, derived from sheaf beta and eta. -/
theorem curry_parameter {X Y A B : Ambient J} (f : product X A ⟶ B) (g : Y ⟶ X) :
    closed.curry (lift (SheafRelation.fst Y A ≫ g) (SheafRelation.snd Y A) ≫ f) =
      g ≫ closed.curry f := closed_laws.natural f g

/-- Pointwise beta is a consequence of the existing sheaf evaluation theorem. -/
theorem evaluation_curry_apply {X A B : Ambient J} (f : product X A ⟶ B)
    (U : Cᵒᵖ) (x : X.obj.obj U) (a : A.obj.obj U) :
    (closed.evaluation (a := A) (b := B)).hom.app U ((closed.curry f).hom.app U x, a) =
      f.hom.app U (x, a) :=
  SheafFunction.evaluation_curry_apply (flip A X ≫ f) U a x

/-- A parameter-independent function, retained as an actual sheaf exponential section. -/
def name {A B : Ambient J} (f : A ⟶ B) (X : Ambient J) : X ⟶ closed.exp A B :=
  closed.curry (SheafRelation.snd X A ≫ f)

def applyMap {X A B : Ambient J} (f : X ⟶ closed.exp A B) (x : X ⟶ A) : X ⟶ B :=
  lift f x ≫ closed.evaluation

@[simp] theorem apply_name {X A B : Ambient J} (f : A ⟶ B) (x : X ⟶ A) :
    applyMap (name f X) x = x ≫ f := by
  ext U t
  exact evaluation_curry_apply (SheafRelation.snd X A ≫ f) U t (x.hom.app U t)

open CategoricalCompiler AmbientCompiler
abbrev NoPrim (_ _ : Ty) := Empty

def iterationBody : Term NoPrim [.base, .arr .base .base] (.prod .base .base) :=
  .pair (.app (.var (.there .here)) (.var .here))
    (.app (.var (.there .here)) (.app (.var (.there .here)) (.var .here)))
def iterationLambda : Term NoPrim [.arr .base .base] (.arr .base (.prod .base .base)) :=
  .lam iterationBody

def iterationAdmitted : Admitted iterationBody :=
  .pair (.app .base (.var (.there .here)) (.var .here))
    (.app .base (.var (.there .here)) (.app .base (.var (.there .here)) (.var .here)))
def iterationLambdaAdmitted : Admitted iterationLambda := .lam iterationAdmitted

theorem iteration_context : SupportedCtx [.base, .arr .base .base] :=
  supported_cons .base (supported_cons (.arr .base .base) (by intro a h; cases h))

def noMeaning (B : Ambient J) : {a b : Ty} → {ha : Supported a} → {hb : Supported b} →
    NoPrim a b → (Object terminal products closed B a ha ⟶ Object terminal products closed B b hb) :=
  fun p => nomatch p

def iterationEnvironment {B X : Ambient J} (f : X ⟶ closed.exp B B) (x : X ⟶ B) :
    Environment terminal products closed B iteration_context X :=
  fun {_} v => match v with
    | .here => x
    | .there .here => f

/-- The generic open higher-order source, before any projective-line specialization. -/
def iteration {B X : Ambient J} (f : X ⟶ closed.exp B B) (x : X ⟶ B) : X ⟶ product B B :=
  interpret (noMeaning B) iteration_context (.prod .base .base) iterationAdmitted
    (iterationEnvironment f x)

theorem iteration_eq {B X : Ambient J} (f : X ⟶ closed.exp B B) (x : X ⟶ B) :
    iteration f x = lift (applyMap f x) (applyMap f (applyMap f x)) := rfl

@[simp] theorem iteration_name {B X : Ambient J} (f : B ⟶ B) (x : X ⟶ B) :
    iteration (name f X) x = lift (x ≫ f) (x ≫ f ≫ f) := by
  simp only [iteration_eq, apply_name, Category.assoc]

/-- Restriction is the shared categorical naturality theorem, at this open source. -/
theorem iteration_restrict {B X Y : Ambient J} (f : X ⟶ closed.exp B B) (x : X ⟶ B)
    (g : Y ⟶ X) : iteration (g ≫ f) (g ≫ x) = g ≫ iteration f x := by
  have he : (iterationEnvironment (g ≫ f) (g ≫ x) :
      Environment terminal products closed B iteration_context Y) =
      (fun {_} v => g ≫ iterationEnvironment f x v) := by
    funext a v
    cases v with
    | here => rfl
    | there v => cases v with
      | here => rfl
      | there v => cases v
  unfold iteration
  rw [he]
  exact interpret_natural (noMeaning B) terminal_laws product_laws closed_laws _ _ _ _ g

/-- All admitted open substitutions into the generic client use the shared substitution theorem. -/
theorem iteration_subst {B X : Ambient J} {Δ : Ctx} (hΔ : SupportedCtx Δ)
    (s : Term.Sub NoPrim [.base, .arr .base .base] Δ)
    (hs : ∀ {b} (v : Var [.base, .arr .base .base] b), Admitted (s v))
    (f : X ⟶ closed.exp B B) (x : X ⟶ B)
    (τ : Environment terminal products closed B hΔ X)
    (he : ∀ {b} (v : Var [.base, .arr .base .base] b),
      interpret (noMeaning B) hΔ (supported_var v iteration_context) (hs v) τ =
        iterationEnvironment f x v) :
    interpret (noMeaning B) hΔ (.prod .base .base) (iterationAdmitted.subst s hs) τ = iteration f x :=
  interpret_subst (noMeaning B) terminal_laws product_laws closed_laws _ _ _ hΔ s hs _ τ he

theorem restriction_apply {A B : Ambient J} (f : A ⟶ B) {U V : C} (k : V ⟶ U)
    (x : A.obj.obj (Opposite.op U)) :
    f.hom.app (Opposite.op V) (A.obj.map k.op x) =
      B.obj.map k.op (f.hom.app (Opposite.op U) x) := f.hom.naturality_apply k.op x

theorem name_parameter {X Y A B : Ambient J} (f : A ⟶ B) (g : Y ⟶ X) :
    name f Y = g ≫ name f X := by
  have h := curry_parameter (SheafRelation.snd X A ≫ f) g
  have he : lift (SheafRelation.fst Y A ≫ g) (SheafRelation.snd Y A) ≫
      SheafRelation.snd X A ≫ f = SheafRelation.snd Y A ≫ f := rfl
  exact (congrArg closed.curry he).symm.trans h

theorem function_context : SupportedCtx [.arr .base .base] :=
  supported_cons (.arr .base .base) (by intro a h; cases h)
def functionEnvironment {B X : Ambient J} (f : X ⟶ closed.exp B B) :
    Environment terminal products closed B function_context X :=
  fun {_} v => match v with | .here => f

/-- Actual source lambda interpretation, with an arbitrary higher-order input. -/
def lambdaInterpretation {B X : Ambient J} (f : X ⟶ closed.exp B B) :
    X ⟶ closed.exp B (product B B) :=
  interpret (noMeaning B) function_context (.arr .base (.prod .base .base))
    iterationLambdaAdmitted (functionEnvironment f)

theorem lambdaInterpretation_eq {B X : Ambient J} (f : X ⟶ closed.exp B B) :
    lambdaInterpretation f = closed.curry
      (iteration (SheafRelation.fst X B ≫ f) (SheafRelation.snd X B)) := rfl

theorem lambdaInterpretation_uncurry {B X : Ambient J} (f : X ⟶ closed.exp B B) :
    closed.uncurry (lambdaInterpretation f) =
      iteration (SheafRelation.fst X B ≫ f) (SheafRelation.snd X B) := by
  rw [lambdaInterpretation_eq, closed_beta]
end SquareKit.SheafCompiler
