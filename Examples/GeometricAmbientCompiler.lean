import Applications.AlgebraicGeometry.AmbientCompiler

/-! Captured functions, repeated higher-order application and geometric recovery. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Examples.GeometricAmbientCompiler
open CategoryTheory Opposite FirstOrderCompiler PolynomialMap MvPolynomial
open AffinePolynomialCompiler AffineAmbientCompiler SquareKit
variable (R : Type) [CommRing R]

def body : Term (Prim R) [.base, .base] .base :=
  .prim .add (.pair (.var (.there .here)) (.var .here))
def arguments : Term (Prim R) [.base] (.prod .base .base) :=
  .pair (.var .here) (.prim .mul (.pair (.var .here) (.var .here)))
def program : StaticFunction.Expr (Prim R) [.base] (.prod .base .base) :=
  .mapPair (body R) (.value (arguments R))

/-- Independent coordinate specification: (x+x, x+x²). -/
def specification : Code R (.prod .unit .base) (.prod .base .base) :=
  Sum.elim (fun _ => X (.inr ()) + X (.inr ()))
    (fun _ => X (.inr ()) + X (.inr ()) * X (.inr ()))

theorem residual_coordinates : compile (target R) (program R).residual = specification R := by
  funext i
  cases i <;>
    simp [program, body, arguments, StaticFunction.Expr.residual,
      Term.subst, Term.single, compile, compileVar, target,
      PolynomialMap.comp, coordHom, PolynomialMap.identity,
      AffinePolynomialCompiler.primitive, pair, first, second, specification]

theorem ambient_specification :
    sourceArrow R (program R) = AffineAmbientCompiler.encode R (realize R (specification R)) := by
  rw [sourceArrow_spec, ← compile_realize, residual_coordinates]

theorem geometric_recovery :
    AffineAmbientCompiler.decode R (sourceArrow R (program R)) = realize R (specification R) := by
  rw [ambient_specification, decode_encode]

theorem unique_geometric_recovery :
    ∃! f : GeometricHom R (.prod .unit .base) (.prod .base .base),
      AffineAmbientCompiler.encode R f = sourceArrow R (program R) :=
  decode_unique R _

/-- All selected stages and all their geometric points satisfy the specification. -/
theorem all_stages (U : Space R) (x : GeometricHom R U.type (.prod .unit .base)) :
    (sourceArrow R (program R)).app (op U) x = geometricComp R (realize R (specification R)) x := by
  rw [AffineAmbientCompiler.decode_stage, geometric_recovery]

omit [CommRing R] in
/-- The existing residual interpretation retains exactly its first-order assumptions. -/
theorem residual_direct {B : Type} (m : {a b : Ty} → Prim R a b → Val B a → Val B b)
    (K : Target (Prim R)) (S : Sound B K m) (ρ : Val B (context [.base])) :
    S.denote (compile K (program R).residual) ρ = (program R).meaning m ρ :=
  (FirstOrderCompiler.compile_sound K S _ ρ).trans ((program R).residual_correct m ρ)

def shift : Code ℤ .base .base := fun _ => X () + 1
def input : Code ℤ .base (.prod .unit .base) := Sum.elim Empty.elim PolynomialMap.identity
def shiftedSpecification : Code ℤ .base (.prod .base .base) :=
  Sum.elim (fun _ => (X () + 1) + (X () + 1))
    (fun _ => (X () + 1) + (X () + 1) * (X () + 1))

theorem shift_not_identity : shift ≠ (PolynomialMap.identity : Code ℤ .base .base) := by
  intro h
  have e := congrArg (fun f : Code ℤ .base .base => constantCoeff (f ())) h
  norm_num [shift, PolynomialMap.identity] at e

theorem shifted_coordinates :
    PolynomialMap.comp (specification ℤ) (PolynomialMap.comp input shift) = shiftedSpecification := by
  funext i
  cases i <;> simp [PolynomialMap.comp, coordHom, specification, input, shift,
    PolynomialMap.identity, shiftedSpecification]

theorem nonidentity_reindexing :
    (sourceArrow ℤ (program ℤ)).app (op (⟨.base⟩ : Space ℤ))
      (geometricComp ℤ (realize ℤ input) (realize ℤ shift)) = realize ℤ shiftedSpecification := by
  rw [all_stages, ← realize_comp, ← realize_comp, shifted_coordinates]

theorem reindexing_square (U V : Space R) (h : V ⟶ U)
    (x : GeometricHom R U.type (.prod .unit .base)) :
    (sourceArrow R (program R)).app (op V) (geometricComp R x h) =
      geometricComp R ((sourceArrow R (program R)).app (op U) x) h := by
  rw [all_stages, all_stages]
  apply Subtype.ext
  exact Category.assoc h.val x.val _

/-- Erasing variables is a function on sections, but it is not natural. -/
def eraseVariables {a : Ty} (f : GeometricHom ℤ a .base) : GeometricHom ℤ a .base :=
  realize ℤ (fun _ => C (constantCoeff (recover ℤ f ())))

theorem eraseVariables_not_natural :
    ¬ ∀ (a b : Ty) (g : GeometricHom ℤ a b) (f : GeometricHom ℤ b .base),
      eraseVariables (geometricComp ℤ f g) = geometricComp ℤ (eraseVariables f) g := by
  intro h
  have e := h .base .base (realize ℤ shift) (realize ℤ (PolynomialMap.identity : Code ℤ .base .base))
  rw [← realize_comp] at e
  simp only [eraseVariables, recover_realize] at e
  rw [← realize_comp] at e
  have q := congrArg (fun f : GeometricHom ℤ .base .base => constantCoeff (recover ℤ f ())) e
  norm_num [recover_realize, PolynomialMap.comp, coordHom, shift, PolynomialMap.identity] at q

/-- Consequently no ambient natural endomorphism can have those section maps. -/
theorem eraseVariables_not_ambient :
    ¬ ∃ f : representable ℤ .base ⟶ representable ℤ .base,
      ∀ (U : Space ℤ) (x : GeometricHom ℤ U.type .base), f.app (op U) x = eraseVariables x := by
  rintro ⟨f, hf⟩
  apply eraseVariables_not_natural
  intro a b g x
  have e := f.naturality_apply (show (⟨a⟩ : Space ℤ) ⟶ ⟨b⟩ from g).op x
  change f.app (op ⟨a⟩) (geometricComp ℤ x g) = geometricComp ℤ (f.app (op ⟨b⟩) x) g at e
  simpa only [hf] using e

open AmbientCompiler in
def functionSource : CategoricalCompiler.Term (StaticFunction.SourcePrim (Prim R))
    [.base] (.arr .unit .base) := .lam (.var (.there .here))

def functionCode : object R (.prod .unit .base) (.prod .unit .base) ⟶
    PresheafCompiler.terminal.unit.functorHom (representable R .base) :=
  AmbientCompiler.compile (model R) (AmbientCompiler.supported_sourceCtx [.base])
    (.arr .unit .base) (show AmbientCompiler.Admitted (functionSource R) from .lam (.var (.there .here)))

theorem functionCode_value (U : (Space R)ᵒᵖ)
    (x : (object R (.prod .unit .base) (.prod .unit .base)).obj U) :
    (PresheafCompiler.unitExponentialIso (representable R .base)).inv.app U ((functionCode R).app U x) = x.2 := by
  change (PresheafCompiler.closed.curry
    (PresheafCompiler.products.fst ≫ PresheafCompiler.products.snd) ≫
      (PresheafCompiler.unitExponentialIso (representable R .base)).inv).app U x = _
  rw [PresheafCompiler.unitExponential_curry]
  rfl

/-- A separate representability witness is used for this function-valued result. -/
def functionArrow : representable R (.prod .unit .base) ⟶ representable R .base :=
  (endpointIso R (.prod .unit .base)).hom ≫ (contextIso R [.base]).hom ≫ functionCode R ≫
    (PresheafCompiler.unitExponentialIso (representable R .base)).inv

theorem function_geometric_specification : functionArrow R =
    AffineAmbientCompiler.encode R (realize R (second R .unit .base)) := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  change (PresheafCompiler.unitExponentialIso (representable R .base)).inv.app U
    ((functionCode R).app U ((contextIso R [.base]).hom.app U ((endpointIso R (.prod .unit .base)).hom.app U x))) = _
  rw [functionCode_value]
  rfl

theorem function_geometric_recovery : AffineAmbientCompiler.decode R (functionArrow R) =
    realize R (second R .unit .base) := by
  rw [function_geometric_specification, decode_encode]

/-- The same function-output source is recovered by the direct #741 witness. -/
theorem function_direct_unit_curry : functionArrow R = AffineAmbientCompiler.encode R
    (realize R (unitCurryEquiv R (.prod .unit .base) .base
      (PolynomialMap.comp (second R .unit .base) (second R .unit (.prod .unit .base))))) := by
  rw [function_geometric_specification]
  apply congrArg (fun f => AffineAmbientCompiler.encode R (realize R f))
  exact (unitCurry_unique (R := R) _ (second R .unit .base)).mp rfl

def openApplication : CategoricalCompiler.Term (StaticFunction.SourcePrim (Prim R))
    [.arr .base .base, .base] .base := .app (.var .here) (.var (.there .here))

def openApplicationCode : object R (.prod (.prod .unit .base) (.arr .base .base))
    (.prod (.prod .unit .base) (.arr .base .base)) ⟶ representable R .base :=
  AmbientCompiler.compile (model R)
    (AmbientCompiler.supported_cons (.arr .base .base) (AmbientCompiler.supported_sourceCtx [.base])) .base
    (show AmbientCompiler.Admitted (openApplication R) from .app .base (.var .here) (.var (.there .here)))

/-- An arbitrary internal function section, including its future-stage action. -/
theorem openApplication_at_stage (U : (Space R)ᵒᵖ)
    (f : ((representable R .base).functorHom (representable R .base)).obj U)
    (x : (representable R .base).obj U) :
    (openApplicationCode R).app U ((PUnit.unit, x), f) = f.app U (𝟙 U) x := rfl

/-- A pointwise coproduct chooses one tag for the entire test object. -/
theorem mixed_tags_not_pointwise_sum :
    ¬ ∃ g : (Bool → Unit) ⊕ (Bool → Unit),
      Sum.elim (fun f b => Sum.inl (f b)) (fun f b => Sum.inr (f b)) g =
        (fun b : Bool => if b then (Sum.inl () : Unit ⊕ Unit) else Sum.inr ()) := by
  rintro ⟨g, h⟩
  cases g with
  | inl f => have e := congrFun h false; simp at e
  | inr f => have e := congrFun h true; simp at e

end Examples.GeometricAmbientCompiler
