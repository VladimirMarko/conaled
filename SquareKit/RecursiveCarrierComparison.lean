import SquareKit.ExecutableSquareCompiler
import SquareKit.STLCNaturality
import SquareKit.STLCSubstitution

/-! Recursive logical comparison of enriched and executable carriers.
The equivalence retains complete semantic functions. Executing a transported
primitive requires a supplied realization of its transported runtime edge. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.RecursiveCarrierComparison
open CategoricalCompiler Squares ExecutableRealization
namespace Old
abbrev encoding := SquareCompiler.encoding
end Old
namespace New
noncomputable abbrev encoding := ExecutableSquareCompiler.encoding
end New

/-- A change of runtime carrier over the same, arbitrary semantic carrier. -/
structure EncodingEquiv {S : Type} (A B : SquareCompiler.Encoding S) where
  equiv : A.R ≃ B.R
  decode : ∀ x, B.decode (equiv x) = A.decode x

namespace EncodingEquiv
variable {S : Type} {A B : SquareCompiler.Encoding S}

theorem decode_symm (e : EncodingEquiv A B) (y : B.R) :
    A.decode (e.equiv.symm y) = B.decode y := by
  rw [← e.decode, e.equiv.apply_symm_apply]

end EncodingEquiv

/-- Arrow transport conjugates the runtime function and retains the full
semantic function, rather than reconstructing it from applications. -/
noncomputable def arrowEquiv {S T : Type}
    {A A' : SquareCompiler.Encoding S} {B B' : SquareCompiler.Encoding T}
    (a : EncodingEquiv A A') (b : EncodingEquiv B B') :
    EncodingEquiv
      ⟨FunctionRep A.asRep B.asRep, fun f => f.val.2⟩
      ⟨ExecutableFunction.Function A'.asRep B'.asRep, fun f => f.spec.out⟩ where
  equiv := {
    toFun := fun f => {
      impl := fun x => b.equiv (f.val.1 (a.equiv.symm x))
      spec := Erased.mk f.val.2
      commutes := fun x => by
        change B'.decode (b.equiv (f.val.1 (a.equiv.symm x))) = _
        simpa only [Erased.out_mk, SquareCompiler.Encoding.asRep] using (b.decode _).trans ((f.property _).trans
          (congrArg f.val.2 (a.decode_symm x))) }
    invFun := fun f => ⟨(fun x => b.equiv.symm (f.impl (a.equiv x)), f.spec.out), by
      intro x
      change B.decode (b.equiv.symm (f.impl (a.equiv x))) = _
      exact (b.decode_symm _).trans ((f.commutes _).trans
        (congrArg f.spec.out (a.decode x)))⟩
    left_inv := fun f => by
      apply Subtype.ext
      apply Prod.ext
      · funext x; simp
      · simp
    right_inv := fun f => by
      apply ExecutableFunction.Function.ext
      · funext x; simp
      · simp }
  decode := fun _ => Erased.out_mk _

/-- No hypothesis on the base decoder is needed, even at nested arrows. -/
noncomputable def comparison (base : Rep.{0}) :
    (a : Ty) → EncodingEquiv (Old.encoding base a) (New.encoding base a)
  | .base => ⟨Equiv.refl _, fun _ => rfl⟩
  | .unit => ⟨Equiv.refl _, fun _ => rfl⟩
  | .prod a b => {
      equiv := (comparison base a).equiv.prodCongr (comparison base b).equiv
      decode := fun x => Prod.ext ((comparison base a).decode x.1)
        ((comparison base b).decode x.2) }
  | .sum a b => {
      equiv := Equiv.sumCongr (comparison base a).equiv (comparison base b).equiv
      decode := fun x => by
        cases x with
        | inl x => exact congrArg Sum.inl ((comparison base a).decode x)
        | inr x => exact congrArg Sum.inr ((comparison base b).decode x) }
  | .arr a b => arrowEquiv (comparison base a) (comparison base b)

noncomputable abbrev forward (base : Rep.{0}) (a : Ty) := (comparison base a).equiv
noncomputable abbrev backward (base : Rep.{0}) (a : Ty) := (comparison base a).equiv.symm

@[simp] theorem backward_forward (base : Rep.{0}) (a : Ty) (x : (Old.encoding base a).R) :
    backward base a (forward base a x) = x := (comparison base a).equiv.symm_apply_apply x

@[simp] theorem forward_backward (base : Rep.{0}) (a : Ty) (x : (New.encoding base a).R) :
    forward base a (backward base a x) = x := (comparison base a).equiv.apply_symm_apply x

@[simp] theorem decode_forward (base : Rep.{0}) (a : Ty) (x : (Old.encoding base a).R) :
    (New.encoding base a).decode (forward base a x) = (Old.encoding base a).decode x :=
  (comparison base a).decode x

@[simp] theorem decode_backward (base : Rep.{0}) (a : Ty) (x : (New.encoding base a).R) :
    (Old.encoding base a).decode (backward base a x) = (New.encoding base a).decode x :=
  (comparison base a).decode_symm x

@[simp] theorem forward_prod (base : Rep.{0}) (a b : Ty)
    (x : (Old.encoding base a).R) (y : (Old.encoding base b).R) :
    forward base (.prod a b) (x, y) = (forward base a x, forward base b y) := rfl

@[simp] theorem backward_prod (base : Rep.{0}) (a b : Ty)
    (x : (New.encoding base a).R) (y : (New.encoding base b).R) :
    backward base (.prod a b) (x, y) = (backward base a x, backward base b y) := rfl

@[simp] theorem forward_inl (base : Rep.{0}) (a b : Ty) (x : (Old.encoding base a).R) :
    forward base (.sum a b) (.inl x) = .inl (forward base a x) := rfl

@[simp] theorem forward_inr (base : Rep.{0}) (a b : Ty) (x : (Old.encoding base b).R) :
    forward base (.sum a b) (.inr x) = .inr (forward base b x) := rfl

@[simp] theorem backward_inl (base : Rep.{0}) (a b : Ty) (x : (New.encoding base a).R) :
    backward base (.sum a b) (.inl x) = .inl (backward base a x) := rfl

@[simp] theorem backward_inr (base : Rep.{0}) (a b : Ty) (x : (New.encoding base b).R) :
    backward base (.sum a b) (.inr x) = .inr (backward base b x) := rfl

@[simp] theorem forward_apply (base : Rep.{0}) (a b : Ty)
    (f : (Old.encoding base (.arr a b)).R) (x : (New.encoding base a).R) :
    (forward base (.arr a b) f).impl x =
      forward base b (f.val.1 (backward base a x)) := rfl

@[simp] theorem forward_spec (base : Rep.{0}) (a b : Ty)
    (f : (Old.encoding base (.arr a b)).R) :
    (forward base (.arr a b) f).spec.out = f.val.2 := Erased.out_mk _

/-- Transport both edges of a square, retaining its selected implementation. -/
noncomputable def transport {base : Rep.{0}} {a b : Ty}
    (f : Square (SquareCompiler.objectInterp base a) (SquareCompiler.objectInterp base b)) :
    Square (ExecutableSquareCompiler.objectInterp base a)
      (ExecutableSquareCompiler.objectInterp base b) where
  impl := fun x => forward base b (f.impl (backward base a x))
  spec := f.spec
  commutes := fun x => by
    change (New.encoding base b).decode (forward base b (f.impl (backward base a x))) = _
    exact (decode_forward base b _).trans ((f.commutes _).trans
      (congrArg f.spec (decode_backward base a x)))

noncomputable def translate {base : Rep.{0}} {a b : Ty}
    (f : Square (SquareCompiler.objectInterp base a) (SquareCompiler.objectInterp base b)) :
    Top (ExecutableSquareCompiler.objectInterp base a)
      (ExecutableSquareCompiler.objectInterp base b) :=
  ExecutableRealization.retain (transport f)

theorem transport_curry {base : Rep.{0}} {x a b : Ty}
    (f : Square (SquareCompiler.objectInterp base (.prod x a))
      (SquareCompiler.objectInterp base b)) :
    translate (a := x) (b := .arr a b)
      (@Squares.curry (SquareCompiler.objectInterp base x)
        (SquareCompiler.objectInterp base a) (SquareCompiler.objectInterp base b) f) =
      @ExecutableFunction.curry (ExecutableSquareCompiler.objectInterp base x)
        (ExecutableSquareCompiler.objectInterp base a) (ExecutableSquareCompiler.objectInterp base b)
        (translate f) := by
  apply Realization.ext
  · simp only [translate, ExecutableRealization.retain, ExecutableFunction.curry, Erased.out_mk]
    apply Square.ext
    · intro y
      apply ExecutableFunction.Function.ext
      · rfl
      · change (forward base (.arr a b) _).spec.out = _
        rw [forward_spec]
        simp [transport, Squares.curry, SquareCompiler.objectInterp,
          ExecutableSquareCompiler.objectInterp, SquareCompiler.Encoding.asRep]
    · intro y; rfl
  · funext y
    apply ExecutableFunction.Function.ext
    · rfl
    · simp only [translate, ExecutableRealization.retain, ExecutableFunction.curry, Erased.out_mk]
      change (forward base (.arr a b) _).spec.out = _
      rw [forward_spec]
      simp [transport, Squares.curry, SquareCompiler.objectInterp,
        ExecutableSquareCompiler.objectInterp, SquareCompiler.Encoding.asRep]

theorem transport_evaluation (base : Rep.{0}) (a b : Ty) :
    translate (a := .prod (.arr a b) a) (b := b)
      (Squares.evaluation (SquareCompiler.objectInterp base a)
      (SquareCompiler.objectInterp base b)) =
    ExecutableFunction.evaluation (ExecutableSquareCompiler.objectInterp base a)
      (ExecutableSquareCompiler.objectInterp base b) := by
  apply Realization.ext
  · simp only [translate, ExecutableRealization.retain, ExecutableFunction.evaluation, Erased.out_mk]
    apply Square.ext
    · intro p
      change forward base b (backward base b (p.1.impl (forward base a (backward base a p.2)))) = _
      simp
    · intro p; rfl
  · funext p
    change forward base b (backward base b (p.1.impl (forward base a (backward base a p.2)))) = _
    simp only [forward_backward, ExecutableFunction.evaluation]

section Compiler
variable {base : Rep.{0}} {Prim : Ty → Ty → Type}
variable {meaning : {a b : Ty} → Prim a b → Val base.S a → Val base.S b}
variable (Q : SquareCompiler.PrimitiveImpl base Prim meaning)

/-- Supply code for the exact transported runtime edge. The existing indexed
realization keeps the old primitive, including its semantic edge, in the index.
Inhabitation alone is not a claim that Lean can compile the supplied value. -/
abbrev PrimitiveBridge :=
  {a b : Ty} → (p : Prim a b) → Indexed (transport (SquareCompiler.primitiveSquare Q p))

/-- Primitive correctness is derived once from realization evidence and the
old arbitrary-decoder contract. No new semantic proof is needed per program. -/
@[macro_inline] def bridgePrimitives (r : PrimitiveBridge Q) :
    ExecutableSquareCompiler.Primitives base Prim meaning where
  impl p := (r p).value
  correct p x := by
    rw [(r p).correct]
    exact (transport (SquareCompiler.primitiveSquare Q p)).commutes x

noncomputable def translation (r : PrimitiveBridge Q) :
    RawMap (STLCCategory.ops (SquareCompiler.target base Q))
      (STLCCategory.ops (ExecutableSquareCompiler.target base (bridgePrimitives Q r))) where
  obj := id
  map := translate

theorem translation_laws (r : PrimitiveBridge Q) :
    MapLaws (translation Q r) (equality _) (equality _) where
  congr := by intros; subst_vars; rfl
  ident := by
    intro a
    apply Realization.ext
    · simp only [translation, translate, ExecutableRealization.retain, Erased.out_mk,
        STLCCategory.ops, SquareCompiler.target, ExecutableSquareCompiler.target]
      apply Square.ext
      · intro x
        exact forward_backward base _ x
      · intro x; rfl
    · funext x
      exact forward_backward base _ x
  comp g f := by
    apply Realization.ext
    · simp only [translation, translate, ExecutableRealization.retain, Erased.out_mk,
        STLCCategory.ops, SquareCompiler.target, ExecutableSquareCompiler.target,
        stagedHorizontal]
      apply Square.ext
      · intro x
        change forward base _ (g.impl (f.impl (backward base _ x))) =
          forward base _ (g.impl (backward base _ (forward base _ (f.impl (backward base _ x)))))
        rw [backward_forward]
      · intro x; rfl
    · funext x
      change forward base _ (g.impl (f.impl (backward base _ x))) =
        forward base _ (g.impl (backward base _ (forward base _ (f.impl (backward base _ x)))))
      rw [backward_forward]

theorem translation_preserves (r : PrimitiveBridge Q) :
    STLCNaturality.Preserves (translation Q r) (equality _)
      (STLCNaturality.ofTarget (SquareCompiler.target base Q))
      (STLCNaturality.ofTarget (ExecutableSquareCompiler.target base (bridgePrimitives Q r))) where
  terminal := by
    intro a
    apply Realization.ext
    · simp only [STLCNaturality.ofTarget, SquareCompiler.target, ExecutableSquareCompiler.target,
        translation, translate, ExecutableRealization.retain, Erased.out_mk]
      apply Square.ext <;> intro x <;> rfl
    · rfl
  fst := by
    intro a b
    apply Realization.ext
    · simp only [STLCNaturality.ofTarget, SquareCompiler.target, ExecutableSquareCompiler.target,
        translation, translate, ExecutableRealization.retain, Erased.out_mk]
      apply Square.ext
      · intro x; exact forward_backward base _ x.1
      · intro x; rfl
    · funext x; exact forward_backward base _ x.1
  snd := by
    intro a b
    apply Realization.ext
    · simp only [STLCNaturality.ofTarget, SquareCompiler.target, ExecutableSquareCompiler.target,
        translation, translate, ExecutableRealization.retain, Erased.out_mk]
      apply Square.ext
      · intro x; exact forward_backward base _ x.2
      · intro x; rfl
    · funext x; exact forward_backward base _ x.2
  pair f g := by
    apply Realization.ext
    · simp only [STLCNaturality.ofTarget, SquareCompiler.target, ExecutableSquareCompiler.target,
        translation, translate, ExecutableRealization.retain, ExecutableSquareCompiler.pair,
        Erased.out_mk]
      apply Square.ext <;> intro x <;> rfl
    · rfl
  inl := by
    intro a b
    apply Realization.ext
    · simp only [STLCNaturality.ofTarget, SquareCompiler.target, ExecutableSquareCompiler.target,
        translation, translate, ExecutableRealization.retain, Erased.out_mk]
      apply Square.ext
      · intro x; exact congrArg Sum.inl (forward_backward base _ x)
      · intro x; rfl
    · funext x; exact congrArg Sum.inl (forward_backward base _ x)
  inr := by
    intro a b
    apply Realization.ext
    · simp only [STLCNaturality.ofTarget, SquareCompiler.target, ExecutableSquareCompiler.target,
        translation, translate, ExecutableRealization.retain, Erased.out_mk]
      apply Square.ext
      · intro x; exact congrArg Sum.inr (forward_backward base _ x)
      · intro x; rfl
    · funext x; exact congrArg Sum.inr (forward_backward base _ x)
  copair f g := by
    apply Realization.ext
    · simp only [STLCNaturality.ofTarget, SquareCompiler.target, ExecutableSquareCompiler.target,
        translation, translate, ExecutableRealization.retain, ExecutableSquareCompiler.copair,
        Erased.out_mk]
      apply Square.ext
      · intro x; cases x <;> rfl
      · intro x; cases x <;> rfl
    · funext x; cases x <;> rfl
  dist := by
    intro a b c
    apply Realization.ext
    · simp only [STLCNaturality.ofTarget, SquareCompiler.target, ExecutableSquareCompiler.target,
        translation, translate, ExecutableRealization.retain, Erased.out_mk]
      apply Square.ext
      · intro ⟨x, y⟩
        cases y with
        | inl y => exact congrArg Sum.inl (Prod.ext (forward_backward base a x)
            (forward_backward base b y))
        | inr y => exact congrArg Sum.inr (Prod.ext (forward_backward base a x)
            (forward_backward base c y))
      · intro ⟨x, y⟩; cases y <;> rfl
    · funext ⟨x, y⟩
      cases y with
      | inl y => exact congrArg Sum.inl (Prod.ext (forward_backward base a x)
          (forward_backward base b y))
      | inr y => exact congrArg Sum.inr (Prod.ext (forward_backward base a x)
          (forward_backward base c y))
  curry f := transport_curry f
  apply := transport_evaluation base _ _
  primitive p := by
    apply Realization.ext
    · simp only [STLCNaturality.ofTarget, SquareCompiler.target, ExecutableSquareCompiler.target,
        translation, translate, ExecutableRealization.retain, ExecutableSquareCompiler.primitive,
        Erased.out_mk]
      apply Square.ext
      · intro x; exact (congrFun (r p).correct x).symm
      · intro x; rfl
    · exact (r p).correct.symm

/-- Full selected-witness comparison for every source constructor and every
context. This uses the shared naturality theorem, not another syntax induction. -/
theorem compile_translate (r : PrimitiveBridge Q) (t : Term Prim Γ a) :
    translate (compile (SquareCompiler.target base Q) t) =
      ExecutableSquareCompiler.compileRealization base (bridgePrimitives Q r) t := by
  have h := STLCNaturality.naturality (translation_laws Q r) (equality_congr _)
    (show STLCNaturality.ModelCongr (equality _)
      (STLCNaturality.ofTarget (ExecutableSquareCompiler.target base (bridgePrimitives Q r))) from
      ⟨by intros; subst_vars; rfl, by intros; subst_vars; rfl, by intros; subst_vars; rfl⟩)
    (translation_preserves Q r) t
  change translate (STLCNaturality.compile (STLCNaturality.ofTarget
    (SquareCompiler.target base Q)) t) =
      STLCNaturality.compile (STLCNaturality.ofTarget
        (ExecutableSquareCompiler.target base (bridgePrimitives Q r))) t at h
  simpa only [STLCNaturality.compile_ofTarget, ExecutableSquareCompiler.compileRealization, id] using h

theorem compile_forward (r : PrimitiveBridge Q) (t : Term Prim Γ a)
    (ρ : (Old.encoding base (context Γ)).R) :
    (ExecutableSquareCompiler.compileRealization base (bridgePrimitives Q r) t).value
        (forward base (context Γ) ρ) =
      forward base a ((compile (SquareCompiler.target base Q) t).impl ρ) := by
  rw [← compile_translate Q r t]
  change forward base a ((compile (SquareCompiler.target base Q) t).impl
    (backward base (context Γ) (forward base (context Γ) ρ))) = _
  rw [backward_forward]

theorem compile_backward (r : PrimitiveBridge Q) (t : Term Prim Γ a)
    (ρ : (New.encoding base (context Γ)).R) :
    backward base a
      ((ExecutableSquareCompiler.compileRealization base (bridgePrimitives Q r) t).value ρ) =
      (compile (SquareCompiler.target base Q) t).impl (backward base (context Γ) ρ) := by
  have h := compile_forward Q r t (backward base (context Γ) ρ)
  rw [forward_backward] at h
  rw [h, backward_forward]

/-- Context extension is the product comparison, including captured functions. -/
theorem context_cons (Γ : Ctx) (a : Ty)
    (ρ : (Old.encoding base (context Γ)).R) (x : (Old.encoding base a).R) :
    forward base (context (a :: Γ)) (ρ, x) =
      (forward base (context Γ) ρ, forward base a x) := rfl

/-- Source substitution and carrier conversion preserve the original meaning
under the existing simultaneous-substitution environment obligation. -/
theorem compile_subst (r : PrimitiveBridge Q) (t : Term Prim Γ a)
    (s : Term.Sub Prim Γ Δ) (ρ : (Old.encoding base (context Γ)).R)
    (τ : (Old.encoding base (context Δ)).R)
    (h : ∀ {b} (v : Var Γ b),
      eval meaning (s v) ((Old.encoding base (context Δ)).decode τ) =
        lookup v ((Old.encoding base (context Γ)).decode ρ)) :
    (New.encoding base a).decode
      ((ExecutableSquareCompiler.compileRealization base (bridgePrimitives Q r)
        (t.subst s)).value (forward base (context Δ) τ)) =
      (Old.encoding base a).decode ((compile (SquareCompiler.target base Q) t).impl ρ) := by
  rw [ExecutableSquareCompiler.compile_commutes, decode_forward]
  exact (Term.eval_subst meaning t s _ _ h).trans
    (SquareCompiler.compile_commutes base Q t ρ).symm

end Compiler

/-- A weaker adapter compares decoded observations, while retaining full
semantic functions at arrow types. It needs no equality of runtime witnesses. -/
def Observed (base : Rep.{0}) (a : Ty) (x : (Old.encoding base a).R)
    (y : (New.encoding base a).R) : Prop :=
  (Old.encoding base a).decode x = (New.encoding base a).decode y

theorem observed_forward (base : Rep.{0}) (a : Ty) (x : (Old.encoding base a).R) :
    Observed base a x (forward base a x) := (decode_forward base a x).symm

theorem observed_apply {base : Rep.{0}} {a b : Ty}
    {f : (Old.encoding base (.arr a b)).R} {g : (New.encoding base (.arr a b)).R}
    {x : (Old.encoding base a).R} {y : (New.encoding base a).R}
    (hf : Observed base (.arr a b) f g) (hx : Observed base a x y) :
    Observed base b (f.val.1 x) (g.impl y) :=
  (f.property x).trans ((congrArg₂ (fun f x => f x) hf hx).trans (g.commutes y).symm)

/-- This comparison needs only the old and new semantic primitive contracts,
not the stronger selected-runtime realization evidence. -/
theorem compile_observed {base : Rep.{0}} {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val base.S a → Val base.S b}
    (Q : SquareCompiler.PrimitiveImpl base Prim meaning)
    (P : ExecutableSquareCompiler.Primitives base Prim meaning) (t : Term Prim Γ a)
    {ρ : (Old.encoding base (context Γ)).R} {τ : (New.encoding base (context Γ)).R}
    (h : Observed base (context Γ) ρ τ) :
    Observed base a ((compile (SquareCompiler.target base Q) t).impl ρ)
      ((ExecutableSquareCompiler.compileRealization base P t).value τ) :=
  (ExecutableSquareCompiler.original_agrees base P Q t τ ρ h.symm).symm

/-- Application-only logical relation. Unlike `Observed`, its arrow clause
forgets off-image semantic values. Higher-order semantic inspection need not
preserve this relation, so admissibility is an additional primitive obligation. -/
def Related (base : Rep.{0}) : (a : Ty) →
    (Old.encoding base a).R → (New.encoding base a).R → Prop
  | .base, x, y => base.decode x = base.decode y
  | .unit, _, _ => True
  | .prod a b, x, y => Related base a x.1 y.1 ∧ Related base b x.2 y.2
  | .sum a _, .inl x, .inl y => Related base a x y
  | .sum _ b, .inr x, .inr y => Related base b x y
  | .sum _ _, _, _ => False
  | .arr a b, f, g => ∀ x y, Related base a x y → Related base b (f.val.1 x) (g.impl y)

theorem related_apply {base : Rep.{0}} {a b : Ty}
    {f : (Old.encoding base (.arr a b)).R} {g : (New.encoding base (.arr a b)).R}
    {x : (Old.encoding base a).R} {y : (New.encoding base a).R}
    (hf : Related base (.arr a b) f g) (hx : Related base a x y) :
    Related base b (f.val.1 x) (g.impl y) := hf x y hx

theorem related_curry {base : Rep.{0}} {x a b : Ty}
    (f : Square (SquareCompiler.objectInterp base (.prod x a)) (SquareCompiler.objectInterp base b))
    (g : Top (ExecutableSquareCompiler.objectInterp base (.prod x a))
      (ExecutableSquareCompiler.objectInterp base b))
    (h : ∀ ρ τ, Related base (.prod x a) ρ τ → Related base b (f.impl ρ) (g.value τ))
    {ρ : (Old.encoding base x).R} {τ : (New.encoding base x).R}
    (hρ : Related base x ρ τ) :
    Related base (.arr a b)
      ((@Squares.curry (SquareCompiler.objectInterp base x) (SquareCompiler.objectInterp base a)
        (SquareCompiler.objectInterp base b) f).impl ρ)
      ((@ExecutableFunction.curry (ExecutableSquareCompiler.objectInterp base x)
        (ExecutableSquareCompiler.objectInterp base a)
        (ExecutableSquareCompiler.objectInterp base b) g).value τ) :=
  fun u v huv => h (ρ, u) (τ, v) ⟨hρ, huv⟩

/-- On first-order function inputs, full semantic agreement supplies the
application-only contract. The converse fails for non-surjective decoders. -/
theorem observed_related_base_arrow {base : Rep.{0}}
    {f : (Old.encoding base (.arr .base .base)).R}
    {g : (New.encoding base (.arr .base .base)).R}
    (h : Observed base (.arr .base .base) f g) :
    Related base (.arr .base .base) f g :=
  fun _ _ hx => observed_apply h hx

section RelationalCompiler
variable {base : Rep.{0}} {Prim : Ty → Ty → Type}
variable {meaning : {a b : Ty} → Prim a b → Val base.S a → Val base.S b}
variable (Q : SquareCompiler.PrimitiveImpl base Prim meaning)
variable (P : ExecutableSquareCompiler.Primitives base Prim meaning)

/-- Relational primitive admission is weaker than selected-witness recovery
and independent of it at higher-order inputs. -/
def RelationalPrimitives : Prop :=
  ∀ {a b} (p : Prim a b) x y, Related base a x y →
    Related base b (Q.impl p x) (P.impl p y)

private structure Paired (a b : Ty) where
  old : Square (SquareCompiler.objectInterp base a) (SquareCompiler.objectInterp base b)
  new : Top (ExecutableSquareCompiler.objectInterp base a) (ExecutableSquareCompiler.objectInterp base b)
  preserves : ∀ x y, Related base a x y → Related base b (old.impl x) (new.value y)

/-- The paired target packages local logical-relation laws. Its projections
reuse the shared naturality theorem for whole-source preservation. -/
private noncomputable def pairedTarget (h : RelationalPrimitives Q P) : Target Prim where
  Hom := Paired (base := base)
  ident := ⟨(SquareCompiler.target base Q).ident, (ExecutableSquareCompiler.target base P).ident,
    fun _ _ h => h⟩
  comp g f := ⟨(SquareCompiler.target base Q).comp g.old f.old,
    (ExecutableSquareCompiler.target base P).comp g.new f.new,
    fun x y h => g.preserves _ _ (f.preserves x y h)⟩
  terminal := ⟨(SquareCompiler.target base Q).terminal,
    (ExecutableSquareCompiler.target base P).terminal, fun _ _ _ => True.intro⟩
  fst := ⟨(SquareCompiler.target base Q).fst, (ExecutableSquareCompiler.target base P).fst,
    fun _ _ h => h.1⟩
  snd := ⟨(SquareCompiler.target base Q).snd, (ExecutableSquareCompiler.target base P).snd,
    fun _ _ h => h.2⟩
  pair f g := ⟨(SquareCompiler.target base Q).pair f.old g.old,
    (ExecutableSquareCompiler.target base P).pair f.new g.new,
    fun x y h => ⟨f.preserves x y h, g.preserves x y h⟩⟩
  curry f := ⟨(SquareCompiler.target base Q).curry f.old,
    (ExecutableSquareCompiler.target base P).curry f.new,
    fun _ _ h => related_curry f.old f.new f.preserves h⟩
  apply := ⟨(SquareCompiler.target base Q).apply, (ExecutableSquareCompiler.target base P).apply,
    fun _ _ h => related_apply h.1 h.2⟩
  inl := ⟨(SquareCompiler.target base Q).inl, (ExecutableSquareCompiler.target base P).inl,
    fun _ _ h => h⟩
  inr := ⟨(SquareCompiler.target base Q).inr, (ExecutableSquareCompiler.target base P).inr,
    fun _ _ h => h⟩
  copair f g := ⟨(SquareCompiler.target base Q).copair f.old g.old,
    (ExecutableSquareCompiler.target base P).copair f.new g.new, by
      intro x y h
      cases x <;> cases y
      · exact f.preserves _ _ h
      · exact False.elim h
      · exact False.elim h
      · exact g.preserves _ _ h⟩
  dist := ⟨(SquareCompiler.target base Q).dist, (ExecutableSquareCompiler.target base P).dist, by
    intro ⟨x, s⟩ ⟨y, t⟩ h
    rcases h with ⟨hxy, hst⟩
    cases s <;> cases t
    · exact ⟨hxy, hst⟩
    · exact False.elim hst
    · exact False.elim hst
    · exact ⟨hxy, hst⟩⟩
  primitive p := ⟨(SquareCompiler.target base Q).primitive p,
    (ExecutableSquareCompiler.target base P).primitive p, h p⟩

private noncomputable def oldProjection (h : RelationalPrimitives Q P) :
    RawMap (STLCCategory.ops (pairedTarget Q P h))
      (STLCCategory.ops (SquareCompiler.target base Q)) where
  obj := id
  map f := f.old

private noncomputable def newProjection (h : RelationalPrimitives Q P) :
    RawMap (STLCCategory.ops (pairedTarget Q P h))
      (STLCCategory.ops (ExecutableSquareCompiler.target base P)) where
  obj := id
  map f := f.new

private theorem paired_old (h : RelationalPrimitives Q P) (t : Term Prim Γ a) :
    (compile (pairedTarget Q P h) t).old = compile (SquareCompiler.target base Q) t := by
  have laws : MapLaws (oldProjection Q P h) (equality _) (equality _) :=
    ⟨by intros; subst_vars; rfl, rfl, fun _ _ => rfl⟩
  have preserves : STLCNaturality.Preserves (oldProjection Q P h) (equality _)
      (STLCNaturality.ofTarget (pairedTarget Q P h))
      (STLCNaturality.ofTarget (SquareCompiler.target base Q)) :=
    ⟨rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl,
      rfl, fun _ => rfl, rfl, fun _ => rfl⟩
  have result := STLCNaturality.naturality laws (equality_congr _)
    (show STLCNaturality.ModelCongr (equality _)
      (STLCNaturality.ofTarget (SquareCompiler.target base Q)) from
      ⟨by intros; subst_vars; rfl, by intros; subst_vars; rfl, by intros; subst_vars; rfl⟩)
    preserves t
  change (STLCNaturality.compile (STLCNaturality.ofTarget (pairedTarget Q P h)) t).old =
    STLCNaturality.compile (STLCNaturality.ofTarget (SquareCompiler.target base Q)) t at result
  simpa only [STLCNaturality.compile_ofTarget, id] using result

private theorem paired_new (h : RelationalPrimitives Q P) (t : Term Prim Γ a) :
    (compile (pairedTarget Q P h) t).new = compile (ExecutableSquareCompiler.target base P) t := by
  have laws : MapLaws (newProjection Q P h) (equality _) (equality _) :=
    ⟨by intros; subst_vars; rfl, rfl, fun _ _ => rfl⟩
  have preserves : STLCNaturality.Preserves (newProjection Q P h) (equality _)
      (STLCNaturality.ofTarget (pairedTarget Q P h))
      (STLCNaturality.ofTarget (ExecutableSquareCompiler.target base P)) :=
    ⟨rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl,
      rfl, fun _ => rfl, rfl, fun _ => rfl⟩
  have result := STLCNaturality.naturality laws (equality_congr _)
    (show STLCNaturality.ModelCongr (equality _)
      (STLCNaturality.ofTarget (ExecutableSquareCompiler.target base P)) from
      ⟨by intros; subst_vars; rfl, by intros; subst_vars; rfl, by intros; subst_vars; rfl⟩)
    preserves t
  change (STLCNaturality.compile (STLCNaturality.ofTarget (pairedTarget Q P h)) t).new =
    STLCNaturality.compile (STLCNaturality.ofTarget (ExecutableSquareCompiler.target base P)) t at result
  simpa only [STLCNaturality.compile_ofTarget, id] using result

/-- Application-only comparison for all terms, including captured higher-order
inputs, given relational admission of each primitive. No decoder of arbitrary
executable functions and no reconstruction of omitted witnesses is used. -/
theorem compile_related (h : RelationalPrimitives Q P) (t : Term Prim Γ a)
    {ρ : (Old.encoding base (context Γ)).R} {τ : (New.encoding base (context Γ)).R}
    (hρ : Related base (context Γ) ρ τ) :
    Related base a ((compile (SquareCompiler.target base Q) t).impl ρ)
      ((ExecutableSquareCompiler.compileRealization base P t).value τ) := by
  have result := (compile (pairedTarget Q P h) t).preserves ρ τ hρ
  rw [paired_old, paired_new] at result
  exact result

end RelationalCompiler

end SquareKit.RecursiveCarrierComparison
