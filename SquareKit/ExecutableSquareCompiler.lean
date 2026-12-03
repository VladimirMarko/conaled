import SquareCompiler
import SquareKit.ExecutableFunction

/-! The existing source compiler with recursively erased semantic functions.
All source constructors are supported. Backend primitives must supply executable
operations on these carriers and the original exact decoder equation. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.ExecutableSquareCompiler
open CategoricalCompiler Squares ExecutableRealization

noncomputable def encoding (base : Rep.{0}) : (a : Ty) → SquareCompiler.Encoding (Val base.S a)
  | .base => ⟨base.R, base.decode⟩
  | .unit => ⟨Unit, id⟩
  | .prod a b => ⟨(encoding base a).R × (encoding base b).R,
      fun p => ((encoding base a).decode p.1, (encoding base b).decode p.2)⟩
  | .arr a b => ⟨ExecutableFunction.Function (encoding base a).asRep (encoding base b).asRep,
      fun f => f.spec.out⟩
  | .sum a b => ⟨Sum (encoding base a).R (encoding base b).R,
      Sum.elim (fun x => .inl ((encoding base a).decode x))
        (fun y => .inr ((encoding base b).decode y))⟩

noncomputable def objectInterp (base : Rep.{0}) (a : Ty) : Rep := (encoding base a).asRep

structure Primitives (base : Rep.{0}) (Prim : Ty → Ty → Type)
    (meaning : {a b : Ty} → Prim a b → Val base.S a → Val base.S b) where
  impl : {a b : Ty} → Prim a b → (encoding base a).R → (encoding base b).R
  correct : ∀ {a b} (p : Prim a b) x,
    (encoding base b).decode (impl p x) = meaning p ((encoding base a).decode x)

/-- Primitive semantic data enters only the erased model. -/
@[macro_inline] def primitive {base : Rep.{0}} {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val base.S a → Val base.S b}
    (P : Primitives base Prim meaning) {a b} (p : Prim a b) :
    Top (objectInterp base a) (objectInterp base b) where
  model := Erased.mk ⟨P.impl p, meaning p, P.correct p⟩
  value := P.impl p
  correct := by simp only [Erased.out_mk] <;> rfl

@[macro_inline] def pair {X A B : Rep.{0}} (f : Top X A) (g : Top X B) :
    Top X (product A B) where
  model := Erased.mk (Squares.pair f.model.out g.model.out)
  value := fun x => (f.value x, g.value x)
  correct := by simp only [Erased.out_mk]; rw [f.correct, g.correct]; rfl

@[macro_inline] def copair {A B C : Rep.{0}} (f : Top A C) (g : Top B C) :
    Top (coproduct A B) C where
  model := Erased.mk (Squares.copair f.model.out g.model.out)
  value := Sum.elim f.value g.value
  correct := by simp only [Erased.out_mk]; rw [f.correct, g.correct]; rfl

/-- Staging exposes constructor indices; it does not extract an algorithm. -/
@[macro_inline] def target (base : Rep.{0}) {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val base.S a → Val base.S b}
    (P : Primitives base Prim meaning) : Target Prim where
  Hom a b := Top (objectInterp base a) (objectInterp base b)
  ident := ⟨Erased.mk (Squares.identity _), id, by simp only [Erased.out_mk]; rfl⟩
  comp g f := stagedHorizontal g f
  terminal := ⟨Erased.mk ⟨fun _ => (), fun _ => (), fun _ => rfl⟩,
    fun _ => (), by simp only [Erased.out_mk]⟩
  fst := fun {a b} => ⟨Erased.mk (Squares.first (objectInterp base a) (objectInterp base b)), Prod.fst, by simp only [Erased.out_mk]; rfl⟩
  snd := fun {a b} => ⟨Erased.mk (Squares.second (objectInterp base a) (objectInterp base b)), Prod.snd, by simp only [Erased.out_mk]; rfl⟩
  pair := pair
  curry := fun {x a b} => @ExecutableFunction.curry (objectInterp base x) (objectInterp base a) (objectInterp base b)
  apply := ExecutableFunction.evaluation _ _
  inl := fun {a b} => ⟨Erased.mk (Squares.injectLeft (objectInterp base a) (objectInterp base b)), Sum.inl, by simp only [Erased.out_mk]; rfl⟩
  inr := fun {a b} => ⟨Erased.mk (Squares.injectRight (objectInterp base a) (objectInterp base b)), Sum.inr, by simp only [Erased.out_mk]; rfl⟩
  copair := copair
  dist := fun {a b c} => ⟨Erased.mk (Squares.distribution (objectInterp base a) (objectInterp base b) (objectInterp base c)), distribute, by
    simp only [Erased.out_mk]; funext ⟨x, y⟩; cases y <;> rfl⟩
  primitive := primitive P

noncomputable def sound (base : Rep.{0}) {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val base.S a → Val base.S b}
    (P : Primitives base Prim meaning) : Sound base.S (target base P) meaning where
  denote := fun f => f.model.out.spec
  ident := fun _ => by simp [target, Squares.identity]
  comp := fun _ _ _ => by simp [target, stagedHorizontal, Squares.compose]
  terminal := fun _ => by simp [target]
  fst := fun _ => by simp [target, Squares.first]
  snd := fun _ => by simp [target, Squares.second]
  pair := fun _ _ _ => by simp [target, pair, Squares.pair]
  curry := fun _ _ _ => by simp [target, ExecutableFunction.curry]
  apply := fun _ => by simp [target, ExecutableFunction.evaluation]
  inl := fun _ => by simp [target, Squares.injectLeft]
  inr := fun _ => by simp [target, Squares.injectRight]
  copair := fun _ _ _ => by simp [target, copair, Squares.copair]
  dist := fun ⟨x, y⟩ => by
    cases y <;> simp [target, Squares.distribution, distribute]
  primitive := fun _ _ => by simp [target, primitive]

/-- One existing compiler call; no source-specific extraction proof. -/
@[macro_inline] def compileRealization (base : Rep.{0}) {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val base.S a → Val base.S b}
    (P : Primitives base Prim meaning) (t : Term Prim Γ a) :
    Top (objectInterp base (context Γ)) (objectInterp base a) :=
  compile (target base P) t

theorem compile_commutes (base : Rep.{0}) {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val base.S a → Val base.S b}
    (P : Primitives base Prim meaning) (t : Term Prim Γ a)
    (ρ : (encoding base (context Γ)).R) :
    (encoding base a).decode ((compileRealization base P t).value ρ) =
      eval meaning t ((encoding base (context Γ)).decode ρ) := by
  change (objectInterp base a).decode ((compileRealization base P t).value ρ) = _
  rw [(compileRealization base P t).correct]
  exact ((compileRealization base P t).model.out.commutes ρ).trans
    (compile_sound (target base P) (sound base P) t _)

theorem compile_apply_commutes (base : Rep.{0}) {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val base.S a → Val base.S b}
    (P : Primitives base Prim meaning) (t : Term Prim Γ (.arr a b))
    (ρ : (encoding base (context Γ)).R) (x : (encoding base a).R) :
    (encoding base b).decode (((compileRealization base P t).value ρ).impl x) =
      eval meaning t ((encoding base (context Γ)).decode ρ) ((encoding base a).decode x) :=
  (((compileRealization base P t).value ρ).commutes x).trans
    (congrFun (compile_commutes base P t ρ) ((encoding base a).decode x))

/-- Both compilers preserve the same source meaning under matching decoded environments.
This is a semantic observation comparison, not equality of their runtime carriers. -/
theorem original_agrees (base : Rep.{0}) {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val base.S a → Val base.S b}
    (P : Primitives base Prim meaning) (Q : SquareCompiler.PrimitiveImpl base Prim meaning)
    (t : Term Prim Γ a) (ρ : (encoding base (context Γ)).R)
    (σ : (SquareCompiler.encoding base (context Γ)).R)
    (h : (encoding base (context Γ)).decode ρ = (SquareCompiler.encoding base (context Γ)).decode σ) :
    (encoding base a).decode ((compileRealization base P t).value ρ) =
      (SquareCompiler.encoding base a).decode ((compile (SquareCompiler.target base Q) t).impl σ) := by
  exact (compile_commutes base P t ρ).trans ((congrArg (eval meaning t) h).trans
    (SquareCompiler.compile_commutes base Q t σ).symm)

/-- Lambda preserves the captured environment and the entire semantic function. -/
theorem compile_lambda (base : Rep.{0}) {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val base.S a → Val base.S b}
    (P : Primitives base Prim meaning) (t : Term Prim (a :: Γ) b)
    (ρ : (encoding base (context Γ)).R) (x : (encoding base a).R) :
    ((compileRealization base P (.lam t)).value ρ).impl x =
      (compileRealization base P t).value (ρ, x) := rfl

/-- Application comparison reuses the original enriched compiler theorem. -/
theorem original_apply_agrees (base : Rep.{0}) {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val base.S a → Val base.S b}
    (P : Primitives base Prim meaning) (Q : SquareCompiler.PrimitiveImpl base Prim meaning)
    (t : Term Prim Γ (.arr a b)) (ρ : (encoding base (context Γ)).R)
    (σ : (SquareCompiler.encoding base (context Γ)).R)
    (x : (encoding base a).R) (y : (SquareCompiler.encoding base a).R)
    (hρ : (encoding base (context Γ)).decode ρ = (SquareCompiler.encoding base (context Γ)).decode σ)
    (hx : (encoding base a).decode x = (SquareCompiler.encoding base a).decode y) :
    (encoding base b).decode (((compileRealization base P t).value ρ).impl x) =
      (SquareCompiler.encoding base b).decode
        (((compile (SquareCompiler.target base Q) t).impl σ).val.1 y) := by
  exact (compile_apply_commutes base P t ρ x).trans
    ((show eval meaning t ((encoding base (context Γ)).decode ρ) ((encoding base a).decode x) =
        eval meaning t ((SquareCompiler.encoding base (context Γ)).decode σ) ((SquareCompiler.encoding base a).decode y) by rw [hρ, hx]).trans
      (SquareCompiler.compile_apply_commutes base Q t σ y).symm)

end SquareKit.ExecutableSquareCompiler
