import SquareKit.ExecutableRealization

/-! Executable exponential carriers with erased semantic functions.
The original enriched exponential is retained logically. Recovery is
noncomputable; only the supplied implementation is selected for execution. -/
namespace SquareKit.ExecutableFunction
open Squares ExecutableRealization
universe u

/-- Compatibility is required for every runtime input, with arbitrary decoders. -/
structure Function (A B : Rep.{u}) where
  impl : A.R → B.R
  spec : Erased (A.S → B.S)
  commutes : ∀ x, B.decode (impl x) = spec.out (A.decode x)

noncomputable def Function.recover {A B : Rep.{u}} (f : Function A B) :
    FunctionRep A B := ⟨(f.impl, f.spec.out), f.commutes⟩

@[macro_inline] def retain {A B : Rep.{u}} (f : FunctionRep A B) : Function A B :=
  ⟨f.val.1, Erased.mk f.val.2, by simpa using f.property⟩

theorem Function.ext {A B : Rep.{u}} {f g : Function A B}
    (hi : f.impl = g.impl) (hs : f.spec.out = g.spec.out) : f = g := by
  cases f; cases g
  cases hi
  cases Erased.out_inj hs
  rfl

@[simp] theorem recover_retain {A B : Rep.{u}} (f : FunctionRep A B) :
    (retain f).recover = f := by
  apply Subtype.ext
  simp [retain, Function.recover]

@[simp] theorem retain_recover {A B : Rep.{u}} (f : Function A B) :
    retain f.recover = f := by
  apply Function.ext
  · rfl
  · simp [retain, Function.recover]

noncomputable def exponential (A B : Rep.{u}) : Rep.{u} :=
  ⟨Function A B, A.S → B.S, fun f => f.spec.out⟩

/-- Currying retains the runtime environment in the executable closure.
Its decoded environment is needed only inside the erased semantic function. -/
@[macro_inline] def curry {X A B : Rep.{u}} (h : Top (product X A) B) :
    Top X (exponential A B) where
  model := Erased.mk {
    impl := fun x => ⟨fun a => h.value (x, a),
      Erased.mk (fun a => h.model.out.spec (X.decode x, a)), by
        intro a
        simpa only [Erased.out_mk, product] using
          (congrArg (fun f => B.decode (f (x, a))) h.correct).trans
            (h.model.out.commutes (x, a))⟩
    spec := fun x a => h.model.out.spec (x, a)
    commutes := fun _ => by simp [exponential] }
  value := fun x => ⟨fun a => h.value (x, a),
    Erased.mk (fun a => h.model.out.spec (X.decode x, a)), by
      intro a
      simpa only [Erased.out_mk, product] using
        (congrArg (fun f => B.decode (f (x, a))) h.correct).trans
          (h.model.out.commutes (x, a))⟩
  correct := by simp only [Erased.out_mk] <;> rfl

@[macro_inline] def evaluation (A B : Rep.{u}) : Top (product (exponential A B) A) B where
  model := Erased.mk {
    impl := fun p => p.1.impl p.2
    spec := fun p => p.1 p.2
    commutes := fun p => p.1.commutes p.2 }
  value := fun p => p.1.impl p.2
  correct := by simp only [Erased.out_mk] <;> rfl

@[macro_inline] def uncurry {X A B : Rep.{u}} (k : Top X (exponential A B)) :
    Top (product X A) B where
  model := Erased.mk {
    impl := fun p => (k.value p.1).impl p.2
    spec := fun p => k.model.out.spec p.1 p.2
    commutes := fun p => ((k.value p.1).commutes p.2).trans (by
      have h := (congrArg (fun f => (exponential A B).decode (f p.1)) k.correct).trans
        (k.model.out.commutes p.1)
      exact congrFun h (A.decode p.2)) }
  value := fun p => (k.value p.1).impl p.2
  correct := by simp only [Erased.out_mk] <;> rfl

/-- Beta compares the complete realization, not just an application output. -/
theorem uncurry_curry {X A B : Rep.{u}} (h : Top (product X A) B) :
    uncurry (curry h) = h := by
  apply Realization.ext
  · simp only [uncurry, curry, Erased.out_mk]
    apply Square.ext
    · intro x; exact congrFun h.correct x
    · intro x; rfl
  · rfl

theorem curry_uncurry {X A B : Rep.{u}} (k : Top X (exponential A B)) :
    curry (uncurry k) = k := by
  apply Realization.ext
  · simp only [curry, uncurry, Erased.out_mk]
    apply Square.ext
    · intro x
      apply Function.ext
      · exact congrArg (fun f => (f x).impl) k.correct
      · simp only [Erased.out_mk]
        exact (k.model.out.commutes x).symm
    · intro x; rfl
  · funext x
    apply Function.ext
    · rfl
    · simp only [curry, uncurry, Erased.out_mk]
      exact ((congrArg (fun f => (exponential A B).decode (f x)) k.correct).trans
        (k.model.out.commutes x)).symm

/-- Function composition preserves both functions in the logical carrier. -/
@[macro_inline] def Function.comp {A B C : Rep.{u}}
    (g : Function B C) (f : Function A B) : Function A C where
  impl := g.impl ∘ f.impl
  spec := Erased.mk (g.spec.out ∘ f.spec.out)
  commutes := fun x => by
    simpa using (g.commutes (f.impl x)).trans (congrArg g.spec.out (f.commutes x))

theorem Function.comp_assoc {A B C D : Rep.{u}}
    (h : Function C D) (g : Function B C) (f : Function A B) :
    h.comp (g.comp f) = (h.comp g).comp f := by
  apply Function.ext
  · rfl
  · simp only [Function.comp, Erased.out_mk]; rfl

/-- Recovery retains the whole function object and its compatibility proof. -/
theorem recover_curry {X A B : Rep.{u}} (h : Top (product X A) B) (x : X.R) :
    ((curry h).value x).recover = (Squares.curry h.recover).impl x := by
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun f a => f (x, a)) h.correct
  · simp [curry, Function.recover, Realization.recover, Squares.curry]

/-- Select the implementation while retaining the complete commuting square. -/
@[macro_inline] def Function.asTop {A B : Rep.{u}} (f : Function A B) : Top A B :=
  ⟨Erased.mk ⟨f.impl, f.spec.out, f.commutes⟩, f.impl, by simp⟩

@[macro_inline] def ofTop {A B : Rep.{u}} (r : Top A B) : Function A B where
  impl := r.value
  spec := Erased.mk r.model.out.spec
  commutes := fun x => by
    simp only [Erased.out_mk]
    rw [r.correct]
    exact r.model.out.commutes x

theorem asTop_ofTop {A B : Rep.{u}} (r : Top A B) : (ofTop r).asTop = r := by
  apply Realization.ext
  · simp only [ofTop, Function.asTop, Erased.out_mk]
    apply Square.ext
    · intro x; exact congrFun r.correct x
    · intro x; rfl
  · rfl

theorem ofTop_asTop {A B : Rep.{u}} (f : Function A B) : ofTop f.asTop = f := by
  apply Function.ext
  · rfl
  · simp [ofTop, Function.asTop, Erased.out_mk]

/-- The semantic function may serve as the runtime edge of a further mathematical
comparison. Executing that edge is not needed for this vertical paste. -/
@[macro_inline] def Function.vertical {A B : Rep.{u}} {AS BS : Type u}
    (da : A.S → AS) (db : B.S → BS) (f : Function A B)
    (g : Erased (Square (Rep.mk A.S AS da) (Rep.mk B.S BS db)))
    (middle : ∀ x, f.spec.out x = g.out.impl x) : Function (A.after da) (B.after db) :=
  ofTop (stagedVertical da db f.asTop g (by simpa [Function.asTop, Erased.out_mk] using middle))

theorem Function.vertical_apply {A B : Rep.{u}} {AS BS : Type u}
    (da : A.S → AS) (db : B.S → BS) (f : Function A B)
    (g : Erased (Square (Rep.mk A.S AS da) (Rep.mk B.S BS db)))
    (middle : ∀ x, f.spec.out x = g.out.impl x) (x : A.R) :
    (f.vertical da db g middle).impl x = f.impl x := rfl

theorem Function.vertical_commutes {A B : Rep.{u}} {AS BS : Type u}
    (da : A.S → AS) (db : B.S → BS) (f : Function A B)
    (g : Erased (Square (Rep.mk A.S AS da) (Rep.mk B.S BS db)))
    (middle : ∀ x, f.spec.out x = g.out.impl x) (x : A.R) :
    db (B.decode (f.impl x)) = g.out.spec (da (A.decode x)) := by
  simpa [Function.vertical, ofTop, stagedVertical, Erased.out_mk, Squares.vertical,
    Function.asTop, Rep.after] using (f.vertical da db g middle).commutes x

@[macro_inline] def Function.identity (A : Rep.{u}) : Function A A :=
  ⟨id, Erased.mk id, fun _ => by simp⟩

theorem Function.comp_identity {A B : Rep.{u}} (f : Function A B) :
    f.comp (Function.identity A) = f := by
  apply Function.ext
  · rfl
  · simp [Function.comp, Function.identity, Erased.out_mk]

theorem Function.identity_comp {A B : Rep.{u}} (f : Function A B) :
    (Function.identity B).comp f = f := by
  apply Function.ext
  · rfl
  · simp [Function.comp, Function.identity, Erased.out_mk]

theorem Function.asTop_comp {A B C : Rep.{u}} (g : Function B C) (f : Function A B) :
    (g.comp f).asTop = horizontal g.asTop f.asTop := by
  apply Realization.ext
  · simp only [Function.comp, Function.asTop, horizontal, Erased.out_mk]
    apply Square.ext <;> intro x <;> rfl
  · rfl

/-- Change the captured environment using an independently certified square. -/
@[macro_inline] def precomposeEnvironment {X Y A B : Rep.{u}}
    (h : Top (product X A) B) (f : Top Y X) : Top (product Y A) B where
  model := Erased.mk (Squares.compose h.model.out
    (Squares.productMap f.model.out (Squares.identity A)))
  value := fun p => h.value (f.value p.1, p.2)
  correct := by
    simp only [Erased.out_mk]
    rw [h.correct, f.correct]
    rfl

/-- Naturality compares full realizations and keeps arbitrary environment decoding. -/
theorem curry_natural {X Y A B : Rep.{u}} (h : Top (product X A) B) (f : Top Y X) :
    curry (precomposeEnvironment h f) = horizontal (curry h) f := by
  apply Realization.ext
  · simp only [curry, precomposeEnvironment, horizontal, Erased.out_mk]
    apply Square.ext
    · intro y
      apply Function.ext
      · exact congrArg (fun v a => h.value (v y, a)) f.correct
      · simp only [Erased.out_mk, Squares.compose, Squares.productMap, Squares.pair,
          Squares.first, Squares.second, Squares.identity, product]
        funext a
        exact congrArg (fun x => h.model.out.spec (x, a))
          (f.model.out.commutes y).symm
    · intro y; rfl
  · funext y
    apply Function.ext
    · rfl
    · simp only [curry, precomposeEnvironment, horizontal, Erased.out_mk,
        Squares.compose, Squares.productMap, Squares.pair, Squares.first, Squares.second,
        Squares.identity, product]
      funext a
      exact congrArg (fun x => h.model.out.spec (x, a))
        ((congrArg (fun g => X.decode (g y)) f.correct).trans
          (f.model.out.commutes y)).symm

end SquareKit.ExecutableFunction
