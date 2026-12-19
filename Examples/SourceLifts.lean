import Applications.Orbifolds.VerticalAction

/-! Tangent powers, vertical automorphisms and an unnormalized loop. -/
noncomputable section
namespace Examples.SourceLifts
open CategoryTheory Limits Orbifolds Orbifolds.SourceLifts Orbifolds.VerticalAction
open Orbifolds.FormalCircle

abbrev P := Point (pairs ℝ)
def rest (x : ℝ) : P := ⟨((x,0),(0,0),(0,0))⟩

def turns (a b : ℝ) : Labels ℝ := (1,Multiplicative.ofAdd a,Multiplicative.ofAdd b)

def loop (a b : ℝ) : rest 0 ⟶ rest 0 :=
  ⟨turns a b,by
    change (act (unit _) (0,0),velocity (unit _) a (0,0) (0,0),
      velocity (unit _) b (0,0) (0,0)) = _
    simp [unit_act,velocity,rest]⟩

theorem retained (a b c d : ℝ)
    (h : (vertical ℝ).functor.map ((pair_square ℝ).compare.map (loop a b)) =
      (vertical ℝ).functor.map ((pair_square ℝ).compare.map (loop c d))) :
    a = c ∧ b = d := by
  have e := (pair_square ℝ).full.map_injective ((vertical ℝ).functor.map_injective h)
  exact ⟨congrArg (fun f => f.label.2.1.toAdd) e,congrArg (fun f => f.label.2.2.toAdd) e⟩

theorem free (f : rest 1 ⟶ rest 1) : f = 𝟙 _ := by
  have e : (act f.label.1 (1,0),velocity f.label.1 f.label.2.1.toAdd (1,0) (0,0),
      velocity f.label.1 f.label.2.2.toAdd (1,0) (0,0)) =
      ((1,0),(0,0),(0,0)) := f.hit
  have u : f.label.1 = unit ℝ := by
    apply Rot.ext <;> simp [act] at e <;> tauto
  rw [u] at e
  simp [unit_act,velocity] at e
  exact Arrow.ext (Prod.ext u (Prod.ext (Multiplicative.toAdd.injective e.1)
    (Multiplicative.toAdd.injective e.2)))

def q := (project (DualNumber ℝ)).toFunctor
def p := (residue ℝ).toFunctor
def e := (zero ℝ).toFunctor

def half : Rot ℝ := ⟨-1,0,by norm_num⟩
def origin : Point (lifted (DualNumber ℝ)) := ⟨(0,0)⟩

def twist : VerticalStack.Witness q p e where
  point := origin
  cell := by
    let f : q.obj origin ⟶ e.obj (p.obj (q.obj origin)) :=
      ⟨(zero ℝ).labels half,by
        change act _ (0,0) = (TrivSqZeroExt.inl 0,TrivSqZeroExt.inl 0)
        simp [act]⟩
    exact ⟨f,Groupoid.inv f,Groupoid.comp_inv f,Groupoid.inv_comp f⟩

theorem extra_loop :
    ¬ (ObjectProperty.ι (VerticalStack.Normal q (splitZero ℝ))).EssSurj := by
  apply VerticalStack.excluded q (splitZero ℝ) twist
  intro h
  have e' : 1 * half = unit ℝ := congrArg Arrow.label h
  rw [one_mul] at e'
  have bad : (-1 : ℝ) = 1 := congrArg Rot.x e'
  norm_num at bad

def three := successor ℝ Bool

def doubled := vertical (DualNumber ℝ)

theorem speed_sum (a b : ℝ) :
    ((add ℝ).toFunctor.map (loop a b)).label.2.toAdd = a + b := rfl

def strictPairs := strictification (project ℝ).toFunctor (project ℝ).toFunctor
  (lift_isos _ (lifts ℝ))

def strictVertical := strictification (project (DualNumber ℝ)).toFunctor
  (zero ℝ).toFunctor (lift_isos _ (lifts _))

theorem associativity (a b c : ℝ) :
    ((add ℝ).toFunctor.map (loop (a+b) c)).label =
      ((add ℝ).toFunctor.map (loop a (b+c))).label :=
  Prod.ext rfl (Multiplicative.toAdd.injective (add_assoc _ _ _))

theorem pasted {α β : VerticalAction.sum ℝ ⟶ VerticalAction.sum ℝ}
    (h : ∀ x, α.app ((pair_square ℝ).compare.obj x) =
      β.app ((pair_square ℝ).compare.obj x)) : α = β :=
  (pair_square ℝ).detect (lifts ℝ) _ _ h

open scoped CategoryTheory.Pseudofunctor.StrongTrans
open Opposite

variable (C : Type) [Category C]
abbrev fixed (V : Type) [Category V] :=
  ((Functor.const Cᵒᵖ).obj (Cat.of V)).toPseudofunctor'

def includePairs : fixed C P ⟶ fixed C (PairTarget ℝ) where
  app _ := (pair_square ℝ).compare.toCatHom
  naturality _ := Iso.refl _
  naturality_id _ := by
    ext
    apply CategoricalPullback.hom_ext <;> apply Orbifolds.SourceLifts.Arrow.ext <;>
      change (1 : Jet ℝ)*1 = 1*1*1 <;> simp
  naturality_comp _ _ := by
    ext
    apply CategoricalPullback.hom_ext <;> apply Orbifolds.SourceLifts.Arrow.ext <;>
      change (1 : Jet ℝ)*1 = 1*1*1*1*1*1 <;> simp

def charts (X : C) : Chart (includePairs C) X where
  left := Cat.of (Point (lifted ℝ))
  right := Cat.of (Point (lifted ℝ))
  base := Cat.of (Point (ordinary ℝ))
  p := (project ℝ).toFunctor
  q := (project ℝ).toFunctor
  model := ((pair_square ℝ).comparison (lifts ℝ)).trans strictPairs.symm
  present := 𝟭 _
  faithful := Functor.FullyFaithful.id _
  triangle := Functor.isoWhiskerLeft (pair_square ℝ).compare strictPairs.counitIso

variable (J : GrothendieckTopology C)
theorem local_pairs : LocalLifts (charts C) J := by
  apply of_local_models
  · intro X b
    refine ⟨X,𝟙 _,?_,b,⟨Iso.refl _⟩⟩
    have e : Sieve.ofArrows _ (fun _ : Unit => 𝟙 X) = ⊤ :=
      Sieve.id_mem_iff_eq_top.mp (Sieve.le_generate _ _ _ ⟨()⟩)
    rw [e]
    exact J.top_mem _
  · intro Y
    exact lift_isos _ (lifts ℝ)

def maps [HasPullbacks C] (T : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}) [T.IsStack J] :
    (fixed C (PairTarget ℝ) ⟶ T) ≌ (fixed C P ⟶ T) :=
  stackDescent (charts C) (local_pairs C J) T

def baseChange := sumNatural (constants ℝ)
def normalized := verticalOnPairs ℝ

theorem two_changes (i j : (pair_square ℝ).compare ⋙ VerticalAction.sum ℝ ≅
    (pair_square ℝ).compare ⋙ VerticalAction.sum ℝ) :
    (pair_square ℝ).descendIso (lifts ℝ) (i ≪≫ j) =
      (pair_square ℝ).descendIso (lifts ℝ) i ≪≫ (pair_square ℝ).descendIso (lifts ℝ) j :=
  (pair_square ℝ).descendIso_trans (lifts ℝ) i j

open SquareKit SmoothAlgebra
attribute [local instance] DualExtension.smoothStructure
abbrev scalarStage : TangentStages.Alg := ⟨ℝ⟩

theorem both_coordinates (a b : ℝ) :
    let j := (mix ℝ).labels (turns a b)
    (spin j.1 j.2.toAdd).y = TangentStages.hom (TangentStages.w scalarStage)
      (axes scalarStage 0 a b) := by
  have h := congrArg Prod.snd (mixed_label scalarStage (turns a b))
  change _ = TangentStages.hom (TangentStages.w scalarStage)
    (axes scalarStage 0 (a*1) (b*1)) at h
  rw [mul_one,mul_one] at h
  exact h

theorem swapped (x b d : ℝ) :
    ProbeTangent.flip (TangentStages.hom (TangentStages.w scalarStage)
      (axes scalarStage x b d)) = (⟨⟨x,b⟩,⟨0,d⟩⟩ : DualNumber (DualNumber ℝ)) :=
  interchange _ _ _ _

theorem on_stage (z : Pairs ℝ) :
    (unpack _).symm ((mix ℝ).points z) =
      (TangentStages.hom (TangentStages.w scalarStage) (axes scalarStage z.1.1 z.2.1.1 z.2.2.1),
       TangentStages.hom (TangentStages.w scalarStage) (axes scalarStage z.1.2 z.2.1.2 z.2.2.2)) :=
  mixed_point scalarStage z

open Manifold
open scoped ContDiff Manifold

theorem twice_source (t : (ℂ × ℝ) × ℂ × ℝ) :
    IsSubmersionAt 𝓘(ℝ,(ℂ × ℝ) × ℂ × ℝ) 𝓘(ℝ,(ℂ × ℝ) × ℂ) ∞ source t ∧
    Function.Surjective (source (E := ℂ × ℝ) (U := ℂ) (V := ℝ)) :=
  ⟨source_submersion _,source_onto⟩

theorem source_derivative (t v : (ℂ × ℝ) × ℂ × ℝ) :
    fderiv ℝ source t v = source v :=
  Prod.ext (congrArg (fun p => p.1.2) (iterate_source t v))
    (congrArg (fun p => p.2.2) (iterate_source t v))

/-- Change from the point to an infinitesimal parameter. -/
theorem thickening (g : Labels ℝ) (z : Pairs ℝ) :
    let f := TangentStages.e.app scalarStage
    let k := (TangentStages.hom f).toAlgHom.toRingHom
    let h := (MixedTransport.dual (TangentStages.hom f)).toAlgHom.toRingHom
    let j := (mix ℝ).labels g
    let p := (mix ℝ).points z
    (mix (DualNumber ℝ)).points ((changePairs k).points z) =
      (push h p.1,push h p.2) ∧
    (mix (DualNumber ℝ)).labels ((changePairs k).labels g) =
      (FormalCircle.map h j.1,Multiplicative.ofAdd (h j.2.toAdd)) :=
  mix_change scalarStage (TangentStages.D.obj scalarStage) (TangentStages.e.app _) g z

def directThickening := reindexSum (constants ℝ)

/-- For the same thickening, a comparison on the vertical strict model
suffices even when the pair functor acts directly on the comparison arrow. -/
def verticalThickening
    (V : NormalTarget ℝ ⥤ NormalTarget (DualNumber ℝ))
    (j : (vertical_square ℝ).compare ⋙ (VerticalStack.comparison _ (splitZero ℝ)).inverse ⋙ V ≅
      (changePairs (constants ℝ)).toFunctor ⋙ (vertical_square (DualNumber ℝ)).compare ⋙
        (VerticalStack.comparison _ (splitZero (DualNumber ℝ))).inverse) :
    reindex (constants ℝ) ⋙ (vertical (DualNumber ℝ)).functor ≅ (vertical ℝ).functor ⋙ V :=
  verticalChange _ _ V (reindexSquare (constants ℝ)) j

/-- The section through the chosen arrow works over a whole double
tangent fibre. No lift is selected separately for each vector. -/
theorem double_section (x : ℂ × ℝ × ℂ) :
    let I := 𝓘(ℝ,ℂ × ℝ × ℂ)
    let J := 𝓘(ℝ,ℂ × ℝ)
    ∃ τ : ℂ × ℝ → ℂ × ℝ × ℂ, τ (source x) = x ∧
      ∀ v : TangentBundle J.tangent (TangentBundle J (ℂ × ℝ)), v.proj.proj = source x →
        tangentMap I.tangent J.tangent (tangentMap I J source)
          (tangentMap J.tangent I.tangent (tangentMap J I τ) v) = v := by
  obtain ⟨τ,e,h⟩ := split_through (source_submersion x)
  refine ⟨τ,e,fun v hv => ?_⟩
  rw [← hv] at h
  exact (h.tangent (v := v.proj) |>.tangent (v := v)).self_of_nhds.2.2

theorem all_velocities (x : ℂ × ℝ × ℂ) :
    Function.Surjective (mfderiv 𝓘(ℝ,ℂ × ℝ × ℂ) 𝓘(ℝ,ℂ × ℝ) source x) :=
  lift_velocity (source_submersion x)

end Examples.SourceLifts
