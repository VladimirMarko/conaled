import SquareKit.Internal.Cubical.SmoothPatchDiagonal
import SquareKit.Internal.Cubical.SmoothLocalExtension

/-! Connect arbitrary lifts through patch data and lift moving filled codes. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.PatchCode
open CategoryTheory Limits IndexedTree Decoding Realign PatchLine PathStart
universe u
variable {W A : Ordinary.{u+1}} {π : A ⟶ W} {α : A ⟶ codeSpace}
    {σ : W ⟶ baseCodes} (e : IsPullback α π decoderMap σ)

abbrev encodeLine (e : IsPullback α π decoderMap σ) (K : PatchLine π) :=
  (equiv ((change π).paste_horiz e)).symm K.patch

def line (e : IsPullback α π decoderMap σ) (K : PatchLine π) : Line W V :=
  Line.fromTrace (encodeLine e K).val

theorem line_above (K : PatchLine π) : (line e K).Above drop (Line.const σ) := by
  intro X I x r
  exact congrArg (fun t : cylinder W ⟶ baseCodes => atLabel t (X := X) (I := I) ⟨x, rfl, r⟩)
    (encodeLine e K).property

theorem line_end (K : PatchLine π) (i : Bool) :
    (line e K).atEnd i = ((equiv e).symm (K.atEnd i)).val := by
  let z : choices σ := ⟨(line e K).atEnd i, Line.Above.atEnd (line_above e K) i⟩
  have h := decode_pre ((change π).paste_horiz e) (endpoint_square π i) e
    (by rw [← Category.assoc]; rfl) (encodeLine e K) z rfl
  have d : decode ((change π).paste_horiz e) (encodeLine e K) = K.patch :=
    (equiv _).apply_symm_apply _
  rw [d] at h
  exact congrArg Subtype.val ((equiv e).symm_apply_eq.mpr h).symm

include e in
theorem connect (x y : choices σ) :
    ∃ L : Line W V, L.Above drop (Line.const σ) ∧ L.atEnd false = x.val ∧ L.atEnd true = y.val := by
  let S := equiv e x
  let R := equiv e y
  let a := entryLeg R S
  let b := spliceLeg R S false
  let c := spliceLeg R S true
  let d := exitLeg R S
  have h := Composition.homogeneous_lawful lawful.{u}
  have k : (line e a).atEnd false = (line e b).atEnd false := by
    rw [line_end, line_end, show a.atEnd false = b.atEnd false from entry_splice R S]
  let T := changeStart _ _ composition.homogeneous (line_above e b) (line_above e a) k
  have ht : T.Above drop (Line.const σ) := above _ _ (line_above e b) (line_above e a) k h
  have s : T.atEnd true = (line e c).atEnd false := by
    refine (one _ _ (line_above e b) (line_above e a) k h).trans ?_
    rw [line_end, line_end, show b.atEnd true = c.atEnd false from splice_middle R S]
  obtain ⟨U, hu, u₀, u₁⟩ := change_end h ht (line_above e c) s
  have t : U.atEnd true = (line e d).atEnd false := by
    rw [u₁, line_end, line_end, show c.atEnd true = d.atEnd false from splice_exit R S]
  obtain ⟨Z, hz, z₀, z₁⟩ := change_end h hu (line_above e d) t
  refine ⟨Z, hz, z₀.trans (u₀.trans ((zero _ _ (line_above e b) (line_above e a) k h).trans ?_)), z₁.trans ?_⟩
  · rw [line_end, show a.atEnd true = S from entry_end R S]
    exact congrArg Subtype.val ((equiv e).symm_apply_apply x)
  · rw [line_end, show d.atEnd true = R from exit_end R S]
    exact congrArg Subtype.val ((equiv e).symm_apply_apply y)

abbrev pairBase := pullback.fst drop.{u} drop ≫ drop
abbrev pairSolution := connect (IsPullback.of_hasPullback decoderMap pairBase.{u})
  ⟨pullback.fst _ _, rfl⟩ ⟨pullback.snd _ _, pullback.condition.symm⟩

def vertical (x y : W ⟶ V) (h : x ≫ drop = y ≫ drop) :=
  pairSolution.choose.reindex (pullback.lift x y h)

theorem vertical_above (x y : W ⟶ V) (h : x ≫ drop = y ≫ drop) :
    (vertical x y h).Above drop (Line.const (x ≫ drop)) := by
  have k : pullback.lift x y h ≫ pairBase = x ≫ drop :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ drop) (pullback.lift_fst _ _ _))
  intro X I a t
  exact (pairSolution.choose_spec.1 (atLabel (pullback.lift x y h) a) t).trans
    (congrArg (fun m => atLabel m a) k)

theorem vertical_start (x y : W ⟶ V) (h : x ≫ drop = y ≫ drop) :
    (vertical x y h).atEnd false = x :=
  (congrArg (pullback.lift x y h ≫ ·) pairSolution.choose_spec.2.1).trans (pullback.lift_fst _ _ _)

theorem vertical_finish (x y : W ⟶ V) (h : x ≫ drop = y ≫ drop) :
    (vertical x y h).atEnd true = y :=
  (congrArg (pullback.lift x y h ≫ ·) pairSolution.choose_spec.2.2).trans (pullback.lift_snd _ _ _)

theorem vertical_pre {P : Ordinary.{u+1}} (x y : W ⟶ V) (h : x ≫ drop = y ≫ drop)
    (s : P ⟶ W) (k : (s ≫ x) ≫ drop = (s ≫ y) ≫ drop) :
    (vertical x y h).reindex s = vertical _ _ k := by
  have a : s ≫ pullback.lift x y h = pullback.lift _ _ k := by
    apply pullback.hom_ext <;> simp
  exact congrArg pairSolution.choose.reindex a

theorem lift_line (L : Line W baseCodes) {x y : W ⟶ V}
    (hx : x ≫ drop = L.atEnd false) (hy : y ≫ drop = L.atEnd true) :
    ∃ K : Line W V, K.Above drop L ∧ K.atEnd false = x ∧ K.atEnd true = y := by
  let T := composition.followLine L x hx
  have ht : T.Above drop L := Composition.followLine_over _ lawful hx
  obtain ⟨U, hu, u₀, u₁⟩ := connect (IsPullback.of_hasPullback decoderMap (L.atEnd true))
    ⟨T.atEnd true, Line.Above.atEnd ht true⟩ ⟨y, hy⟩
  obtain ⟨K, hk, k₀, k₁⟩ := change_end (Composition.homogeneous_lawful lawful) ht hu u₀.symm
  exact ⟨K, hk, k₀.trans (Composition.followLine_start _ lawful hx), k₁.trans u₁⟩

end SquareKit.Cubical.SmoothModes.Mixed.PatchCode
