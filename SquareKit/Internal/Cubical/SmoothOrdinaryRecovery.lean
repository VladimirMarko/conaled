import SquareKit.Internal.Cubical.SmoothOpenDecode

/-! Construct decode-encode by Cubical Path induction at an ordinary
first endpoint. Keep the same decoder, encoder and encode-decode line. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.EquivalenceSpace
open CategoryTheory Limits IndexedTree FunctionGraph DisplayedFiber
universe u
variable {W T A : Ordinary.{u}} {t : T ⟶ W} {a : A ⟶ W}
    {e : T ⟶ A} (v : VerticalInverse t a e) {F : Composition a} {G : Composition t}
    (hF : F.Lawful) (hG : G.Lawful)

def ReadsCenter (z : W ⟶ total t a) (g : A ⟶ T) (L : Line A A) : Prop :=
  ∃ (i : W ⟶ functions t a) (w : i ≫ base t a = 𝟙 _) (h : z ≫ forget t a = i),
    let c := centerAt (square w a) (fibers t a) z h
    c ≫ source (over t a) = g ≫ sectionOf w t ∧ c ≫ fibers t a = sectionOf w a ∧
      (family (over t a)).line c = L.post (sectionOf w a)

include hF hG in
theorem represents_center :
    ∃ z : W ⟶ total t a, Represents t a (𝟙 _) z t a e (𝟙 _) (𝟙 _) ∧ ReadsCenter z v.inv v.right := by
  obtain ⟨z, i, w, h, a₀, b, c⟩ := introduce v hF hG
  refine ⟨z, ?_, i, w, h, c⟩
  subst i
  exact ⟨v.over, a₀, _, _, square w t, square w a, b, pullback.lift_snd _ _ _, pullback.lift_snd _ _ _⟩

end SquareKit.Cubical.SmoothModes.EquivalenceSpace

namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Flat Recenter Vertical
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} (D : N.Decoder E)

abbrev pairFilling (F : FlatCodes.{u+1}) :=
  Composition.pull_lawful (Flat.filled F.operations.lawful)
    (IsPullback.of_hasPullback (Flat.display F.family) (Flat.display F.family)).flip

abbrev basedPaths (F : FlatCodes.{u+1}) := singleton (diag_over F.family)
abbrev encodeLine := codeLift (diag_over F.family)
  (Composition.pull Decoding.local_lawful N.code.outerCode.decoded) D.over
abbrev reversedAt (r : Flat.space F.family ⟶ (basedPaths F).total) :=
  ((encodeLine D).reindex r).reverse
abbrev motive := Recenter.recover_along (diag_over F.family) D.laws
abbrev motiveComposition := Vertical.compose (motive D).section_right
  (Composition.pull_lawful ((basedPaths F).lawful (pairFilling F)) (IsPullback.of_hasPullback _ _))

structure OrdinaryRecovery where
  point : Flat.space F.family ⟶ (basedPaths F).total
  over : point ≫ pairPaths F.family = diag F.family
  constant : (basedPaths F).line point = Line.const (diag F.family)
  atBox : D.based.reflBox ≫ D.along = Flat.box F.family ≫ point
  decodeRefl : Line (Flat.space F.family) (basedPaths F).total
  above : decodeRefl.Above (pairPaths F.family) (Line.const (diag F.family))
  start : decodeRefl.atEnd false = D.sectionMap ≫ D.decode
  finish : decodeRefl.atEnd true = point
  restrict : decodeRefl.reindex (Flat.box F.family) = D.branch.beta.post D.along
  base : PathComposite (pairPaths F.family) (point ≫ pairPaths F.family)
    ((reversedAt D point).post D.decode) decodeRefl
  datum : Flat.space F.family ⟶ (motive D).total
  read : (motive D).line datum = base.path
  induction : Induction (motiveComposition D) point (pairPaths F.family ≫ pairBase F.family) datum
  laws : VerticalInverse N.code.outerCode.display (pairPaths F.family) D.decode
  encoder : laws.inv = D.laws.inv
  left : laws.left = D.laws.left
  right : laws.right = (motive D).line (induction.lift.atEnd true)

theorem ordinary_recovery : Nonempty (OrdinaryRecovery D) := by
  obtain ⟨r, h, u, w, L, a, d, t, s⟩ := D.beta N.center
  obtain ⟨_, _, _, v, l, k⟩ :=
    Recenter.encode_refl (diag_over F.family) N.code.outerCode.filled D.over h u
  have p : ((reversedAt D r).post D.decode).Above (pairPaths F.family)
      (Line.const (r ≫ pairPaths F.family)) :=
    fun x j => (congrArg (fun g => atLabel g ((reversedAt D r).val x j)) D.laws.over).trans (v x j)
  have a' : L.Above (pairPaths F.family) (Line.const (r ≫ pairPaths F.family)) := by
    rw [h]
    exact a
  obtain ⟨B⟩ := compose_lines ((basedPaths F).lawful (pairFilling F)) p a'
    ((congrArg (· ≫ D.decode) k).trans d.symm)
  have z : B.path.atEnd false = r ≫ D.laws.inv ≫ D.decode := by
    refine B.start.trans ?_
    exact (congrArg (· ≫ D.decode) (l.trans (congrArg (r ≫ ·) D.encode.symm))).trans (Category.assoc _ _ _)
  obtain ⟨y, I, V, b, c, f, g⟩ := Recenter.decode_encode (diag_over F.family) D.laws h
    (pairFilling F) B.path B.above z (B.finish.trans t)
  exact ⟨⟨r, h, u, w, L, a, d, t, s, B, y, b, I, V, c, f, g⟩⟩

namespace OrdinaryRecovery
open FunctionGraph DisplayedFiber EquivalenceSpace
variable {D} (R : OrdinaryRecovery D)

theorem at_refl {X : Ordinary.{u+1}} (x : X ⟶ Flat.space F.family) :
    let L := R.induction.beta.reindex x
    L.Above (motive D).display (Line.const (x ≫ R.point)) ∧
    (motive D).line (L.atEnd false) = R.laws.right.reindex (x ≫ R.point) ∧
    (motive D).line (L.atEnd true) = R.base.path.reindex x := by
  obtain ⟨o, a, b⟩ := R.induction.compute x
  refine ⟨o, ?_, ?_⟩
  · rw [a, Along.line_pre, R.right]
  · rw [b, Along.line_pre, R.read]

theorem equivalence :
    ∃ z : args F ⟶ EquivalenceSpace.total N.code.outerCode.display (pairPaths F.family),
      EquivalenceSpace.Represents N.code.outerCode.display (pairPaths F.family) (𝟙 _) z
        N.code.outerCode.display (pairPaths F.family) D.decode (𝟙 _) (𝟙 _) ∧
      ReadsCenter z D.laws.inv ((motive D).line (R.induction.lift.atEnd true)) := by
  obtain ⟨z, a, b⟩ := represents_center R.laws
    ((basedPaths F).lawful (pairFilling F)) N.code.outerCode.filled
  rw [R.encoder, R.right] at b
  exact ⟨z, a, b⟩

end OrdinaryRecovery

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
