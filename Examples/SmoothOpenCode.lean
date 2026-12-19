import Examples.SmoothNamedCode
import SquareKit.Internal.Cubical.SmoothCodeReflexivity
import SquareKit.Internal.Cubical.SmoothCodeBinder

/-! Change A to Flat B with a free ordinary second argument, then
B to Flat C on the diagonal. Keep the same code-refl through both. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothOpenCode
open CategoryTheory SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
abbrev First : Names := fun i => match i with
  | .crisp => Empty
  | .ordinary => Bool
abbrev Middle : Names := fun _ => Unit
abbrev Last : Names := fun i => match i with
  | .crisp => Unit
  | .ordinary => Empty
abbrev A : Ty Unit := .var ()
abbrev start : Context Unit First := fun _ _ => A.flat
abbrev middle : Context Unit Middle := fun i _ => match i with
  | .crisp => A.flat
  | .ordinary => A.flat.flat
abbrev finish : Context Unit Last := fun _ _ => A.flat

def first : Sub Unit Unit First Middle where
  types _ := A.flat
  terms
    | .crisp => fun x => nomatch x
    | .ordinary => fun b => if b then .var () else .weaken (.box (.var ()))

def second : Sub Unit Unit Middle Last where
  types _ := A.flat
  terms
    | .crisp => fun _ => .box (.var ())
    | .ordinary => fun _ => .weaken (.box (.box (.var ())))

def firstTyped : first.Typed start middle := by
  intro i x
  cases i with
  | crisp => cases x
  | ordinary =>
    cases x
    · exact .weaken (.box (HasType.var (Γ := middle) (i := .crisp) ()))
    · exact HasType.var (Γ := middle) (i := .ordinary) ()

def secondTyped : second.Typed middle finish := by
  intro i x
  cases i with
  | crisp => exact .box (HasType.var (Γ := finish) (i := .crisp) ())
  | ordinary => exact .weaken (.box (.box (HasType.var (Γ := finish) (i := .crisp) ())))

def underBinder (j : Flat.Source.Zone) :
    ((first.lift j).thenSub (second.lift j)).Typed
      (extend start j A) (extend finish j A.flat.flat) :=
  (firstTyped.lift j A).paste (secondTyped.lift j A.flat)

theorem same_lift (j : Flat.Source.Zone) :
    (first.lift j).thenSub (second.lift j) = (first.thenSub second).lift j :=
  Sub.lift_paste first second

abbrev left : HasType start (.var (i := .ordinary) false) A.flat := .var _
abbrev right : HasType start (.var (i := .ordinary) true) A.flat := .var _
abbrev diagonal : HasType finish (.box (.var ())) A.flat.flat := .box (HasType.var (Γ := finish) (i := .crisp) ())

open SquareKit.Cubical.SmoothModes IndexedTree Points StageFilling
universe u
variable (F : FlatCodes.{u+1}) (N : PathCode F)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : Unit → (K ⟶ F.codes))

abbrev pivot : HasType middle (.var (i := .crisp) ()) A.flat :=
  HasType.var (Γ := middle) (i := .crisp) ()

theorem first_stage (η : Env F ρ D middle) :
    ∃ w : X ⟶ Flat.space N.q,
      w ≫ Flat.display N.q = ρ ≫ Flat.raw.map (pivot.eval F ρ D η).val ∧
      w ≫ Flat.change N.h = endpoint F ρ D η (right.subst firstTyped) ∧
      pair F ρ D η (left.subst firstTyped) (right.subst firstTyped) ≫ N.code.outerCode.code =
        w ≫ N.code.innerCode.code :=
  code_first F ρ D N (right.subst firstTyped) η pivot

variable (η : Env F ρ D finish)
abbrev twoSteps :=
  pair F ρ D η ((left.subst firstTyped).subst secondTyped)
    ((right.subst firstTyped).subst secondTyped)
abbrev oneStep :=
  pair F ρ D η (left.subst (firstTyped.paste secondTyped))
    (right.subst (firstTyped.paste secondTyped))

theorem same_pair : twoSteps F ρ D η = oneStep F ρ D η :=
  pair_paste F ρ firstTyped left right secondTyped D η

theorem convert_then_substitute (R : Reflexivity N) :
    R.term ρ D η ((pivot.box.counit.box.weaken).subst secondTyped) =
      R.term ρ (fun x => (second.types x).eval F D) (Sub.act F ρ D η secondTyped)
        (boxed pivot) := by
  have c := ((Conv.beta pivot).box.weaken).subst secondTyped
  exact (R.term_conv ρ D η _ _ c).trans (R.term_subst ρ (boxed pivot) D η secondTyped)

theorem second_stage :
    ∃ z : δ K ⟶ N.B, z ≫ N.q = Flat.raw.map (diagonal.eval F ρ D η).val ∧
      z ≫ N.l = (diagonal.eval F ρ D η).val ∧
      twoSteps F ρ D η ≫ N.code.outerCode.code = oneStep F ρ D η ≫ N.code.outerCode.code ∧
      twoSteps F ρ D η ≫ N.code.outerCode.code =
        ρ ≫ Flat.raw.map z ≫ N.branch.code := by
  obtain ⟨z, a, b, c⟩ := code_both F ρ D N η diagonal diagonal
  exact ⟨z, a, b, congrArg (· ≫ N.code.outerCode.code) (same_pair F ρ D η), c⟩
end Examples.SmoothOpenCode

namespace Examples.SmoothOpenCode
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax IndexedTree Points StageFilling
universe u
variable (F : FlatCodes.{u+1})

theorem from_decoder (s : SmallFibers.{u+1,u} F.family)
    (C₀ : LocalCode F.operations Mixed.Decoding.decoderOps.{u} :=
      Mixed.Decoding.classifyLocal s F.operations) :
    ∃ N : PathCode F, Flat.ByElimination N.h N.branch N.code ∧
        Nonempty (Reflexivity N) := by
  let h := IsPullback.of_hasPullback F.family (delta (F.family.app here))
  let q := pullback.snd F.family (delta (F.family.app here))
  have a : IsPullback (pullback.fst F.family (delta (F.family.app here))) q F.family
      (Flat.raw.map F.family ≫ Flat.eval (δ F.codes)) := by
    erw [Flat.eval_constant, Category.comp_id]
    exact h
  obtain ⟨x, b, w, M⟩ := Triple.generic a (IsPullback.of_hasPullback q (delta (q.app here)))
  obtain ⟨N, W, _, _, _, _, _, _, _, _, _, z, _, _, _, _, over, _, computes⟩ :=
    SmoothNamedCode.diagonal_decode F.operations s h w M C₀
      (Types.flatten (Types.path h M F.operations s))
  exact ⟨⟨s, _, _, _, _, x, h, w, _, _, b, M, N⟩, W, ⟨⟨z, over, computes⟩⟩⟩

variable {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : Unit → (K ⟶ F.codes)) (η : Env F ρ D finish)

theorem term_at_diagonal (N : PathCode F) (R : Reflexivity N) :
    let t := R.term ρ D η (left.subst (firstTyped.paste secondTyped))
    t ≫ N.code.outerCode.display = twoSteps F ρ D η ∧
      t ≫ N.code.outerCode.display = oneStep F ρ D η ∧
      (t ≫ N.code.outerCode.front) ≫ Mixed.Decoding.localMap =
        twoSteps F ρ D η ≫ N.code.outerCode.code ∧
      t ≫ N.code.outerCode.front =
        ρ ≫ delta ((diagonal.eval F ρ D η).val.app here) ≫ N.reflName := by
  intro t
  have z : t ≫ N.code.outerCode.display = oneStep F ρ D η :=
    R.term_over ρ D η (boxed diagonal)
  have p := z.trans (same_pair F ρ D η).symm
  refine ⟨p, z, ?_, R.at_box ρ D η diagonal⟩
  exact (R.named ρ D η (boxed diagonal)).trans
    (congrArg (· ≫ N.code.outerCode.code) (same_pair F ρ D η).symm)

theorem actual : ∃ N : PathCode flatCodes.{u},
    Flat.ByElimination N.h N.branch N.code ∧ Nonempty (Reflexivity N) :=
  from_decoder _ Types.small Types.own
end Examples.SmoothOpenCode

namespace Examples.SmoothOpenCode
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax IndexedTree Points StageFilling SectionSpace
universe u

abbrev ordinary : HasType middle (.var (i := .ordinary) ()) A.flat.flat :=
  HasType.var (Γ := middle) (i := .ordinary) ()

theorem no_box {i : Flat.Source.Zone} (x : Raw Unit (More Middle .crisp) i) :
    x.shape ≠ .box ((Raw.var (α := Unit) (V := Middle) (i := .ordinary) ()).subst (wk .crisp)).shape :=
  x.no_ordinary

variable (F : FlatCodes.{u+1}) (N : PathCode F)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : Unit → (K ⟶ F.codes)) (η : Env F ρ D middle)

open Binder
theorem constant_body :
    applySection (forget F ρ D A.flat) _
      (abstractBody F ρ D η A.flat (ordinary.wk .crisp A.flat))
      (argument F ρ D A.flat (pivot.eval F ρ D η)) ≫
      pullback.fst F.family (resultName F ρ D A.flat A.flat.flat) =
        (ordinary.eval F ρ D η).val := by
  refine (application F ρ D η A.flat pivot (ordinary.wk .crisp A.flat)).trans ?_
  exact HasType.eval_ext F ρ D η _ ordinary rfl rfl

theorem carry_code (w : X ⟶ N.code.outerCode.space)
    (h : w ≫ N.code.outerCode.display =
      pair F ρ D η (left.subst firstTyped) (right.subst firstTyped)) :
    applySection (forget F ρ D A.flat) _
      (currySection _ _ (carry A.flat (left.subst firstTyped) (right.subst firstTyped) N ρ D η w h))
      (argument F ρ D A.flat (pivot.eval F ρ D η)) ≫
      pullback.fst N.code.outerCode.display
        (target A.flat (left.subst firstTyped) (right.subst firstTyped) ρ D η) = w :=
  captured A.flat pivot (left.subst firstTyped) (right.subst firstTyped) N ρ D η w h

end Examples.SmoothOpenCode

namespace Examples.SmoothOpenCode
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp IndexedTree Points
  StageFilling Presheaf Mixed Decoding
universe u

variable {K L : SquareKit.Cubical.Presheaf.Context.{u+1}} {X Y : Ordinary.{u+1}}
    {p : X ⟶ δ K} {q : Y ⟶ δ L} {P : LocalOperations p}
    (N : LocalCode P decoderOps.{u}) {k : L ⟶ K} {m : Y ⟶ X}
    (h : IsPullback m q p (delta k))

theorem flat_argument :
    IsPullback (Types.flatMap (Types.classified (N.pre h))) (Flat.display q)
      Types.family (delta ((N.pre h).code.app here ≫ Types.nextType)) ∧
    Types.flatMap (Types.classified (N.pre h)) =
      Flat.change h ≫ Types.flatMap (Types.classified N) ∧
    Flat.box q ≫ Types.flatMap (Types.classified (N.pre h)) =
      Flat.raw.map (m ≫ Types.classifying N) ≫ Flat.box Types.family ≫ Types.nextMap := by
  refine ⟨Types.flat_square _, ?_, ?_⟩
  · refine Eq.trans ?_ (Types.flat_pre h (Types.classified N))
    exact congrArg (· ≫ Types.nextMap)
      (Flat.change_eq (Types.classified (N.pre h))
        (Flat.composite h (Types.classified N)) (Types.classifying_pre N h))
  · exact (Types.box_pre _).trans (by rw [Types.classifying_pre N h])

theorem read_argument (F : FlatCodes.{u+1}) {t : K ⟶ F.codes} (x : FlatCodes.Value F (delta t)) :
    FlatCodes.Value.read (b := delta t) x.box = Flat.introMap F.family x.val ∧
      FlatCodes.Value.counit (b := delta t) x.box = x :=
  ⟨x.read_box, x.counit_box⟩

end Examples.SmoothOpenCode

namespace Examples.SmoothOpenCode
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax IndexedTree Points
  StageFilling Mixed Flat
universe u
variable {F : FlatCodes.{u+1}} (N : PathCode F)
abbrev path := Types.path N.h N.marked F.operations N.small

theorem branch_type :
    (box N.q ≫ N.code.first) ≫ N.code.outerCode.code =
      delta ((path N).code.app here ≫ Types.nextType) ≫ Flat.eval PatchCode.V :=
  Types.at_code N.h N.marked F.operations N.small N.code

theorem branch_term {J : SquareKit.Cubical.Presheaf.Context.{u+1}}
    {t : J ⟶ N.B.obj here} (w : δ J ⟶ Vertical.paths N.t N.ends)
    (e : w ≫ Vertical.proj N.t N.ends = delta t) :
    (introMap (Vertical.proj N.t N.ends) w ≫ N.code.innerCode.unit ≫ N.code.outerCode.unit) ≫
      N.code.outerCode.front = (Types.term (path N) w e).box.val ≫ pullback.fst _ _ :=
  Types.at_term N.h N.marked F.operations N.small N.code w e

theorem branch_refl :
    N.reflName = (Types.term (path N) (t := N.x.app here) N.marked.reflPath
      N.marked.refl_over).box.val ≫ pullback.fst _ _ :=
  Types.compositional_box (path N) (t := N.x.app here) N.marked.reflPath N.marked.refl_over

end Examples.SmoothOpenCode
