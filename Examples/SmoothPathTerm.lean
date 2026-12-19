import Examples.SmoothOpenDecode
import SquareKit.Internal.Cubical.SmoothPathSubstitution

/-! A generic crisp path with both endpoints free. Change the type
twice and send the path to reflexivity on the diagonal. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothPathTerm
open CategoryTheory SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical PathTerm
open SmoothOpenCode (A finish Last)
abbrev Two : Names := fun i => match i with
  | .crisp => Bool
  | .ordinary => Empty
abbrev start : Context Unit Two := fun _ _ => A
abbrev middle : Context Unit Two := fun _ _ => A.flat
abbrev arg (i : Bool) : HasType start (.var (i := .crisp) i) A := HasType.var (Γ := start) (i := .crisp) i
abbrev pairAt : Unit → PathBoundary start := fun _ => .ofTerms (arg false) (arg true)
abbrev free : PathTerm start Unit := .var ()

def changeType : Sub Unit Unit Two Two where
  types _ := A.flat
  terms _ := .var

def collapse : Sub Unit Unit Two Last where
  types _ := A.flat
  terms
    | .crisp => fun _ => .box (.var ())
    | .ordinary => fun i => nomatch i

def changeTyped : changeType.Typed start middle := fun i x => HasType.var (Γ := middle) (i := i) x

def collapseTyped : collapse.Typed middle finish := by
  intro i x
  cases i with
  | crisp => exact .box (HasType.var (Γ := finish) (i := .crisp) ())
  | ordinary => cases x

abbrev midway : Unit → PathBoundary middle := fun i => (pairAt i).subst changeTyped
abbrev doneAt : Empty → PathBoundary finish := fun i => nomatch i

def keep : Assignment pairAt midway changeTyped where
  value := .var
  typed _ := .refl _

def close : Assignment midway doneAt collapseTyped where
  value _ := .refl SmoothOpenCode.diagonal
  typed _ := .refl _

theorem identity : free.subst (Assignment.identity pairAt) = free :=
  PathTerm.unit pairAt free

theorem two_steps :
    ((free.subst keep).subst close).box = free.box.subst (keep.paste close).box := by
  rw [PathTerm.paste, box_subst]

universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} (D : N.Decoder E)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (B : Unit → (K ⟶ F.codes)) (η : Env F ρ B finish)

abbrev empty (N : PathCode F) (K : SquareKit.Cubical.Presheaf.Context.{u+1}) :
    Maps N K Empty := fun i => nomatch i

theorem at_diagonal :
    let γ := Sub.act F ρ B η collapseTyped
    let w := close.act ρ B η (empty N K)
    let m := free.subst keep
    Valid ρ _ γ midway w ∧
    PathCode.decoded D ρ _ γ (boxMaps ρ w) m.box =
      ρ ≫ delta ((SmoothOpenCode.diagonal.eval F ρ B η).val.app here ≫ N.marked.reflIndex) ≫
        D.branch.value ≫ D.along ∧
    PathCode.recovery D ρ _ γ (boxMaps ρ w) m.box =
      (D.recovery.crisp.line.reindex
        (ρ ≫ delta ((SmoothOpenCode.diagonal.eval F ρ B η).val.app here ≫ N.marked.reflIndex))).post
        N.code.outerCode.unit := by
  intro γ w m
  obtain ⟨p, q⟩ := decoded_subst close ρ B η (empty N K) D m
  exact ⟨close.valid ρ B η _ (fun i => nomatch i),
    p.symm.trans (decode_box ρ B η (empty N K) D (m.subst close)),
    q.symm.trans (recover_box ρ B η (empty N K) D (m.subst close))⟩

theorem path_at_diagonal :
    let m := free.subst keep
    let w := close.act ρ B η (empty N K)
    PathTerm.eval ρ B η (empty N K) (m.subst close) =
      PathTerm.eval ρ _ (Sub.act F ρ B η collapseTyped) w m ∧
    Over ρ B η N (PathTerm.eval ρ B η (empty N K) (m.subst close))
      ((m.subst close).boundary doneAt) := by
  intro m w
  exact ⟨eval_subst close ρ B η (empty N K) m,
    eval_over ρ B η (empty N K) (P := doneAt) (fun i => nomatch i) (m.subst close)⟩

theorem converted :
    ∃ f : Assignment midway doneAt collapseTyped,
      f.value () = .refl SmoothOpenCode.diagonal.box.counit ∧
      f.act ρ B η (empty N K) = close.act ρ B η (empty N K) := by
  have c := Conv.beta SmoothOpenCode.diagonal
  refine ⟨⟨fun _ => .refl SmoothOpenCode.diagonal.box.counit, fun _ => .congr c c⟩, rfl, ?_⟩
  funext i
  exact congrArg (· ≫ N.marked.reflIndex) (NatTrans.congr_app (c.sound F ρ B η) here)

theorem pasted :
    keep.act ρ _ (Sub.act F ρ B η collapseTyped) (close.act ρ B η (empty N K)) =
      (keep.paste close).act ρ B η (empty N K) :=
  Assignment.act_paste keep close ρ B η _

variable (N : PathCode F)
abbrev points := (paths N.t N.ends).obj here
abbrev name : Unit → (points N ⟶ F.codes) := fun _ => PathTerm.first N ≫ F.family.app here

def environment : Env F (𝟙 (δ (points N))) (name N) start := by
  intro i x
  cases i with
  | ordinary => cases x
  | crisp =>
    cases x
    · refine ⟨delta (PathTerm.first N) ≫ Flat.eval F.total, ?_⟩
      erw [Category.assoc, Flat.eval_over]
      rfl
    · refine ⟨delta (PathTerm.second N) ≫ Flat.eval F.total, ?_⟩
      erw [Category.assoc, Flat.eval_over]
      have t : PathTerm.second N ≫ F.family.app here = PathTerm.first N ≫ F.family.app here := by
        erw [PathTerm.second, PathTerm.first, Category.assoc, Category.assoc]
        exact congrArg (index N ≫ ·) (NatTrans.congr_app N.h.w here)
      exact congrArg delta t

abbrev variableAt : Maps N (points N) Unit := fun _ => 𝟙 _

theorem generic : Valid (𝟙 _) (name N) (environment N) pairAt (variableAt N) := by
  intro i
  have e : (Flat.eval F.total).app here = 𝟙 _ :=
    NatTrans.congr_app (Flat.raw_eval_id F.total) here
  constructor
  · exact (Category.id_comp _).trans
      ((congrArg (PathTerm.first N ≫ ·) e).trans (Category.comp_id _)).symm
  · exact (Category.id_comp _).trans
      ((congrArg (PathTerm.second N ≫ ·) e).trans (Category.comp_id _)).symm

theorem generic_box :
    CodeTerm.Valid (𝟙 _) (name N) (environment N) (fun i => (pairAt i).box)
      (boxMaps (𝟙 _) (variableAt N)) := (generic N).box

theorem changed (k : K ⟶ points N) :
    let j := ρ ≫ delta k
    let e : j ≫ 𝟙 _ = ρ ≫ delta k := Category.comp_id _
    let γ := Env.pre F (𝟙 _) (name N) ρ k j e (environment N)
    let w := restrict k (variableAt N)
    Valid ρ _ γ pairAt w ∧
    PathTerm.eval ρ _ γ w free = k ∧
    boxMaps ρ w = CodeTerm.restrict j (boxMaps (𝟙 _) (variableAt N)) := by
  intro j e γ w
  refine ⟨Valid.pre (𝟙 _) (name N) (environment N) (variableAt N) ρ k j e (generic N),
    ?_, box_pre (𝟙 _) (variableAt N) ρ k j e⟩
  exact (eval_pre (𝟙 _) (name N) (environment N) (variableAt N) ρ k j e free).trans (Category.comp_id _)

end Examples.SmoothPathTerm
