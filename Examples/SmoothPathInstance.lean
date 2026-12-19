import Examples.SmoothPathTerm
import SquareKit.Internal.Cubical.SmoothPathInstance

/-! Replace the type by Flat and its first endpoint by a box twice.
Keep the second endpoint and path free until specializing to reflexivity. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothPathInstance
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical PathTerm
open SmoothOpenCode (A)
open SmoothPathTerm (Two start pairAt free)

def stage (a : Ty Unit) : Context Unit Two := fun i x => match i with
  | .ordinary => nomatch x
  | .crisp => if x then a else A

def step : Sub Unit Unit Two Two where
  types _ := A.flat
  terms
    | .ordinary => fun x => nomatch x
    | .crisp => fun x => if x then .var true else .box (.var false)

def one : step.Typed start (stage A.flat) := by
  intro i x
  cases i with
  | ordinary => cases x
  | crisp =>
    cases x
    · exact .box (HasType.var (Γ := stage A.flat) (i := .crisp) false)
    · exact HasType.var (Γ := stage A.flat) (i := .crisp) true

def two : step.Typed (stage A.flat) (stage A.flat.flat) := by
  intro i x
  cases i with
  | ordinary => cases x
  | crisp =>
    cases x
    · exact .box (HasType.var (Γ := stage A.flat.flat) (i := .crisp) false)
    · exact HasType.var (Γ := stage A.flat.flat) (i := .crisp) true

abbrev mid : Unit → PathBoundary (stage A.flat) := fun i => (pairAt i).subst one
abbrev last : Unit → PathBoundary (stage A.flat.flat) := fun i => (mid i).subst two

def once : Assignment pairAt mid one := ⟨.var, fun _ => .refl _⟩
def again : Assignment mid last two := ⟨.var, fun _ => .refl _⟩

universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} (D : N.Decoder E)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (B : Unit → (K ⟶ F.codes)) (η : Env F ρ B (stage A.flat.flat))
    (w : Maps N K Unit) (o : Valid ρ B η last w)

abbrev successive :=
  let ζ := Sub.act F ρ B η two
  let v := again.act ρ B η w
  arguments ρ _ (Sub.act F ρ _ ζ one) (once.act ρ _ ζ v)
    (once.valid ρ _ ζ v (again.valid ρ B η w o)) free

abbrev direct :=
  arguments ρ _ (Sub.act F ρ B η (one.paste two)) ((once.paste again).act ρ B η w)
    ((once.paste again).valid ρ B η w o) free

theorem agree : successive ρ B η w o = direct ρ B η w o :=
  arguments_paste once again ρ free B η w o

theorem coordinates :
    let a := successive ρ B η w o
    a.name = A.flat.flat.eval F B ∧
    a.left = (η .crisp false).box.box.val.app here ∧
    a.right = (η .crisp true).val.app here ∧ a.path = w () :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem applications :
    let a := successive ρ B η w o
    let b := direct ρ B η w o
    a.Both D ∧ a.boxPath D = b.boxPath D ∧ a.boxBeta D = b.boxBeta D ∧
      a.recovery D = b.recovery D ∧ a.recoveryBeta D = b.recoveryBeta D := by
  intro a b
  have h : a = b := agree ρ B η w o
  rw [h]
  exact ⟨b.both D, rfl, rfl, rfl, rfl⟩

section
variable (N : PathCode F) (c : F.Value (delta (B ())))

abbrev context := pullback (PathTerm.first N) (c.box.box.val.app here)
abbrev source := pullback.snd (PathTerm.first N) (c.box.box.val.app here)
abbrev path := pullback.fst (PathTerm.first N) (c.box.box.val.app here)
abbrev names : Unit → (context B N c ⟶ F.codes) := fun _ => source B N c ≫ B ()

def environment : Env F (𝟙 (δ (context B N c))) (names B N c) (stage A.flat.flat) := by
  intro i x
  cases i with
  | ordinary => cases x
  | crisp =>
    cases x
    · exact c.pre (delta (source B N c))
    · refine ⟨delta (path B N c ≫ PathTerm.second N) ≫ Flat.eval F.total, ?_⟩
      erw [Category.assoc, Flat.eval_over]
      have t : PathTerm.second N ≫ F.family.app here = PathTerm.first N ≫ F.family.app here := by
        erw [PathTerm.second, PathTerm.first, Category.assoc, Category.assoc]
        exact congrArg (index N ≫ ·) (NatTrans.congr_app N.h.w here)
      have l : path B N c ≫ PathTerm.first N = source B N c ≫ c.box.box.val.app here :=
        pullback.condition
      have u : (path B N c ≫ PathTerm.second N) ≫ F.family.app here =
          source B N c ≫ (B () ≫ F.nextType) ≫ F.nextType := by
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (path B N c ≫ ·) t).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ F.family.app here) l).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        exact congrArg (source B N c ≫ ·) (NatTrans.congr_app c.box.box.property here)
      exact congrArg delta u

theorem open_path :
    Valid (𝟙 _) (names B N c) (environment B N c) last (fun _ => path B N c : Maps N (context B N c) Unit) := by
  intro i
  have e : (Flat.eval F.total).app here = 𝟙 _ :=
    NatTrans.congr_app (Flat.raw_eval_id F.total) here
  constructor
  · exact pullback.condition
  · exact ((congrArg ((path B N c ≫ PathTerm.second N) ≫ ·) e).trans (Category.comp_id _)).symm
end

theorem reflexivity (p : w () = (η .crisp false).box.box.val.app here ≫ N.marked.reflIndex) :
    let a := successive ρ B η w o
    let e := AtType.recover_along D.based.laws D.recovery.branch
    (a.boxBeta D).atEnd false = a.boxPath D ∧ (a.boxBeta D).atEnd true = delta a.left ≫ D.base ∧
    e.line ((a.recoveryBeta D).atEnd false) = a.recovery D ∧
    e.line ((a.recoveryBeta D).atEnd true) = D.recovery.leftBase.path.reindex (delta a.left) := by
  intro a e
  have h : a.path = a.left ≫ N.marked.reflIndex := p
  obtain ⟨l, r⟩ := a.box_refl D h
  exact ⟨l, r, a.recovery_refl D h⟩

abbrev single : Context Unit SmoothOpenCode.Last := fun _ _ => A
abbrev center : HasType single (.var (i := .crisp) ()) A :=
  HasType.var (Γ := single) (i := .crisp) ()

def close : Sub Unit Unit Two SmoothOpenCode.Last where
  types := Ty.var
  terms
    | .ordinary => fun x => nomatch x
    | .crisp => fun x => if x then .box (.box (.var ())) else .var ()

def typed : close.Typed (stage A.flat.flat) single := by
  intro i x
  cases i with
  | ordinary => cases x
  | crisp =>
    cases x
    · exact center
    · exact center.box.box

abbrev noPaths : Empty → PathBoundary single := fun i => nomatch i
def diagonal : Assignment last noPaths typed where
  value _ := .refl center.box.box
  typed _ := .refl _

theorem compute (γ : Env F ρ B single) :
    let ζ := Sub.act F ρ B γ typed
    let v := diagonal.act ρ B γ (SmoothPathTerm.empty N K)
    let t := diagonal.valid ρ B γ (SmoothPathTerm.empty N K) (fun i => nomatch i)
    let a := successive ρ _ ζ v t
    let e := AtType.recover_along D.based.laws D.recovery.branch
    (a.boxBeta D).atEnd false = a.boxPath D ∧ (a.boxBeta D).atEnd true = delta a.left ≫ D.base ∧
    e.line ((a.recoveryBeta D).atEnd false) = a.recovery D ∧
    e.line ((a.recoveryBeta D).atEnd true) = D.recovery.leftBase.path.reindex (delta a.left) := by
  intro ζ v t a e
  exact reflexivity D ρ _ ζ v t rfl

end Examples.SmoothPathInstance
