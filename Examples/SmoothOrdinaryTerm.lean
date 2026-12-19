import Examples.SmoothOpenVariable
import SquareKit.Internal.Cubical.SmoothOrdinaryTransport

/-! Replace the ordinary code variable by an encoding and the ordinary
path variable by a decoding, then close both on the diagonal. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothOrdinaryTerm
open CategoryTheory SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling PathCode SmoothOpenCode OrdinaryTerm

abbrev Both : Kind → Type := fun _ => Unit
abbrev Neither : Kind → Type := fun _ => Empty
abbrev initial : Declarations start Both := fun _ => SmoothOpenVariable.initial
abbrev midway : Declarations middle Both := fun _ => SmoothOpenVariable.midway
abbrev last : Declarations finish Neither := fun _ => SmoothOpenVariable.final

def cross : Assignment initial midway firstTyped where
  value
    | .code, _ => .encode (.var ())
    | .path, _ => .decode (.var ())
  typed s i := by cases s <;> exact .refl _

def close : Assignment midway last secondTyped where
  value s _ := .refl s (boxed SmoothOpenCode.diagonal)
  typed _ _ := .refl _

abbrev c : Term start Both .code := .var ()
abbrev p : Term start Both .path := .var ()

theorem exchange :
    c.decode.subst cross = .decode (.encode (.var ())) ∧
    p.encode.subst cross = .encode (.decode (.var ())) := ⟨rfl, rfl⟩

theorem include_close (t : CodeTerm middle Unit) :
    (embed (I := Both) t).subst close = embed (t.subst SmoothOpenVariable.close) :=
  embed_subst close SmoothOpenVariable.close (fun _ => rfl) t

universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    {D : N.Decoder E} (R : OrdinaryRecovery D)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (U : Unit → (K ⟶ F.codes)) (η : Env F ρ U middle)
    (w : Maps N X Both) (o : Valid ρ U η midway w)

theorem old_code (t : CodeTerm middle Unit) :
    (embed t).boundary midway = t.boundary SmoothOpenVariable.midway ∧
    eval R ρ U η w (embed t) = CodeTerm.eval ρ U η (PathCode.reflexivity D) (w .code) t :=
  ⟨embed_boundary midway t, eval_embed R ρ U η w t⟩

theorem identity_and_type {s} (t : Term start Both s) :
    t.subst (Assignment.identity initial) = t ∧
    Boundary.Same ((t.subst cross).boundary midway) ((t.boundary initial).subst firstTyped) :=
  ⟨t.unit initial, t.typed cross⟩

include o in
theorem change {L : SquareKit.Cubical.Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}}
    (π : Y ⟶ δ L) (k : L ⟶ K) (j : Y ⟶ X) (e : j ≫ ρ = π ≫ delta k)
    {s} (t : Term middle Both s) :
    let a := Env.pre F ρ U π k j e η
    Valid π _ a midway (OrdinaryTerm.restrict j w) ∧
    eval R π _ a (OrdinaryTerm.restrict j w) t = j ≫ eval R ρ U η w t ∧
    recovery R π _ a (OrdinaryTerm.restrict j w) t = (recovery R ρ U η w t).reindex j :=
  ⟨o.pre ρ U η w π k j e, eval_pre R ρ U η w π k j e t, recovery_pre R ρ U η w π k j e t⟩

include o in
theorem open_paths :
    let a := Sub.act F ρ U η firstTyped
    let z := cross.act R ρ U η w
    Valid ρ _ a initial z ∧
    eval R ρ U η w (c.decode.subst cross) = eval R ρ _ a z c.decode ∧
    eval R ρ U η w (p.encode.subst cross) = eval R ρ _ a z p.encode ∧
    recovery R ρ U η w (p.subst cross) = recovery R ρ _ a z p ∧
    recovery R ρ U η w (c.subst cross) = recovery R ρ _ a z c :=
  ⟨cross.valid R ρ U η w o, eval_subst cross R ρ U η w _, eval_subst cross R ρ U η w _,
    recovery_subst cross R ρ U η w _, recovery_subst cross R ρ U η w _⟩

include o in
theorem decoded_transport (C : N.PartialCode) :
    let t := p.subst cross
    let b := t.boundary midway
    ∃ (j : Limits.pullback Mixed.Decoding.localMap (C.family ρ U η b.left) ⟶ N.code.outerCode.space)
      (e : N.code.outerCode.name.Restricts (Mixed.decodeName (C.family ρ U η b.left))
        (PartialCode.arguments ρ U η b.left) j)
      (x : X ⟶ (Recenter.singleton (PartialCode.pointOver ρ U η b.left)).total),
      eval R ρ U η w (p.encode.subst cross) = (x ≫ (C.transport ρ U η b.left D e).atEnd true) ≫ j := by
  obtain ⟨j, e, _, x, _, _, _, _, _, d, _⟩ := by_transport R ρ U η w o C (p.subst cross)
  exact ⟨j, e, x, d⟩

variable (ζ : Env F ρ U finish)
abbrev empty (N : PathCode F) (X : Ordinary.{u+1}) : Maps N X Neither := fun _ i => nomatch i

theorem assigned_twice :
    cross.act R ρ _ (Sub.act F ρ U ζ secondTyped) (close.act R ρ U ζ (empty N X)) =
      (cross.paste close).act R ρ U ζ (empty N X) :=
  Assignment.act_paste cross close R ρ U ζ (empty N X)

include o in
theorem open_recovery {s} (t : Term start Both s) :
    let H := recovery R ρ U η w (t.subst cross)
    H.Above (OrdinaryTerm.display N s)
      (Line.const (CodeTerm.argsAt ρ U η ((t.subst cross).boundary midway))) ∧
    H.atEnd false = eval R ρ U η w (t.subst cross).roundTrip ∧
    H.atEnd true = eval R ρ U η w (t.subst cross) :=
  recovery_ends R ρ U η w o _

theorem at_refl :
    let u := endpoint F ρ U ζ (boxed SmoothOpenCode.diagonal)
    let t : Term middle Both .path := .var ()
    let L := R.induction.beta.reindex u
    (PathCode.motive D).line (L.atEnd false) = recovery R ρ U ζ (empty N X) (t.subst close) ∧
    (PathCode.motive D).line (L.atEnd true) = R.base.path.reindex u :=
  (R.at_refl (endpoint F ρ U ζ (boxed SmoothOpenCode.diagonal))).2

theorem successive {s} (t : Term start Both s) :
    eval R ρ U ζ (empty N X) ((t.subst cross).subst close) =
      eval R ρ U ζ (empty N X) (t.subst (cross.paste close)) ∧
    recovery R ρ U ζ (empty N X) ((t.subst cross).subst close) =
      recovery R ρ U ζ (empty N X) (t.subst (cross.paste close)) :=
  ⟨congrArg (eval R ρ U ζ (empty N X)) (Term.paste cross close t),
    recovery_paste cross close R ρ U ζ (empty N X) t⟩

end Examples.SmoothOrdinaryTerm
