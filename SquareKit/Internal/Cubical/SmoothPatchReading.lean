import SquareKit.Internal.Cubical.SmoothPatchSpace
import SquareKit.Internal.Cubical.SmoothPatchCode

/-! Read and construct the two components over a specified square. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.PatchSpace
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree SectionSpace
universe u
variable {M W A P B Q : Ordinary.{u}} {p : M ⟶ W}
    {α : A ⟶ M} {π : A ⟶ P} {σ : P ⟶ W} (e : IsPullback α π p σ)
    {z : P ⟶ total p} (h : z ≫ projection p = σ)

abbrev arg (e : IsPullback α π p σ) (h : z ≫ projection p = σ) :=
  argAt (m := z ≫ (witnesses p).hom) e ((Category.assoc _ _ _).trans h)
abbrev action (e : IsPullback α π p σ) (h : z ≫ projection p = σ) :=
  applyAt (m := z ≫ (witnesses p).hom) e ((Category.assoc _ _ _).trans h)

def witness (e : IsPullback α π p σ) (h : z ≫ projection p = σ) :=
  atSquare (i := 𝟙 _) (q := (along p).display)
    (arg_square (m := z ≫ (witnesses p).hom) e ((Category.assoc _ _ _).trans h)) z rfl

theorem witness_over : witness e h ≫ (along p).display = arg e h :=
  (atSquare_over _ z rfl).trans (Category.comp_id _)

abbrev path (e : IsPullback α π p σ) (h : z ≫ projection p = σ) :=
  (along p).line (witness e h)

theorem action_over : action e h ≫ p = PatchInput.projection π ≫ σ :=
  (atSquare_over (PatchInput.change_square e).flip _ _).trans (PatchInput.change_square e).w

theorem path_above : (path e h).Above p (Line.const (Covered.projection π ≫ σ)) := by
  have l : (path e h).Above p (Line.const (witness e h ≫ (along p).display ≫ base p)) :=
    (along p).line_above (witness e h)
  rw [← Category.assoc, witness_over, arg_base] at l
  exact @l

theorem path_start : (path e h).atEnd false = Covered.unitMap π ≫ action e h :=
  ((along p).line_end _ false).trans ((congrArg (· ≫ ends p false)
    (witness_over e h)).trans (arg_unit e _))

theorem path_finish : (path e h).atEnd true = Covered.forget A ≫ α :=
  ((along p).line_end _ true).trans ((congrArg (· ≫ ends p true)
    (witness_over e h)).trans (arg_last e _))

theorem lifted (e : IsPullback α π p σ) (h : z ≫ projection p = σ) :
    ∃ K : Line (Covered.all A) A, K.post α = path e h ∧ K.post π = Line.const (Covered.projection π) :=
  Line.pullback e _ _ (Line.ext (path_above e h))

def readPatch (e : IsPullback α π p σ) (h : z ≫ projection p = σ) :
    Patching (Projection.ofMap π) :=
  Patching.ofMaps (e.lift _ _ (action_over e h)) (lifted e h).choose
    (e.lift_snd _ _ _) (fun x r => congrArg (fun L : Line (Covered.all A) P => L.val x r)
      (lifted e h).choose_spec.2)
    (by
      apply e.hom_ext
      · rw [Category.assoc, e.lift_fst, ← path_start e h]
        exact congrArg (fun L => Line.atEnd L false) (lifted e h).choose_spec.1
      · rw [Category.assoc, e.lift_snd]
        exact congrArg (fun L => Line.atEnd L false) (lifted e h).choose_spec.2)
    (by
      apply e.hom_ext
      · rw [← path_finish e h]
        exact congrArg (fun L => Line.atEnd L true) (lifted e h).choose_spec.1
      · exact congrArg (fun L => Line.atEnd L true) (lifted e h).choose_spec.2)

theorem read_action : PatchInput.apply (readPatch e h) ≫ α = action e h :=
  e.lift_fst _ _ _

theorem read_path : (Covered.inverseLine (𝟙 A) (readPatch e h)).post α = path e h :=
  (lifted e h).choose_spec.1

theorem readPatch_congr {z y : P ⟶ total p}
    (h : z ≫ projection p = σ) (k : y ≫ projection p = σ)
    (a : z = y) : readPatch e h = readPatch e k := by
  subst y
  rfl

theorem readPatch_injective {z' : P ⟶ total p} (k : z' ≫ projection p = σ)
    (a : readPatch e h = readPatch e k) : z = z' := by
  have b : action e h = action e k := by rw [← read_action, ← read_action e k, a]
  have c : path e h = path e k := by rw [← read_path, ← read_path e k, a]
  have l : z ≫ (witnesses p).hom = z' ≫ (witnesses p).hom :=
    atSquare_ext (i := PatchInput.projection p) (q := p) (PatchInput.change_square e).flip
      ((Category.assoc _ _ _).trans h) ((Category.assoc _ _ _).trans k) b
  have f : arg e h = arg e k := argAt_congr e _ _ l
  have g := (along p).line_ext ((witness_over e h).trans (f.trans (witness_over e k).symm)) c
  apply atSquare_ext (q := (along p).display) (i := 𝟙 _)
    (arg_square (m := z ≫ (witnesses p).hom) e ((Category.assoc _ _ _).trans h)) rfl l.symm
  refine g.trans ?_
  exact atSquare_congr _ _ _ _ f.symm rfl

theorem read_eq (R : Patching (Projection.ofMap π))
    (a : action e h = PatchInput.apply R ≫ α)
    (b : path e h = (Covered.inverseLine (𝟙 A) R).post α) : readPatch e h = R := by
  apply Patching.ext
  · intro X I S hs w d hd
    apply Types.ext_of_isPullback ((e.app X).app I)
    · exact congrArg (fun t : PatchInput.all π ⟶ M => atLabel t ⟨S, hs, w, d, hd⟩)
        ((read_action e h).trans a)
    · exact ((readPatch e h).patch_over hs w d hd).trans (R.patch_over hs w d hd).symm
  · intro X I S hs x r
    apply Types.ext_of_isPullback ((e.app X).app I)
    · exact congrArg (fun L : Line (Covered.all A) M => L.val ⟨S, hs, x⟩ r)
        ((read_path e h).trans b)
    · exact ((readPatch e h).inverse_over S hs x r).trans (R.inverse_over S hs x r).symm

theorem readPatch_surjective (R : Patching (Projection.ofMap π)) :
    ∃ (z : P ⟶ total p) (h : z ≫ projection p = σ), readPatch e h = R := by
  have a : PatchInput.apply R ≫ π = PatchInput.projection π := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact R.patch_over _ _ _ _
  obtain ⟨m, k, l⟩ := atSquare_exists (i := PatchInput.projection p) (q := p)
    (PatchInput.change_square e).flip (PatchInput.apply R ≫ α) (by
      rw [Category.assoc, e.w, ← Category.assoc, a, (PatchInput.change_square e).w])
  let L := (Covered.inverseLine (𝟙 A) R).post α
  obtain ⟨y, t, g⟩ := (along p).line_exists (argAt e k) L (by
    rw [arg_base]
    intro X I x r
    exact (Patching.square e.w _).trans (congrArg (atLabel σ) (R.inverse_over _ _ _ _))) (by
    intro i
    cases i
    · change _ = _ ≫ atUnit p
      rw [arg_unit, show applyAt e k = PatchInput.apply R ≫ α from l]
      apply NatTrans.ext
      funext X
      apply NatTrans.ext
      funext I
      apply ConcreteCategory.hom_ext
      intro x
      exact congrArg (atLabel α) (R.zero _ _ _)
    · rw [arg_last]
      apply NatTrans.ext
      funext X
      apply NatTrans.ext
      funext I
      apply ConcreteCategory.hom_ext
      intro x
      exact congrArg (atLabel α) (R.one _ _ _))
  obtain ⟨z, b, c⟩ := atSquare_exists (i := 𝟙 _) (q := (along p).display)
    (arg_square e k) y (t.trans (Category.comp_id _).symm)
  have w : z ≫ projection p = σ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (maps p).hom) b).trans k)
  refine ⟨z, w, read_eq e w R ((atSquare_congr _ _ _ _ rfl b).trans l) ?_⟩
  have f : arg e w = argAt e k := argAt_congr e _ _ b
  exact (congrArg (along p).line ((atSquare_congr _ _ _ _ f rfl).trans c)).trans g

theorem readPatch_pre {β : B ⟶ A} {ρ : B ⟶ Q} {s : Q ⟶ P}
    (q : IsPullback β ρ π s) {γ : B ⟶ M} {τ : Q ⟶ W} (r : IsPullback γ ρ p τ)
    (l : β ≫ α = γ) (t : s ≫ σ = τ) {y : Q ⟶ total p} (a : s ≫ z = y)
    (k : y ≫ projection p = τ) : (readPatch e h).pull q = readPatch r k := by
  subst γ τ y
  symm
  apply read_eq
  · refine (atSquare_pre (i := PatchInput.projection p) (q := p) (PatchInput.change_square e).flip
      (PatchInput.change_square r).flip s (PatchInput.changeMap q) rfl (PatchInput.change_square q).w
      rfl (z ≫ (witnesses p).hom) ((Category.assoc _ _ _).trans h)).trans ?_
    change _ ≫ action e h = _
    rw [← read_action, ← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ α)
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact ((readPatch e h).pull_patch q x.covers x.base x.data x.over).symm
  · have f : Covered.postMap β ≫ arg e h = arg r k := by
      apply pullback.hom_ext
      · rw [Category.assoc, show arg e h ≫ first p = _ from pullback.lift_fst _ _ _,
          ← Category.assoc, (Covered.change_square q).w, Category.assoc]
        exact (pullback.lift_fst _ _ _).symm
      · rw [Category.assoc, show arg e h ≫ second p = _ from pullback.lift_snd _ _ _]
        exact (pullback.lift_snd _ _ _).symm
    have g : witness r k = Covered.postMap β ≫ witness e h :=
      atSquare_pre (i := 𝟙 _) (q := (along p).display)
        (arg_square (m := z ≫ (witnesses p).hom) e ((Category.assoc _ _ _).trans h))
        (arg_square (m := (s ≫ z) ≫ (witnesses p).hom) r ((Category.assoc _ _ _).trans k))
        s (Covered.postMap β) (Category.assoc _ _ _).symm (Covered.change_square q).w f z rfl
    unfold path
    rw [g, Vertical.Along.line_pre, ← show _ = (along p).line (witness e h) from read_path e h]
    apply Line.ext
    intro X I x i
    exact congrArg (atLabel α) ((readPatch e h).pull_inverse q _ _ _ i).symm

end SquareKit.Cubical.SmoothModes.PatchSpace
