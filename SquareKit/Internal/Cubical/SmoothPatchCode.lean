import SquareKit.Internal.Cubical.SmoothRelativeClassification

/-! Local codes above a fixed classifying square represent patch choices. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.PatchCode
open CategoryTheory Limits Opposite SmoothPresentationSite RepresentableClassification
open SplitPresheaf PresheafFamily.Projection Charts IndexedTree Decoding Realign
universe u

abbrev V := presentation.functor.obj localSystem.{u}.codes
abbrev E := presentation.functor.obj (extension (decoding (forgetPatch.{u} ≫ underlying)))
abbrev drop := presentation.functor.map forgetCode.{u}
abbrev dropTotal := presentation.functor.map forgetTotal.{u}
variable {W A P B : Ordinary.{u+1}} {π : A ⟶ W} {α : A ⟶ codeSpace}
    {σ : W ⟶ baseCodes} (e : IsPullback α π decoderMap σ)
    {l : W ⟶ V} (h : l ≫ drop = σ)

def total (e : IsPullback α π decoderMap σ) (h : l ≫ drop = σ) : A ⟶ E :=
  forget_square.lift α (π ≫ l) (by rw [e.w, Category.assoc, h])

theorem square (e : IsPullback α π decoderMap σ) (h : l ≫ drop = σ) :
    IsPullback (total e h) π localMap l := by
  subst σ
  exact e.of_right' forget_square

def read (e : IsPullback α π decoderMap σ) (h : l ≫ drop = σ) :=
  localPatch.pull (square e h)

theorem read_eq {n : A ⟶ E} (q : IsPullback n π localMap l) (r : n ≫ dropTotal = α) :
    read e h = localPatch.pull q := by
  apply patch_pull_eq
  · apply forget_square.hom_ext
    · exact (forget_square.lift_fst _ _ _).trans r.symm
    · exact (forget_square.lift_snd _ _ _).trans q.w.symm
  · rfl

theorem read_pre {p : B ⟶ P} {v : B ⟶ A} {s : P ⟶ W} (q : IsPullback v p π s)
    {l' : P ⟶ V} (a : s ≫ l = l') (h' : l' ≫ drop = s ≫ σ) :
    (read e h).pull q = read (q.paste_horiz e) h' := by
  subst l'
  refine (localPatch.pull_paste (square e h) q).trans ?_
  exact (read_eq _ _ (q.paste_horiz (square e h)) ((Category.assoc _ _ _).trans
    (congrArg (v ≫ ·) (forget_square.lift_fst _ _ _)))).symm

variable {Ξ Ω : Large.{u}} {c : Ξ ⟶ filledSystem.codes}
abbrev canonical (c : Ξ ⟶ filledSystem.codes) :=
  transfer_square (A := allFilled.family) c (Iso.refl _)

theorem forget_along (c : Ξ ⟶ filledSystem.codes) : (along allFilled c).code = c := by
  rw [along_code, filled_id, Category.comp_id]

def add (c : Ξ ⟶ filledSystem.codes)
    (R : Patching (Projection.ofMap (bigDisplay (along allFilled c).family))) : LocalOn Ξ :=
  ⟨along allFilled c, R⟩

theorem add_code (c : Ξ ⟶ filledSystem.codes) (R) : (add c R).code ≫ forgetCode = c :=
  forget_along c

theorem add_read (c : Ξ ⟶ filledSystem.codes) (R) :
    read (canonical c) (l := presentation.functor.map (add c R).code)
      ((presentation.functor.map_comp _ _).symm.trans
        (congrArg presentation.functor.map (add_code c R))) = R := by
  refine (read_eq _ _ (on_square _ _ _ (add c R).recovery) ?_).trans (local_patch_on (add c R))
  erw [← presentation.functor.map_comp]
  refine congrArg presentation.functor.map ?_
  exact transfer_code (𝟙 Ξ) (along allFilled c) c rfl
    ((Category.id_comp _).trans (forget_along c))

def localAlong (D : LocalOn Ξ) (j : Ω ⟶ Ξ) : LocalOn Ω :=
  ⟨along D.toFilledOn j, D.patch.pull (transfer_square (A := D.family) j (Iso.refl _))⟩

theorem localAlong_view {Γ : Base.{u}} (D : LocalOn Ξ) (j : Ω ⟶ Ξ) (s : raisedContext Γ ⟶ Ω) :
    (localAlong D j).view s = D.view (s ≫ j) := by
  apply Local.eq_of_operations
  · have aux (D E : Filled Γ) (a : D = E) : HEq D.comp E.comp := by subst E; rfl
    exact eq_of_heq (aux _ _ (along_view D.toFilledOn j s))
  · refine congrArg Patching.lower ?_
    refine (D.patch.pull_paste (transfer_square (A := D.family) j (Iso.refl _))
      (compare_square (localAlong D j).family s)).trans ?_
    exact patch_pull_eq _ _ D.patch
      (presentation.functor.map_comp (compare (localAlong D j).family s)
        (transfer (A := D.family) j (Iso.refl _))).symm
      (presentation.functor.map_comp s j).symm

theorem localAlong_code (j : Ξ ⟶ localSystem.codes) : (localAlong allLocal j).code = j := by
  have z : (localAlong allLocal j).code = j ≫ allLocal.code := by
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact (localAlong_view allLocal j (chart (Ξ.elementsMk I x))).trans
      (congrArg allLocal.view (chart_post j (Ξ.elementsMk I x)).symm)
  rw [z, local_id, Category.comp_id]

theorem read_add (c : Ξ ⟶ filledSystem.codes) (j : Ξ ⟶ localSystem.codes) (k : j ≫ forgetCode = c)
    (p : presentation.functor.map j ≫ drop = presentation.functor.map c) :
    (add c (read (canonical c) p)).code = j := by
  subst c
  have r := transfer_square (A := allLocal.family) j (Iso.refl _)
  have f : presentation.functor.map (transfer (A := allLocal.family) j (Iso.refl _)) ≫ dropTotal =
      presentation.functor.map (transfer (A := allFilled.family) (j ≫ forgetCode) (Iso.refl _)) :=
    (presentation.functor.map_comp _ _).symm
  have y := read_eq (canonical (j ≫ forgetCode)) p r f
  refine Eq.trans ?_ (localAlong_code j)
  apply congrArg LocalOn.code
  have a : (along allFilled (j ≫ forgetCode)).comp =
      (localAlong allLocal j).comp := by
    refine Eq.symm ((Composition.pull_paste composition_lawful forget_square r).trans ?_)
    exact comp_pull_eq _ _ composition_lawful f (presentation.functor.map_comp _ _).symm
  have aux {A : FamilyOn Ξ} (F G : Composition (bigDisplay A)) (x : F.Lawful) (z : G.Lawful)
      (R S : Patching (Projection.ofMap (bigDisplay A))) (a : F = G) (b : R = S) :
      LocalOn.mk ⟨A, F, x⟩ R = LocalOn.mk ⟨A, G, z⟩ S := by
    subst F R
    rfl
  exact aux _ _ _ _ _ _ a y

abbrev choices (σ : W ⟶ baseCodes.{u}) := {l : W ⟶ V // l ≫ drop = σ}

def decode (e : IsPullback α π decoderMap σ) (z : choices σ) := read e z.property

theorem canonical_bijective (c : Ξ ⟶ filledSystem.codes) :
    Function.Bijective (decode (canonical c)) := by
  let f : Patching (Projection.ofMap (bigDisplay (along allFilled c).family)) →
      choices (presentation.functor.map c) :=
    fun R => ⟨_, (presentation.functor.map_comp _ _).symm.trans
      (congrArg presentation.functor.map (add_code c R))⟩
  have h : Function.LeftInverse f (decode (canonical c)) := by
    intro z
    apply Subtype.ext
    let j := presentation.functor.preimage z.val
    have r : presentation.functor.map j ≫ drop = presentation.functor.map c := by
      rw [show presentation.functor.map j = z.val from presentation.functor.map_preimage _]
      exact z.property
    have q : j ≫ forgetCode = c := by
      apply presentation.functor.map_injective
      exact (presentation.functor.map_comp _ _).trans r
    have x : z = (⟨_, r⟩ : choices (presentation.functor.map c)) :=
      Subtype.ext (presentation.functor.map_preimage _).symm
    exact (congrArg (fun w => (f (decode (canonical c) w)).val) x).trans
      ((congrArg presentation.functor.map (read_add c j q r)).trans (presentation.functor.map_preimage _))
  exact ⟨h.injective, fun R => ⟨f R, add_read c R⟩⟩

theorem pull_injective {p : B ⟶ P} {v : B ⟶ A} {s : P ⟶ W} [IsIso s]
    (q : IsPullback v p π s) :
    Function.Injective (fun R : Patching (Projection.ofMap π) => R.pull q) := by
  have : IsIso v := q.isIso_fst_of_isIso
  have r : IsPullback (inv v) π p (inv s) :=
    IsPullback.of_horiz_isIso ⟨by rw [IsIso.inv_comp_eq, ← Category.assoc, q.w, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]⟩
  have i : IsPullback (𝟙 A) π π (𝟙 W) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have l : Function.LeftInverse (fun R : Patching (Projection.ofMap p) => R.pull r)
      (fun R : Patching (Projection.ofMap π) => R.pull q) := by
    intro R
    exact (R.pull_paste q r).trans ((patch_pull_eq _ i R (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)).trans
      (R.pull_id i))
  exact l.injective

theorem decode_pre {p : B ⟶ P} {v : B ⟶ A} {s : P ⟶ W} (q : IsPullback v p π s)
    {σ' : P ⟶ baseCodes} {β : B ⟶ codeSpace} (r : IsPullback β p decoderMap σ')
    (k : v ≫ α = β) (z : choices σ) (w : choices σ') (a : s ≫ z.val = w.val) :
    (decode e z).pull q = decode r w := by
  have j : s ≫ σ = σ' := by rw [← z.property, ← Category.assoc, a, w.property]
  subst σ' β
  exact read_pre e z.property q a w.property

theorem bijective (e : IsPullback α π decoderMap σ) : Function.Bijective (decode e) := by
  let j := (presentation.counitIso.app W).hom
  let c := presentation.functor.preimage (j ≫ σ)
  have hc : presentation.functor.map c = j ≫ σ := presentation.functor.map_preimage _
  let r := canonical c
  let v := e.lift (presentation.functor.map (transfer (A := allFilled.family) c (Iso.refl _)))
    (bigDisplay (along allFilled c).family ≫ j)
    (r.w.trans ((congrArg (_ ≫ ·) hc).trans (Category.assoc _ _ _).symm))
  have q : IsPullback v (bigDisplay (along allFilled c).family) π j := by
    have t := r
    rw [hc] at t
    exact t.of_right' e
  let f : choices σ → choices (presentation.functor.map c) :=
    fun z => ⟨j ≫ z.val, (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) z.property).trans hc.symm)⟩
  have k (z : choices σ) : (decode e z).pull q = decode r (f z) :=
    decode_pre e q r (e.lift_fst _ _ _) z (f z) rfl
  constructor
  · intro x y h
    have a : f x = f y := (canonical_bijective c).1
      ((k x).symm.trans ((congrArg (fun R : Patching (Projection.ofMap π) => R.pull q) h).trans (k y)))
    exact Subtype.ext ((cancel_epi j).1 (congrArg Subtype.val a))
  · intro R
    obtain ⟨z, hz⟩ := (canonical_bijective c).2 (R.pull q)
    have h : (inv j ≫ z.val) ≫ drop = σ := by
      rw [Category.assoc, z.property, hc, IsIso.inv_hom_id_assoc]
    let y : choices σ := ⟨_, h⟩
    have a : f y = z := Subtype.ext (IsIso.hom_inv_id_assoc _ _)
    refine ⟨y, pull_injective q ?_⟩
    exact (k y).trans ((congrArg (decode r) a).trans hz)

def equiv (e : IsPullback α π decoderMap σ) : choices σ ≃ Patching (Projection.ofMap π) :=
  Equiv.ofBijective (decode e) (bijective e)
end SquareKit.Cubical.SmoothModes.Mixed.PatchCode
