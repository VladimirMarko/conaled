import SquareKit.Internal.Cubical.SmoothDecoderPatch
import SquareKit.Internal.Cubical.SmoothSmallClassification

/-! The operations on a large display are determined by restriction to
raised small probes. Apply this to the classification squares, including
the isomorphism chosen to shrink the fibers. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Decoding
open CategoryTheory Limits Opposite SmoothPresentationSite RepresentableClassification
open SplitPresheaf PresheafFamily.Projection Charts IndexedTree
universe u
variable {Γ Δ : Base.{u}} {Ξ : Large.{u}} {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
    {P : Ordinary.{u+1}}

variable (U : FamilyOn Ξ) {F G : Composition (bigDisplay U)}
theorem comp_ext (hF : F.Lawful) (hG : G.Lawful)
    (p : ∀ {Γ : Base.{u}} (s : raisedContext Γ ⟶ Ξ),
      Composition.pull hF (compare_square U s) = Composition.pull hG (compare_square U s)) : F = G := by
  apply Composition.ext
  intro P K φ b
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  let s := point (body K x)
  have q : inspect x ≫ F.comp K φ b = inspect x ≫ G.comp K φ b := by
    rw [hF.uniform,hG.uniform]
    refine (Composition.project_pull (compare_square U s) (b.reindex (inspect x)) (generic X I)
      (read_body K x) hF).symm.trans ?_
    rw [p s]
    exact Composition.project_pull _ _ _ _ hG
  exact (congrArg (atLabel (F.comp _ _ b)) (inspect_center x)).symm.trans
    ((congrArg (fun t => atLabel t (center X I)) q).trans
      (congrArg (atLabel (G.comp _ _ b)) (inspect_center x)))

variable {R T : Patching (Projection.ofMap (bigDisplay U))}
theorem patch_ext
    (p : ∀ {Γ : Base.{u}} (s : raisedContext Γ ⟶ Ξ),
      R.pull (compare_square U s) = T.pull (compare_square U s)) : R = T := by
  apply Patching.ext
  · intro X I S hs w d h
    let s := point (Ξ := Ξ) (X := X) (I := I) w
    let e := compare_square U s
    have t : PatchOver (Projection.ofMap (bigDisplay U))
        (atLabel (presentation.functor.map s) (center X I)) d := by
      rw [point_center (Ξ := Ξ) (X := X) (I := I) w]
      exact h
    let a := Descent.above e (center X I) d t
    have ha : PatchOver (Projection.ofMap (raise.{u,u+1}.map (display (restrict U s))))
        (center X I) a := Descent.above_over e _ _ t
    refine (Patching.patch_congr R (hd := h) (point_center (Ξ := Ξ) (X := X) (I := I) w).symm
      (Descent.above_map e _ _ t).symm (hc := Patching.over_map e.w ha)).trans ?_
    refine (R.pull_patch e hs _ a ha).symm.trans ?_
    rw [p s]
    exact (T.pull_patch e hs _ a ha).trans (Patching.patch_congr T (hc := h)
      (point_center (Ξ := Ξ) (X := X) (I := I) w) (Descent.above_map e _ _ t))
  · intro X I S hs m r
    let w := atLabel (bigDisplay U) m
    let s := point (Ξ := Ξ) (X := X) (I := I) w
    let e := compare_square U s
    have h := (point_center (Ξ := Ξ) (X := X) (I := I) w).symm
    let a := Patching.pair e m (center X I) h
    have l := Patching.pair_left e m (center X I) h
    refine (congrArg (fun t => R.inverse S hs t r) l.symm).trans ?_
    refine (R.pull_inverse e S hs a r).symm.trans ?_
    rw [p s]
    exact (T.pull_inverse e S hs a r).trans (congrArg (fun t => T.inverse S hs t r) l)

theorem inv_heq (x : Ξ.Elements) (a : U.obj x) :
    HEq ((chartRecovery U).inv.app x a) a := by
  have aux : ∀ {y z : Ξ.Elements} (e : y = z) (v : U.obj y), HEq (U.map (eqToHom e) v) v := by
    intro y z e v
    subst z
    simp
  exact aux (represented_generic_source x).symm a

variable {S : System.{u} (Site × Cube)}
    (e : S.dataFunctor ⟶ PresheafFamily.system.dataFunctor)
    (c : Ξ ⟶ S.codes) (E : c.mapElements ⋙ decoder e ≅ U)

theorem classify_view (s : raisedContext Γ ⟶ Ξ) (A : S.Data Γ)
    (h : s ≫ c = S.code A) (v : restrict U s = underlyingAt e A)
    (m : ∀ x a, HEq (E.inv.app x a) a) :
    compare U s ≫ classifyOn U e c E =
      raisedSub (eqToHom (congrArg extension v)) ≫ classify e A := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨w,a⟩⟩
  have j : ∀ (B : Ty Γ) (p : restrict U s = B),
      ((eqToHom (congrArg extension p)).app I ⟨w,a⟩).1 = w ∧
      HEq ((eqToHom (congrArg extension p)).app I ⟨w,a⟩).2 a := by
    intro B p
    subst B
    exact ⟨rfl, HEq.rfl⟩
  apply Sigma.ext
  · exact (congrArg (fun t : raisedContext Γ ⟶ S.codes => t.app I ⟨w⟩) h).trans
      (congrArg (fun z => (S.code A).app I ⟨z⟩) (j _ v).1.symm)
  · let y := (eqToHom (congrArg extension v)).app I ⟨w,a⟩
    exact up_heq ((m (Ξ.elementsMk I (s.app I ⟨w⟩)) a).trans
      ((j _ v).2.symm.trans (recovery_inv_heq e A (Γ.elementsMk I y.1) y.2).symm))

section
variable {A B W V : Ordinary.{u}} {α α' : A ⟶ B} {σ σ' : W ⟶ V} {π : A ⟶ W} {τ : B ⟶ V}
    (q : IsPullback α π τ σ) (q' : IsPullback α' π τ σ')

theorem comp_pull_eq {G : Composition τ} (hG : G.Lawful) (a : α = α') (b : σ = σ') :
    Composition.pull hG q = Composition.pull hG q' := by
  subst α' σ'
  rfl

theorem patch_pull_eq (R : Patching (Projection.ofMap τ)) (a : α = α') (b : σ = σ') :
    R.pull q = R.pull q' := by
  subst α' σ'
  rfl
end

theorem recover_on (D : FilledOn Ξ) :
    Composition.pull composition_lawful (on_square D.family underlying D.code D.recovery) = D.comp := by
  apply comp_ext D.family (Composition.pull_lawful _ _) D.lawful
  intro Γ s
  refine (Composition.pull_paste composition_lawful _ _).trans ?_
  refine (comp_pull_eq _ (raised_pullback underlying (D.view s)) composition_lawful ?_ ?_).trans ?_
  · exact (presentation.functor.map_comp _ _).symm.trans (congrArg presentation.functor.map
      (classify_view D.family underlying D.code D.recovery s (D.view s) (D.code_pre s)
        rfl (inv_heq D.family)))
  · exact (presentation.functor.map_comp _ _).symm.trans (congrArg presentation.functor.map
      (D.code_pre s))
  · exact (recover (D.view s)).trans (Composition.lower_up (Composition.pull_lawful D.lawful _))

theorem local_recover_on (D : LocalOn Ξ) :
    Composition.pull local_lawful
      (on_square D.family (forgetPatch ≫ underlying) D.code D.recovery) = D.comp := by
  refine (Composition.pull_paste composition_lawful forget_square _).trans ?_
  exact recover_on D.toFilledOn

theorem local_patch_on (D : LocalOn Ξ) :
    localPatch.pull (on_square D.family (forgetPatch ≫ underlying) D.code D.recovery) = D.patch := by
  apply patch_ext D.family
  intro Γ s
  refine (localPatch.pull_paste _ _).trans ?_
  refine (patch_pull_eq _ (pb (D.view s)) localPatch ?_ ?_).trans ?_
  · exact (presentation.functor.map_comp _ _).symm.trans (congrArg presentation.functor.map
      (classify_view D.family (forgetPatch ≫ underlying) D.code D.recovery s (D.view s) (D.code_pre s)
        rfl (inv_heq D.family)))
  · exact (presentation.functor.map_comp _ _).symm.trans (congrArg presentation.functor.map
      (D.code_pre s))
  · exact local_patch_recover (D.view s)

variable {V W : Ordinary.{u+1}} (π : V ⟶ W) (h : SmallFibers.{u+1,u} π)
    {H : Composition π} (hH : H.Lawful) (B : Patching (Projection.ofMap π))

theorem recover_large (hH : H.Lawful) :
    Composition.pull composition_lawful (filled_large π h hH) = H := by
  let D := present π h hH
  refine (Composition.pull_paste composition_lawful
    (on_square D.family underlying D.code D.recovery) (unshrink_square π h)).symm.trans ?_
  have t {G : Composition (bigDisplay D.family)} (hG : G.Lawful) (p : G = D.comp) :
      Composition.pull hG (unshrink_square π h) =
        Composition.pull D.lawful (unshrink_square π h) := by
    subst G
    rfl
  refine (t _ (recover_on D)).trans ?_
  refine (Composition.pull_paste hH (shrink_square π h) (unshrink_square π h)).trans ?_
  let i : IsPullback (𝟙 V) π π (𝟙 W) := IsPullback.of_horiz_isIso ⟨by simp⟩
  exact (comp_pull_eq _ i hH (Iso.inv_hom_id _) (Iso.inv_hom_id _)).trans (Composition.pull_id hH i)

theorem recover_local_large (hH : H.Lawful) (B : Patching (Projection.ofMap π)) :
    Composition.pull local_lawful (local_large π h B hH) = H := by
  refine (Composition.pull_paste composition_lawful forget_square _).trans ?_
  exact recover_large π h hH

theorem recover_patch_large (hH : H.Lawful) (B : Patching (Projection.ofMap π)) :
    localPatch.pull (local_large π h B hH) = B := by
  let D := presentLocal π B h hH
  refine (localPatch.pull_paste (on_square D.family (forgetPatch ≫ underlying) D.code D.recovery)
    (unshrink_square π h)).symm.trans ?_
  refine (congrArg (fun r => Patching.pull r (unshrink_square π h)) (local_patch_on D)).trans ?_
  refine (B.pull_paste (shrink_square π h) (unshrink_square π h)).trans ?_
  let i : IsPullback (𝟙 V) π π (𝟙 W) := IsPullback.of_horiz_isIso ⟨by simp⟩
  exact (patch_pull_eq _ i B (Iso.inv_hom_id _) (Iso.inv_hom_id _)).trans (B.pull_id i)

section
variable {V W : Ordinary.{u}} (π : V ⟶ W)
    {H : Composition π} (hH : H.Lawful) (B : Patching (Projection.ofMap π))

theorem recover_small (hH : H.Lawful) :
    Composition.pull composition_lawful (filled_pullback π hH) = Composition.up.{u,u+1} hH := by
  let D := ofComposition π hH
  let i := inverse_square π
  refine (Composition.pull_paste composition_lawful (raised_pullback underlying D)
    (raise_square i)).symm.trans ?_
  have t {G : Composition (raise.{u,u+1}.map (display D.family))} (hG : G.Lawful)
      (p : G = Composition.up D.lawful) : Composition.pull hG (raise_square i) =
        Composition.pull (Composition.up_lawful D.lawful) (raise_square i) := by
    subst G
    rfl
  refine (t _ (recover D)).trans ?_
  refine (Composition.up_pull i D.lawful).symm.trans ?_
  have a {G : Composition π} (hG : G.Lawful) (p : G = H) :
      Composition.up.{u,u+1} hG = Composition.up hH := by
    subst G
    rfl
  exact a _ (recover_comp π hH)

theorem recover_local_small (hH : H.Lawful) (B : Patching (Projection.ofMap π)) :
    Composition.pull local_lawful (local_pullback π B hH) = Composition.up.{u,u+1} hH := by
  refine (Composition.pull_paste composition_lawful forget_square _).trans ?_
  exact recover_small π hH

theorem recover_patch_small (hH : H.Lawful) (B : Patching (Projection.ofMap π)) :
    localPatch.pull (local_pullback π B hH) = B.up.{u,u+1} := by
  let D := ofLocal π B hH
  let i := inverse_square π
  refine (localPatch.pull_paste (pb D) (raise_square i)).symm.trans ?_
  refine (congrArg (fun r => Patching.pull r (raise_square.{u,u+1} i)) (local_patch_recover D)).trans ?_
  exact (Patching.up_pull i D.patch).symm.trans (congrArg Patching.up (recover_patch π B hH))
end
end SquareKit.Cubical.SmoothModes.Mixed.Decoding
