import SquareKit.Internal.Cubical.SmoothDecoderComposition
import SquareKit.Internal.Cubical.SmoothPullbackDescent

/-! Evaluate patching on mixed representables. Every datum and every
path input comes from such a chart, including on the empty cover. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Decoding
open CategoryTheory Limits Opposite SmoothPresentationSite RepresentableClassification
open SplitPresheaf PresheafFamily.Projection
universe u
open IndexedTree
variable {Γ Δ : Base.{u}} {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
abbrev localBase := presentation.functor.obj localSystem.{u}.codes
abbrev loc (D : Local Γ) := presentation.functor.map (localSystem.code D)
abbrev total (D : Local Γ) :=
  presentation.functor.map (classify (forgetPatch ≫ underlying) D)
abbrev pb (D : Local Γ) := raised_pullback (forgetPatch ≫ underlying) D
abbrev src (D : Local Γ) := raise.{u,u+1}.map (display D.family)
abbrev space (Γ : Base.{u}) := raise.{u,u+1}.obj (presentation.functor.obj Γ)
abbrev index (w : Value (localBase.{u}) X I) : Local.{u} (rep X I) := w

theorem on_center (w : Value (localBase.{u}) X I) :
    atLabel (loc (index w)) (center X I) = w :=
  (congrArg (index w).reindex (represented_generic_identity _)).trans (index w).reindex_id

variable {S : Sieve X.unop} (hs : S ∈ SmoothOpenSite.topology X.unop)
    (w : Value (localBase.{u}) X I) (d : Descent (presentation.functor.obj
      (extension (decoding (forgetPatch.{u} ≫ underlying)))) S I)
    (hd : PatchOver (Projection.ofMap localMap) w d)

theorem centered (hd : PatchOver (Projection.ofMap localMap) w d) :
    PatchOver (Projection.ofMap localMap) (atLabel (loc (index w)) (center X I)) d := by
  rw [on_center]
  exact hd

def patch (hs : S ∈ SmoothOpenSite.topology X.unop) (hd : PatchOver (Projection.ofMap localMap) w d) :=
  atLabel (total (index w)) ((Patching.up.{u,u+1} (index w).patch).patch hs (center X I)
    _ (Descent.above_over (pb (index w)) _ _ (centered w d hd)))

variable (D : Local Γ) (z : Value (space Γ) X I)

abbrev readAt (z : Value (space Γ) X I) : rep.{u} X I ⟶ Γ :=
  represented (Γ.elementsMk (op (X.unop,I.unop)) z.down)

theorem readAt_center (z : Value (space Γ) X I) :
    atLabel (raise.map (presentation.functor.map (readAt z))) (center X I) = z :=
  congrArg ULift.up (represented_id (Γ.elementsMk (op (X.unop,I.unop)) z.down))

abbrev raisedPatch (D : Local Γ) := Patching.up.{u,u+1} D.patch
abbrev change (D : Local Γ) (s : Δ ⟶ Γ) :=
  raise.{u,u+1}.map (presentation.functor.map (lift D.family s))

theorem change_total (D : Local Γ) (s : Δ ⟶ Γ) :
    change D s ≫ total D = total (D.reindex s) :=
  (presentation.functor.map_comp (raisedSub (lift D.family s))
      (classify (forgetPatch ≫ underlying) D)).symm.trans
    (congrArg presentation.functor.map (classify_pre (forgetPatch ≫ underlying) D s (lift D.family s)
        (fun _ _ => rfl) (fun _ _ => HEq.rfl)))

theorem change_patch (D : Local Γ) (s : Δ ⟶ Γ) :
    raisedPatch (D.reindex s) = (raisedPatch D).pull (raise_square (square D.family s)) :=
  Patching.up_pull (square D.family s) D.patch

variable (c : Descent (space (extension D.family)) S I)
    (hc : PatchOver (Projection.ofMap (src D)) z c)

theorem patch_at (hs : S ∈ SmoothOpenSite.topology X.unop)
    (hd : PatchOver (Projection.ofMap localMap) w d)
    (a : Descent (space (extension (index w).family)) S I)
    (ha : PatchOver (Projection.ofMap (src (index w))) (center X I) a)
    (p : Descent.map (total (index w)) a = d) :
    patch w d hs hd = atLabel (total (index w)) ((raisedPatch (index w)).patch hs (center X I) a ha) := by
  unfold patch
  apply congrArg
  exact Patching.patch_congr _ (hd := Descent.above_over (pb (index w)) (center X I) d (centered w d hd)) rfl
    (Descent.above_unique (pb (index w)) _
      (Descent.above_over _ _ _ (centered w d hd)) ha ((Descent.above_map _ _ _ (centered w d hd)).trans p.symm))

theorem patch_read (hs : S ∈ SmoothOpenSite.topology X.unop)
    (hc : PatchOver (Projection.ofMap (src D)) z c) :
    patch (atLabel (loc D) z) (Descent.map (total D) c) hs (Patching.over_map (pb D).w hc) =
      atLabel (total D) ((raisedPatch D).patch hs z c hc) := by
  let s := readAt z
  let g := raise_square.{u,u+1} (square D.family s)
  have t : PatchOver (Projection.ofMap (src D))
      (atLabel (raise.map (presentation.functor.map s)) (center X I)) c := by
    rw [readAt_center z]
    exact hc
  let a := Descent.above g (center X I) c t
  have ha : PatchOver (Projection.ofMap (src (D.reindex s))) (center X I) a := Descent.above_over g (center X I) c t
  have m : Descent.map (total (D.reindex s)) a = Descent.map (total D) c := by
    rw [← change_total]
    refine (Descent.map_compose (change D s) (total D) a).trans ?_
    exact congrArg (Descent.map (total D)) (Descent.above_map g (center X I) c t)
  refine (patch_at (atLabel (loc D) z) (Descent.map (total D) c) hs (Patching.over_map (pb D).w hc) a ha m).trans ?_
  change atLabel (total (D.reindex s)) ((raisedPatch (D.reindex s)).patch hs (center X I) a ha) = _
  rw [← change_total D s, change_patch]
  change atLabel (total D) (atLabel (change D s) _) = _
  apply congrArg (atLabel (total D))
  refine ((raisedPatch D).pull_patch g hs (center X I) a ha).trans ?_
  exact Patching.patch_congr _ (readAt_center z) (Descent.above_map g (center X I) c t)

abbrev localSpace := presentation.functor.obj (extension (decoding (forgetPatch.{u} ≫ underlying)))

def liftAt (m : Value localSpace.{u} X I) :=
  Patching.pair (pb (index (atLabel localMap m))) m (center X I)
    (on_center (atLabel localMap m)).symm

theorem liftAt_left (m : Value localSpace.{u} X I) :
    atLabel (total (index (atLabel localMap m))) (liftAt m) = m :=
  Patching.pair_left (pb (index (atLabel localMap m))) m (center X I)
    (on_center (atLabel localMap m)).symm

def inverse (S : Sieve X.unop) (hs : S ∈ SmoothOpenSite.topology X.unop)
    (m : Value localSpace.{u} X I) (r : Chain.Weight I) :=
  atLabel (total (index (atLabel localMap m)))
    ((raisedPatch (index (atLabel localMap m))).inverse S hs (liftAt m) r)

theorem inverse_at (hs : S ∈ SmoothOpenSite.topology X.unop)
    (m : Value localSpace.{u} X I) (r : Chain.Weight I)
    (j : atLabel localMap m = w)
    (a : Value (space (extension (index w).family)) X I)
    (p : atLabel (total (index w)) a = m)
    (q : atLabel (src (index w)) a = center X I) :
    inverse S hs m r = atLabel (total (index w)) ((raisedPatch (index w)).inverse S hs a r) := by
  subst w
  have b : liftAt m = a := by
    apply Types.ext_of_isPullback (((pb (index (atLabel localMap m))).app X).app I)
    · exact (liftAt_left m).trans p.symm
    · exact (Patching.pair_right (pb (index (atLabel localMap m))) m (center X I)
        (on_center (atLabel localMap m)).symm).trans q.symm
  unfold inverse
  rw [b]

theorem inverse_read (hs : S ∈ SmoothOpenSite.topology X.unop)
    (m : Value (space (extension D.family)) X I) (r : Chain.Weight I) :
    inverse S hs (atLabel (total D) m) r =
      atLabel (total D) ((raisedPatch D).inverse S hs m r) := by
  let z := atLabel (src D) m
  let s := readAt z
  let g := raise_square.{u,u+1} (square D.family s)
  let a := Patching.pair g m (center X I) (readAt_center z).symm
  have p : atLabel (total (D.reindex s)) a = atLabel (total D) m := by
    rw [← change_total]
    exact congrArg (atLabel (total D)) (Patching.pair_left g m _ (readAt_center z).symm)
  refine (inverse_at (atLabel (loc D) z) hs _ r (Patching.square (pb D).w m) a p
    (Patching.pair_right g m _ (readAt_center z).symm)).trans ?_
  change atLabel (total (D.reindex s)) ((raisedPatch (D.reindex s)).inverse S hs a r) = _
  rw [← change_total, change_patch]
  exact congrArg (atLabel (total D)) (((raisedPatch D).pull_inverse g S hs a r).trans
    (congrArg (fun t => (raisedPatch D).inverse S hs t r)
      (Patching.pair_left g m _ (readAt_center z).symm)))

theorem present_data (hd : PatchOver (Projection.ofMap localMap) w d) :
    ∃ (A : Local.{u} (rep X I)) (z : Value (probe X I) X I)
      (a : Descent (space (extension A.family)) S I),
      PatchOver (Projection.ofMap (src A)) z a ∧ atLabel (loc A) z = w ∧ Descent.map (total A) a = d :=
  ⟨index w, center X I, Descent.above (pb (index w)) (center X I) d (centered w d hd),
    Descent.above_over _ _ _ (centered w d hd), on_center w, Descent.above_map _ _ _ (centered w d hd)⟩

theorem present_element (m : Value localSpace.{u} X I) :
    ∃ (A : Local.{u} (rep X I)) (a : Value (space (extension A.family)) X I), atLabel (total A) a = m :=
  ⟨_, liftAt m, liftAt_left m⟩

theorem patch_eq {hs} {w v : Value (localBase.{u}) X I} {d c : Descent localSpace.{u} S I}
    {hd : PatchOver (Projection.ofMap localMap) w d} {hc : PatchOver (Projection.ofMap localMap) v c}
    (h : w = v) (j : d = c) : patch w d hs hd = patch v c hs hc := by
  subst v c
  rfl

def localPatch : Patching (Projection.ofMap localMap.{u}) where
  patch hs w d hd := patch w d hs hd
  patch_over {_ _ _} hs w d hd := by
    obtain ⟨A,z,a,ha,rfl,rfl⟩ := present_data w d hd
    refine (congrArg (atLabel localMap) (patch_read A z a hs ha)).trans ?_
    exact (Patching.square (pb A).w _).trans
      (congrArg (atLabel (loc A)) ((raisedPatch A).patch_over hs z a ha))
  patch_move {_ _ _ _ _} hs w d hd f k := by
    obtain ⟨A,z,a,ha,rfl,rfl⟩ := present_data w d hd
    refine (congrArg (fun t => move t f k) (patch_read A z a hs ha)).trans ?_
    refine (label_move (total A) _ f k).symm.trans ?_
    refine (congrArg (atLabel (total A)) ((raisedPatch A).patch_move hs z a ha f k)).trans ?_
    refine (patch_read A _ _ _ (ha.restrict f k)).symm.trans ?_
    exact patch_eq (label_move (loc A) z f k) rfl
  inverse S hs m r := inverse S hs m r
  inverse_over S hs m r := by
    obtain ⟨A,a,rfl⟩ := present_element m
    refine (congrArg (atLabel localMap) (inverse_read A hs a r)).trans ?_
    exact (Patching.square (pb A).w _).trans
      ((congrArg (atLabel (loc A)) ((raisedPatch A).inverse_over S hs a r)).trans
        (Patching.square (pb A).w a).symm)
  zero S hs m := by
    obtain ⟨A,a,rfl⟩ := present_element m
    refine (inverse_read A hs a _).trans ?_
    refine (congrArg (atLabel (total A)) ((raisedPatch A).zero S hs a)).trans ?_
    refine (patch_read A _ _ hs (PatchOver.unit _ S a)).symm.trans ?_
    refine patch_eq (Patching.square (pb A).w a).symm ?_
    exact PatchOver.map (PatchOver.unit (Projection.ofMap (total A)) S a)
  one S hs m := by
    obtain ⟨A,a,rfl⟩ := present_element m
    exact (inverse_read A hs a _).trans (congrArg (atLabel (total A)) ((raisedPatch A).one S hs a))
  inverse_move S hs m r f k := by
    obtain ⟨A,a,rfl⟩ := present_element m
    refine (congrArg (fun t => move t f k) (inverse_read A hs a r)).trans ?_
    refine (label_move (total A) _ f k).symm.trans ?_
    refine (congrArg (atLabel (total A)) ((raisedPatch A).inverse_move S hs a r f k)).trans ?_
    refine (inverse_read A _ (move a f k) _).symm.trans ?_
    exact congrArg (fun t => inverse _ (SmoothOpenSite.topology.pullback_stable f.unop hs)
      t (Cube.comp k.unop r)) (label_move (total A) a f k)

theorem local_patch_recover (D : Local Γ) :
    localPatch.pull (pb D) = raisedPatch D := by
  apply Patching.ext
  · intro X I S hs z a h
    apply Types.ext_of_isPullback (((pb D).app X).app I)
    · exact (localPatch.pull_patch (pb D) hs z a h).trans (patch_read D z a hs h)
    · exact ((localPatch.pull (pb D)).patch_over hs z a h).trans
        ((raisedPatch D).patch_over hs z a h).symm
  · intro X I S hs a r
    apply Types.ext_of_isPullback (((pb D).app X).app I)
    · exact (localPatch.pull_inverse (pb D) S hs a r).trans (inverse_read D hs a r)
    · exact ((localPatch.pull (pb D)).inverse_over S hs a r).trans
        ((raisedPatch D).inverse_over S hs a r).symm
end SquareKit.Cubical.SmoothModes.Mixed.Decoding
