import SquareKit.SheafGroupoidOriginalSiteAction

/-! Principality recovered from covering-sieve bundle presentations. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.OriginalSite.Descent
open CategoryTheory Opposite ElementFamilies
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {G : Operations J} [G.Laws]

/-- Local bijectivity on arbitrary covering sieves suffices for a family isomorphism. -/
theorem familyMap_isIso_of_covering_bijective
    {X : Sheaf J (Type (max u v))} {S T : SplitSheaf.Ty X} (h : S ⟶ T)
    (hb : ∀ (x : X.obj.Elements), ∃ R ∈ J x.obj.unop,
      ∀ (V : C) (k : V ⟶ x.obj.unop), R k →
        Function.Bijective (h.app (X.obj.elementsMk (op V) (X.obj.map k.op x.val)))) :
    @IsIso (X.obj.Elements ⥤ Type (max u v)) _ S.family T.family h := by
  let m := SplitSheaf.totalMap h
  have hi : Presheaf.IsLocallyInjective J m.hom := ⟨by
    intro U s t he
    rcases s with ⟨x,p⟩
    rcases t with ⟨y,q⟩
    have hxy : x = y := congrArg Sigma.fst he
    subst y
    have hpq : h.app (X.obj.elementsMk U x) p = h.app _ q :=
      eq_of_heq (Sigma.mk.inj_iff.mp he).2
    obtain ⟨R,hR,hr⟩ := hb (X.obj.elementsMk U x)
    apply J.superset_covering _ hR
    intro V k hk
    change (⟨X.obj.map k.op x, S.family.map (along X.obj k.op x) p⟩ :
      ElementFamilies.Total X.obj S.family (op V)) = ⟨_,_⟩
    apply congrArg (Sigma.mk _)
    apply (hr V k hk).injective
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hpq]⟩
  have hs : Presheaf.IsLocallySurjective J m.hom := ⟨by
    intro U t
    rcases t with ⟨x,q⟩
    obtain ⟨R,hR,hr⟩ := hb (X.obj.elementsMk (op U) x)
    apply J.superset_covering _ hR
    intro V k hk
    obtain ⟨p,hp⟩ := (hr V k hk).surjective (T.family.map (along X.obj k.op x) q)
    exact ⟨⟨X.obj.map k.op x,p⟩, congrArg (Sigma.mk _) hp⟩⟩
  have hm : IsIso m := (Sheaf.isLocallyBijective_iff_isIso m).mp ⟨hi,hs⟩
  have : IsIso ((Over.forget X).map ((SplitSheaf.toOver (X := X)).map h)) := hm
  have : IsIso ((SplitSheaf.toOver (X := X)).map h) := isIso_of_reflects_iso _ (Over.forget X)
  have : (SplitSheaf.toOver (X := X)).IsEquivalence :=
    inferInstanceAs (SplitSheaf.overEquivalence (X := X)).functor.IsEquivalence
  have : IsIso h := isIso_of_reflects_iso h SplitSheaf.toOver
  let e : S ≅ T := asIso h
  exact ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩

variable {U : C} {R : Sieve U}

theorem descendedAction_principal_local (hR : R ∈ J U) (D : Data (G := G) R)
    {V : C} (f : V ⟶ U) (hf : R f) (m n : G.Section (op V))
    (p : Bundle.Fiber G _ (descendedFamily hR D) (basePoint f) m)
    (q : Bundle.Fiber G _ (descendedFamily hR D) (basePoint f) n) :
    ∃! a : n ⟶ m, (descendedAction hR D).act (basePoint f) a p = q := by
  obtain ⟨p₀, rfl⟩ := (recoveryAt hR D (parameterPoint f hf m)).surjective p
  obtain ⟨q₀, rfl⟩ := (recoveryAt hR D (parameterPoint f hf n)).surjective q
  obtain ⟨a,ha,hu⟩ := (localBundle D (parameterPoint f hf m)).principal
    (((sectionParameter J).obj V).obj.elementsMk (op V) (sectionOfArrow (𝟙 V))) m n p₀ q₀
  refine ⟨a, ?_, ?_⟩
  · change descendedAct hR D _ _ _ = _
    rw [descendedAct_local_general hR D f hf, ha]
  · intro b hb
    apply hu b
    apply (recoveryAt hR D (parameterPoint f hf n)).injective
    exact (descendedAct_local_general hR D f hf b p₀).symm.trans hb


theorem localFamilyMap_bijective_of_principal
    {X : Sheaf J (Type (max u v))} (Q : Bundle.Action G X)
    (z : (Bundle.base G Q.total).obj.Elements)
    (hp : ∀ (m n : G.Section z.obj)
      (p : Bundle.Fiber G X Q.family (X.obj.elementsMk z.obj z.val.1.1.1) m)
      (q : Bundle.Fiber G X Q.family (X.obj.elementsMk z.obj z.val.1.1.1) n),
      ∃! a : n ⟶ m, Q.act (X.obj.elementsMk z.obj z.val.1.1.1) a p = q) :
    Function.Bijective (Q.localFamilyMap.app z) := by
  let t := Q.total.obj.elementsMk z.obj z.val.1
  let e := Bundle.regularFiberEquiv G Q.localObject t ⟨z.val.2⟩
  change Function.Bijective (fun a => Q.act (X.obj.elementsMk z.obj z.val.1.1.1) (e a) z.val.1.2)
  constructor
  · intro a b he
    obtain ⟨c,_,hu⟩ := hp ⟨z.val.1.1.2⟩ ⟨z.val.2⟩ z.val.1.2
      (Q.act (X.obj.elementsMk z.obj z.val.1.1.1) (e a) z.val.1.2)
    apply e.injective
    exact (hu (e a) rfl).trans (hu (e b) he.symm).symm
  · intro q
    obtain ⟨a,ha,_⟩ := hp ⟨z.val.1.1.2⟩ ⟨z.val.2⟩ z.val.1.2 q
    exact ⟨e.symm a, (congrArg (fun a : (⟨z.val.2⟩ : G.Section z.obj) ⟶ ⟨z.val.1.1.2⟩ => Q.act (X.obj.elementsMk z.obj z.val.1.1.1) a z.val.1.2) (e.apply_symm_apply a)).trans ha⟩

theorem descendedAction_localFamilyMap_isIso (hR : R ∈ J U) (D : Data (G := G) R) :
    IsIso (descendedAction hR D).localFamilyMap := by
  let Q := descendedAction hR D
  apply familyMap_isIso_of_covering_bijective
    (S := Bundle.regularFamily G Q.localObject) (T := (Q.reindex Q.projection).family)
  intro z
  let := parameterMap_isLocallySurjective R G.objects hR
  let S := Presheaf.imageSieve (parameterMap R G.objects) z.val.1.1
  refine ⟨S, Presheaf.imageSieve_mem J (parameterMap R G.objects) z.val.1.1, ?_⟩
  intro V k hk
  obtain ⟨y,hy⟩ := hk
  apply localFamilyMap_bijective_of_principal Q
  have he : (toSheafify J (uliftYoneda.{u}.obj U)).app (op V) ⟨y.1.val⟩ =
      ((sectionParameter J).obj U).obj.map k.op z.val.1.1.1 := congrArg Prod.fst hy
  have hl := descendedAction_principal_local hR D y.1.val y.1.property
  dsimp only [basePoint] at hl
  rw [he] at hl
  exact hl

/-- Actual connector arrows are recovered from the invertible regular-family map. -/
theorem descendedAction_principal (hR : R ∈ J U) (D : Data (G := G) R)
    (x : ((sectionParameter J).obj U).obj.Elements) (m n : G.Section x.obj)
    (p : Bundle.Fiber G _ (descendedFamily hR D) x m)
    (q : Bundle.Fiber G _ (descendedFamily hR D) x n) :
    ∃! a : n ⟶ m, (descendedAction hR D).act x a p = q := by
  let Q := descendedAction hR D
  let := descendedAction_localFamilyMap_isIso hR D
  let t := Q.total.obj.elementsMk x.obj ⟨(x.val,m.val),p⟩
  let e := Bundle.regularFiberEquiv G Q.localObject t n
  let z := Bundle.point G Q.total t n
  let f := Q.localFamilyMap.app z
  let ei := (asIso f).toEquiv
  refine ⟨e (ei.symm q), ?_, ?_⟩
  · exact ei.apply_symm_apply q
  · intro a ha
    apply e.symm.injective
    have hh : f (e.symm a) = q := by
      change Q.act x (e (e.symm a)) p = q
      rw [e.apply_symm_apply]
      exact ha
    exact (ei.injective (hh.trans (ei.apply_symm_apply q).symm)).trans
      (e.symm_apply_apply (ei.symm q)).symm


/-- Refine a local bundle fiber without requiring an anchor at the larger stage. -/
def refineValue (D : Data (G := G) R) {V W : C} (f : V ⟶ U) (hf : R f)
    (k : W ⟶ V) (m : G.Section (op W)) :
    fiber (D.obj (index R f hf)) k m ≃
      localValue D (parameterPoint (k ≫ f) (R.downward_closed hf k) m) :=
  evaluateIso (asIso (D.hom (k ≫ f) k (𝟙 W)
    (i₁ := index R f hf) (i₂ := index R (k ≫ f) (R.downward_closed hf k))
    rfl (Category.id_comp _))) m

theorem descendedAction_isLocallySurjective (hR : R ∈ J U) (D : Data (G := G) R) :
    Presheaf.IsLocallySurjective J (descendedAction hR D).projection.hom where
  imageSieve_mem {V} s := by
    apply J.transitive (Presheaf.imageSieve_mem J
      (toSheafify J (uliftYoneda.{u}.obj U)) s)
    rintro W g ⟨f, hf⟩
    apply J.transitive (J.pullback_stable f.down hR)
    intro T l hl
    let b := l ≫ f.down
    let P := D.obj (index R b hl)
    apply J.superset_covering _ (Presheaf.imageSieve_mem J P.projection.hom
      (sectionOfArrow (J := J) (𝟙 T)))
    rintro L k ⟨z, hz⟩
    have hbase : z.1.1 = sectionOfArrow (J := J) k := by
      change z.1.1 = ((sectionParameter J).obj T).obj.map k.op
        (sectionOfArrow (J := J) (𝟙 T)) at hz
      rw [restrict_sectionOfArrow, Category.comp_id] at hz
      exact hz
    let m : G.Section (op L) := ⟨z.1.2⟩
    let p : fiber P k m := P.family.family.map
      (ElementFamilies.vertical _ (show z.1 = (sectionOfArrow k, m.val) from
        Prod.ext hbase (rfl : m.val = m.val))) z.2
    let q := recoveryAt hR D (parameterPoint (k ≫ b) (R.downward_closed hl k) m)
      (refineValue D b hl k m p)
    refine ⟨⟨((toSheafify J (uliftYoneda.{u}.obj U)).app (op L) ⟨k ≫ b⟩, m.val), q⟩, ?_⟩
    change (toSheafify J (uliftYoneda.{u}.obj U)).app (op L) ⟨k ≫ b⟩ =
      ((sectionParameter J).obj U).obj.map ((k ≫ l) ≫ g).op s
    have hn := NatTrans.naturality_apply (toSheafify J (uliftYoneda.{u}.obj U)) (k ≫ l).op f
    change (toSheafify J (uliftYoneda.{u}.obj U)).app (op L) ⟨(k ≫ l) ≫ f.down⟩ =
      ((sectionParameter J).obj U).obj.map (k ≫ l).op
        ((toSheafify J (uliftYoneda.{u}.obj U)).app (op W) f) at hn
    rw [Category.assoc] at hn
    rw [hn, hf]
    exact (((sectionParameter J).obj U).obj.map_comp_apply g.op (k ≫ l).op s).symm

/-- The effective object is an actual principal bundle in the original universes. -/
def descendedPrincipal (hR : R ∈ J U) (D : Data (G := G) R) :
    Bundle.Principal G ((sectionParameter J).obj U) where
  toAction := descendedAction hR D
  principal := descendedAction_principal hR D
  isLocallySurjective := descendedAction_isLocallySurjective hR D

end SquareKit.SheafGroupoid.OriginalSite.Descent
