import Applications.Geometry.BandSpace

/-! # Intrinsic finite-null stalk witnesses

The stalk carrier is the native monoid stalk. Nullity is witnessed by a null
multiset of sections on one neighborhood, independently of affine recovery.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PointedMonoidAlgebra Applications.Matroid.Coefficients
universe u
namespace BandSpace
variable {X : PointedMonoidScheme.Space.{u}}

/-- Finite families of germs admit representatives on one common neighborhood. -/
theorem exists_multiset_germ (x : X) (s : Multiset (X.presheaf.stalk x)) :
    ∃ (U : Opens X) (hx : x ∈ U) (t : Multiset (X.presheaf.obj (op U))),
      t.map (X.presheaf.germ U x hx) = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨⊤,by trivial,0,rfl⟩
  | @cons a s ih =>
    obtain ⟨U,hU,t,ht⟩ := ih
    obtain ⟨V,hVU,hV,b,hb⟩ := X.presheaf.exists_le_germ_eq a hU
    refine ⟨V,hV,b ::ₘ t.map (X.presheaf.map (homOfLE hVU).op), ?_⟩
    rw [Multiset.map_cons, hb, Multiset.map_map]
    congr 1
    calc
      _ = t.map (X.presheaf.germ U x hU) := by
        congr 1
        funext z
        exact X.presheaf.germ_res_apply (homOfLE hVU) x hV z
      _ = s := ht

/-- Occurrence-matched germ equalities hold simultaneously on a neighborhood. -/
theorem germ_rel_near (x : X) {U V : Opens X} (hU : x ∈ U) (hV : x ∈ V)
    {s : Multiset (X.presheaf.obj (op U))} {t : Multiset (X.presheaf.obj (op V))}
    (h : Multiset.Rel (fun a b => X.presheaf.germ U x hU a = X.presheaf.germ V x hV b) s t) :
    ∃ (W : Opens X) (_ : x ∈ W) (i : W ⟶ U) (j : W ⟶ V),
      s.map (X.presheaf.map i.op) = t.map (X.presheaf.map j.op) := by
  induction h with
  | zero => exact ⟨U ⊓ V,⟨hU,hV⟩,homOfLE inf_le_left,homOfLE inf_le_right,rfl⟩
  | @cons a b s t hab hst ih =>
    obtain ⟨W,hW,i,j,heq⟩ := ih
    obtain ⟨Z,hZ,k,l,hab'⟩ := X.presheaf.germ_eq x hU hV a b hab
    let r : W ⊓ Z ⟶ W := homOfLE inf_le_left
    let q : W ⊓ Z ⟶ Z := homOfLE inf_le_right
    refine ⟨W ⊓ Z,⟨hW,hZ⟩,r ≫ i,r ≫ j,?_⟩
    rw [Multiset.map_cons, Multiset.map_cons]
    congr 1
    · have h := congrArg (fun z => X.presheaf.map q.op z) hab'
      rw [show r ≫ i = q ≫ k from Subsingleton.elim _ _,
        show r ≫ j = q ≫ l from Subsingleton.elim _ _]
      simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using h
    · have h := congrArg (fun m => m.map (X.presheaf.map r.op)) heq
      simpa only [op_comp, Functor.map_comp, Multiset.map_map,
        ConcreteCategory.comp_apply, Function.comp_def] using h

/-- Equality of finite germ multisets is witnessed by equality after restriction. -/
theorem multiset_germ_eq_near (x : X) {U V : Opens X} (hU : x ∈ U) (hV : x ∈ V)
    (s : Multiset (X.presheaf.obj (op U))) (t : Multiset (X.presheaf.obj (op V)))
    (h : s.map (X.presheaf.germ U x hU) = t.map (X.presheaf.germ V x hV)) :
    ∃ (W : Opens X) (_ : x ∈ W) (i : W ⟶ U) (j : W ⟶ V),
      s.map (X.presheaf.map i.op) = t.map (X.presheaf.map j.op) :=
  germ_rel_near x hU hV (Multiset.rel_map.mp (Multiset.rel_eq.mpr h))

/-- The native monoid stalk, tagged by its chosen null enrichment. -/
def Stalk (_E : Enrichment X) (x : X) : Type u := X.presheaf.stalk x
instance (E : Enrichment X) (x : X) : CommMonoidWithZero (Stalk E x) :=
  inferInstanceAs (CommMonoidWithZero (X.presheaf.stalk x))

/-- Native germs on the unchanged carrier. -/
def germ (E : Enrichment X) (U : Opens X) (x : X) (hx : x ∈ U) :
    E.obj U →*₀ Stalk E x := X.presheaf.germ U x hx

/-- A finite null relation has a null representative on one neighborhood. -/
instance stalkNullRelation (E : Enrichment X) (x : X) : NullRelation (Stalk E x) :=
  ⟨fun s => ∃ (U : Opens X) (hx : x ∈ U) (t : Multiset (E.obj U)),
    IsNull t ∧ t.map (germ E U x hx) = s⟩

/-- Every germ tuple is null exactly when its representatives become null locally. -/
theorem null_germs_iff (E : Enrichment X) (x : X) (U : Opens X) (hx : x ∈ U)
    (s : Multiset (E.obj U)) :
    IsNull (s.map (germ E U x hx)) ↔
      ∃ (W : Opens X) (_hW : x ∈ W) (i : W ⟶ U),
        @IsNull (E.obj W) inferInstance (s.map (X.presheaf.map i.op)) := by
  constructor
  · rintro ⟨V,hV,t,ht,he⟩
    obtain ⟨W,hW,i,j,he'⟩ := multiset_germ_eq_near x hx hV s t he.symm
    refine ⟨W,hW,i,?_⟩
    rw [he']
    exact E.restriction j t ht
  · rintro ⟨W,hW,i,hs⟩
    refine ⟨W,hW,s.map (X.presheaf.map i.op),hs,?_⟩
    rw [Multiset.map_map]
    congr 1
    funext a
    exact X.presheaf.germ_res_apply i x hW a

/-- Germ maps preserve nullity before the stalk band laws are established. -/
def germHom (E : Enrichment X) (U : Opens X) (x : X) (hx : x ∈ U) :
    Hom (E.obj U) (Stalk E x) where
  __ := germ E U x hx
  map_null h := ⟨U,hx,_,h,rfl⟩

/-- Restriction as a band hom on the enriched section objects. -/
def restrictHom (E : Enrichment X) {U V : Opens X} (i : U ⟶ V) :
    Hom (E.obj V) (E.obj U) := E.presheaf.map i.op

@[simp] theorem germ_restrict (E : Enrichment X) {U V : Opens X} (i : U ⟶ V)
    (x : X) (hx : x ∈ U) (a : E.obj V) :
    germ E U x hx (restrictHom E i a) = germ E V x (i.le hx) a :=
  X.presheaf.germ_res_apply i x hx a

@[simp] theorem map_germ_restrict (E : Enrichment X) {U V : Opens X} (i : U ⟶ V)
    (x : X) (hx : x ∈ U) (s : Multiset (E.obj V)) :
    (s.map (restrictHom E i)).map (germ E U x hx) = s.map (germ E V x (i.le hx)) := by
  rw [Multiset.map_map]
  congr 1
  funext a
  exact germ_restrict E i x hx a

/-- Zero summands can be removed after synchronizing representative germs. -/
theorem stalk_null_zero_cons (E : Enrichment X) (x : X) (s : Multiset (Stalk E x)) :
    IsNull (0 ::ₘ s) ↔ IsNull s := by
  obtain ⟨U,hU,t,rfl⟩ := exists_multiset_germ x s
  change IsNull (0 ::ₘ t.map (germ E U x hU)) ↔ IsNull (t.map (germ E U x hU))
  constructor
  · intro h
    have hn : IsNull ((0 ::ₘ t).map (germ E U x hU)) := by simpa using h
    obtain ⟨W,hW,i,ht⟩ := (null_germs_iff E x U hU _).mp hn
    change IsNull ((0 ::ₘ t).map (restrictHom E i)) at ht
    have ht' : @IsNull (E.obj W) inferInstance (t.map (restrictHom E i)) := by
      apply (null_zero_cons _).mp
      simpa only [Multiset.map_cons, map_zero] using ht
    have hg := (germHom E W x hW).map_null ht'
    change IsNull ((t.map (restrictHom E i)).map (germ E W x hW)) at hg
    rwa [map_germ_restrict] at hg
  · intro h
    have hn := (null_germs_iff E x U hU t).mp h
    obtain ⟨W,hW,i,ht⟩ := hn
    have hn : IsNull ((0 ::ₘ t).map (germ E U x hU)) := by
      apply (null_germs_iff E x U hU (0 ::ₘ t)).mpr
      refine ⟨W,hW,i,?_⟩
      simpa only [Multiset.map_cons, map_zero] using (null_zero_cons _).mpr ht
    simpa only [Multiset.map_cons, map_zero] using hn

/-- Null witnesses can be added after passing to the intersection neighborhood. -/
theorem stalk_null_add (E : Enrichment X) (x : X) {s t : Multiset (Stalk E x)}
    (hs : IsNull s) (ht : IsNull t) : IsNull (s + t) := by
  obtain ⟨U,hU,a,ha,rfl⟩ := hs
  obtain ⟨V,hV,b,hb,rfl⟩ := ht
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  refine ⟨U ⊓ V,⟨hU,hV⟩,a.map (restrictHom E i) + b.map (restrictHom E j),
    Band.add ((restrictHom E i).map_null ha) ((restrictHom E j).map_null hb),?_⟩
  rw [Multiset.map_add, map_germ_restrict, map_germ_restrict]

/-- Scaling a null witness uses a representative of the multiplier nearby. -/
theorem stalk_null_scale (E : Enrichment X) (x : X) (c : Stalk E x)
    {s : Multiset (Stalk E x)} (hs : IsNull s) : IsNull (s.map (c * ·)) := by
  obtain ⟨U,hU,a,ha,rfl⟩ := hs
  obtain ⟨V,hVU,hV,b,hb⟩ := X.presheaf.exists_le_germ_eq c hU
  let i : V ⟶ U := homOfLE hVU
  let b' : E.obj V := b
  refine ⟨V,hV,(a.map (restrictHom E i)).map (b' * ·),
    Band.scale (F := E.obj V) b' ((restrictHom E i).map_null ha),?_⟩
  rw [Multiset.map_map, Multiset.map_map, Multiset.map_map]
  congr 1
  funext z
  change germ E V x hV (b' * restrictHom E i z) = c * germ E U x hU z
  rw [map_mul, germ_restrict]
  exact congrArg (fun d => d * germ E U x hU z) hb

/-- Binary nullity gives a unique partner on the native stalk. -/
theorem stalk_unique_partner (E : Enrichment X) (x : X) (a : Stalk E x) :
    ∃! b, IsNull (a ::ₘ b ::ₘ 0 : Multiset (Stalk E x)) := by
  obtain ⟨U,hU,s,rfl⟩ := X.presheaf.exists_germ_eq a
  refine ⟨germ E U x hU (Band.negative (F := E.obj U) s), ?_, ?_⟩
  · have h := (germHom E U x hU).map_null (Band.null_pair (F := E.obj U) s)
    simp only [Multiset.map_cons, Multiset.map_zero] at h
    exact h
  · intro b hb
    obtain ⟨V,hVU,hV,t,ht⟩ := X.presheaf.exists_le_germ_eq b hU
    let i : V ⟶ U := homOfLE hVU
    change germ E V x hV t = b at ht
    change IsNull (germ E U x hU s ::ₘ b ::ₘ 0) at hb
    have hn : IsNull ((restrictHom E i s ::ₘ t ::ₘ 0).map (germ E V x hV)) := by
      simpa only [Multiset.map_cons, Multiset.map_zero, germ_restrict, ht] using hb
    obtain ⟨W,hW,j,hpair⟩ := (null_germs_iff E x V hV _).mp hn
    change IsNull ((restrictHom E i s ::ₘ t ::ₘ 0).map (restrictHom E j)) at hpair
    have he : restrictHom E j t = Band.negative (restrictHom E j (restrictHom E i s)) :=
      Band.eq_negative (by simpa only [Multiset.map_cons, Multiset.map_zero] using hpair)
    have hg := congrArg (germ E W x hW) he
    rw [← Hom.map_bandNegative, ← Hom.map_bandNegative] at hg
    simpa only [germ_restrict, ht] using hg

instance stalkBand (E : Enrichment X) (x : X) : Band (Stalk E x) where
  empty := ⟨⊤,by trivial,0,null_empty,rfl⟩
  zero_cons := stalk_null_zero_cons E x
  add := stalk_null_add E x
  scale := stalk_null_scale E x
  unique_partner := stalk_unique_partner E x

/-- The germ cocone on the actual neighborhood diagram of bands. -/
def stalkCocone (E : Enrichment X) (x : X) :
    Cocone ((OpenNhds.inclusion x).op ⋙ E.presheaf) where
  pt := .of (Stalk E x)
  ι := {
    app U := germHom E U.unop.val x U.unop.property
    naturality _U V i := Hom.ext fun a => X.presheaf.germ_res_apply i.unop x V.unop.property a }

/-- The intrinsic stalk is the colimit in bands, with its native monoid carrier. -/
def stalkIsColimit (E : Enrichment X) (x : X) : IsColimit (stalkCocone E x) := by
  let D := (OpenNhds.inclusion x).op ⋙ X.presheaf
  refine IsColimit.ofFaithful BandCat.toPointed (colimit.isColimit D) ?_ ?_
  · intro c
    refine { toMonoidWithZeroHom := colimit.desc D (BandCat.toPointed.mapCocone c), map_null := ?_ }
    rintro s ⟨U,hU,t,ht,rfl⟩
    have hn := (c.ι.app (op ⟨U,hU⟩)).map_null ht
    erw [Multiset.map_map]
    convert hn using 1 <;> try rfl
    apply congrArg (fun f => t.map f)
    funext a
    exact congrArg (fun f => f a) (colimit.ι_desc (BandCat.toPointed.mapCocone c) (op ⟨U,hU⟩))
  · intro c
    rfl

end BandSpace
