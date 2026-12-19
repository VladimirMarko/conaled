import SquareKit.Internal.Cubical.SmoothBasedDecode
import SquareKit.Internal.Cubical.SmoothFlatLaws

/-! Naturality of the reconstructed comparison at a map preserving the marked substitution. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Recenter Mixed
universe u
variable {K L J : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K} {q : B ⟶ δ L}
    {a : Bool → (δ K ⟶ A)} {b : Bool → (δ L ⟶ B)}
    {x : J ⟶ K} {y : J ⟶ L} {s : K ⟶ L} {m : A ⟶ B}
    (h : m ≫ q = p ≫ delta s) (k : ∀ j, a j ≫ m = delta s ≫ b j)

include k in
theorem mapped_ends (j : Bool) :
    introEnds p a j ≫ onMap h = delta s ≫ introEnds q b j := by
  rw [introEnds, onMap_intro, k, introMap, raw.map_comp, Category.assoc]
  rfl

abbrev mapBoxPath := pathMap (onMap_over h) (mapped_ends h k)
abbrev mapPathBox := onMap (pathMap_over h k)

include k in
theorem maps_refl {z : δ J ⟶ paths p a} {w : δ J ⟶ paths q b}
    (e : x ≫ s = y)
    (l : z ≫ proj p a = delta x) (r : w ≫ proj q b = delta y)
    (u : Vertical.eval z = Line.const (delta x ≫ a false))
    (v : Vertical.eval w = Line.const (delta y ≫ b false)) :
    z ≫ pathMap h k = w := by
  have d : delta x ≫ delta s = delta y := congrArg delta e
  apply paths_ext
  · rw [Category.assoc, pathMap_over, ← Category.assoc, l, d, r]
  · rw [pathMap_eval, u, v]
    exact congrArg Line.const (show (delta x ≫ a false) ≫ m = delta y ≫ b false by
      rw [Category.assoc, k, ← Category.assoc, d])

structure ReflexiveComparison (p : A ⟶ δ K) (a : Bool → (δ K ⟶ A)) (x : J ⟶ K) where
  path : δ J ⟶ paths p a
  over : path ≫ proj p a = delta x
  constant : Vertical.eval path = Line.const (delta x ≫ a false)
  based : BasedInduction (raw.map path)
  decode : space (proj p a) ⟶ paths (display p) (introEnds p a)
  laws : VerticalInverse (source p a) (target p a) decode
  refl : δ J ⟶ paths (display p) (introEnds p a)
  projects : refl ≫ target p a = delta x
  value : Vertical.eval refl = Line.const (delta x ≫ introEnds p a false)
  beta : Witness.Joined (target p a) (delta x) (introMap (proj p a) path ≫ decode) refl

variable (U : ReflexiveComparison p a x) (V : ReflexiveComparison q b y)

theorem ReflexiveComparison.intro_over :
    introMap (proj p a) U.path ≫ source p a = delta x := by
  rw [introMap, source, display, box, Category.assoc, leaf_over, ← raw.map_comp, U.over]
  rfl

theorem ReflexiveComparison.natural (e : x ≫ s = y)
    (hb : ∀ j, b j ≫ q = 𝟙 _) (Q : LocalOperations q) (sq : SmallFibers.{u+1,u} q) :
    Witness.Joined (target q b) (source p a ≫ delta s)
      (U.decode ≫ mapBoxPath h k) (mapPathBox h k ≫ V.decode) := by
  let R := targetOps hb Q.lawful
  have t : SmallFibers.{u+1,u} (target q b) := Vertical.small_fibers (small sq)
  have f : mapBoxPath h k ≫ target q b = target p a ≫ delta s := pathMap_over _ _
  have r : introMap (proj p a) U.path ≫ mapPathBox h k = introMap (proj q b) V.path := by
    rw [mapPathBox, onMap_intro, maps_refl h k e U.over V.over U.constant V.constant]
  have d : U.refl ≫ mapBoxPath h k = V.refl :=
    maps_refl (onMap_over h) (mapped_ends h k) e U.projects V.projects U.value V.value
  have c : delta x ≫ delta s = delta y := congrArg delta e
  obtain ⟨L, u, l, w⟩ := U.beta
  obtain ⟨M, v, n, z⟩ := V.beta
  have m : (L.post (mapBoxPath h k)).Above (target q b) (Line.const (delta y)) := by
    intro Z I j a
    exact (congrArg (fun g => atLabel g (L.val j a)) f).trans
      ((congrArg (atLabel (delta s)) (u j a)).trans (congrArg (fun g => atLabel g j) c))
  obtain ⟨H, o, i, j⟩ := compare_lifts R.lawful m v
    ((congrArg (· ≫ mapBoxPath h k) w).trans (d.trans z.symm))
  refine BasedInduction.compare (BasedInduction.extend U.based (LocalLifting.leaf _)) R t
    ((Category.assoc _ _ _).trans ((congrArg (U.decode ≫ ·) f).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ delta s) U.laws.over))))
    (by rw [Category.assoc, V.laws.over]; exact onMap_over _) ?_
  change Witness.Joined _ (introMap _ U.path ≫ source p a ≫ delta s)
    (introMap _ U.path ≫ U.decode ≫ _) (introMap _ U.path ≫ mapPathBox h k ≫ _)
  erw [← Category.assoc, U.intro_over, c, ← Category.assoc _ (mapPathBox h k), r]
  exact ⟨H, o, i.trans ((congrArg (· ≫ mapBoxPath h k) l).trans (Category.assoc _ _ _)), j.trans n⟩


section
variable {K : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {x : δ K ⟶ A} {hx : x ≫ p = 𝟙 _}
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (squareQ : IsPullback m q p (delta (p.app here)))
    {a : Bool → (δ (A.obj here) ⟶ B)} (ha : ∀ j, a j ≫ q = 𝟙 _)
    (l : a false ≫ m = raw.map p ≫ x) (r : a true ≫ m = Flat.eval A)
    {c : Extension (box p) (source q a)} (D : Decoded hx c)

include squareQ ha l r D in
theorem Decoded.coherent (Q : LocalOperations q) (s : SmallFibers.{u+1,u} q) :
    ∃ (U : ReflexiveComparison q a (x.app here))
      (n : paths (display q) (introEnds q a) ⟶ (singleton (intro_over p hx)).total),
      D.laws.Restricts U.laws c.unit n ∧ U.path = D.reflPath ∧
      Witness.Joined (proj q a) (source q a) (U.decode ≫ Flat.ap Q.patch Q.lawful a)
        (pathsCounit Q.patch Q.lawful ha) := by
  obtain ⟨n, g, w, t, u, o⟩ := D.restrict squareQ ha l r
  obtain ⟨b, e, k, j⟩ := D.refl squareQ ha t u o
  exact ⟨⟨D.reflPath, D.over, D.constant, D.induction, g, w, b, e, k, j⟩,
    n, o, rfl, D.counit squareQ ha t u o Q s⟩

end

section
variable {D E : Ordinary.{u+1}} {p' : D ⟶ δ J} {q' : E ⟶ δ J}
    {i : A ⟶ D} {j : B ⟶ E} {f : D ⟶ E}
    {α : K ⟶ J} {β : L ⟶ J}
    (u : IsPullback i p p' (delta α)) (v : IsPullback j q q' (delta β))

include u v in
theorem lift_map (hf : f ≫ q' = p') (e : s ≫ β = α) :
    ∃ m : A ⟶ B, m ≫ q = p ≫ delta s ∧ m ≫ j = i ≫ f := by
  have w : (i ≫ f) ≫ q' = (p ≫ delta s) ≫ delta β := by
    rw [Category.assoc, hf, u.w, Category.assoc]
    exact congrArg (p ≫ ·) (congrArg delta e.symm)
  exact ⟨v.lift _ _ w, v.lift_snd _ _ _, v.lift_fst _ _ _⟩
end

section
variable {D E M N : Ordinary.{u+1}} {d : D ⟶ δ J} {J' : Context.{u+1}} {e : E ⟶ δ J'}
    {r : M ⟶ δ (D.obj here)} {t : N ⟶ δ (E.obj here)}
    {i : M ⟶ D} {j : N ⟶ E} {f : D ⟶ E} {z : δ J ⟶ D} {z' : δ J' ⟶ E} {σ : J ⟶ J'}
    {c : Bool → (δ (D.obj here) ⟶ M)} {b' : Bool → (δ (E.obj here) ⟶ N)}
    (u : IsPullback i r d (delta (d.app here))) (v : IsPullback j t e (delta (e.app here)))
    (hc : ∀ k, c k ≫ r = 𝟙 _) (hb : ∀ k, b' k ≫ t = 𝟙 _)
    (l : c false ≫ i = raw.map d ≫ z) (w : c true ≫ i = Flat.eval D)
    (l' : b' false ≫ j = raw.map e ≫ z') (w' : b' true ≫ j = Flat.eval E)

include u v hc hb l w l' w' in
theorem lift_endpoints (hf : f ≫ e = d ≫ delta σ) (hz : z ≫ f = delta σ ≫ z') :
    ∃ (g : M ⟶ N), g ≫ t = r ≫ delta (f.app here) ∧
      (∀ n, c n ≫ g = delta (f.app here) ≫ b' n) ∧ g ≫ j = i ≫ f := by
  have sq : (i ≫ f) ≫ e = (r ≫ delta (f.app here)) ≫ delta (e.app here) := by
    erw [Category.assoc, hf, ← Category.assoc, u.w, Category.assoc, Category.assoc]
    exact congrArg (r ≫ ·) (congrArg delta (NatTrans.congr_app hf here).symm)
  let g := v.lift _ _ sq
  have h : g ≫ t = r ≫ delta (f.app here) := v.lift_snd _ _ _
  have a : g ≫ j = i ≫ f := v.lift_fst _ _ _
  have k (n) : c n ≫ g = delta (f.app here) ≫ b' n := by
    apply v.hom_ext
    · rw [Category.assoc, a, ← Category.assoc, Category.assoc (delta _)]
      cases n
      · rw [l, l']
        have d₁ : raw.map f ≫ raw.map e = raw.map d ≫ delta σ :=
          (raw.map_comp f e).symm.trans ((congrArg raw.map hf).trans (raw.map_comp _ _))
        erw [Category.assoc, hz, ← Category.assoc (raw.map f), d₁, Category.assoc]
        rfl
      · rw [w, w']
        exact (constantMode.adjunction.counit.naturality f).symm
    · rw [Category.assoc, h, ← Category.assoc, hc, Category.id_comp, Category.assoc, hb, Category.comp_id]
  exact ⟨g, h, k, a⟩

end

section
variable {D E M N : Ordinary.{u+1}} {d : D ⟶ δ J} {e : E ⟶ δ J}
    {r : M ⟶ δ (D.obj here)} {t : N ⟶ δ (E.obj here)}
    {i : M ⟶ D} {j : N ⟶ E} {f : D ⟶ E} {z : δ J ⟶ D}
    {c : Bool → (δ (D.obj here) ⟶ M)} {b' : Bool → (δ (E.obj here) ⟶ N)}
    (u : IsPullback i r d (delta (d.app here))) (v : IsPullback j t e (delta (e.app here)))
    (hc : ∀ k, c k ≫ r = 𝟙 _) (hb : ∀ k, b' k ≫ t = 𝟙 _)
    (l : c false ≫ i = raw.map d ≫ z) (w : c true ≫ i = Flat.eval D)
    (l' : b' false ≫ j = raw.map e ≫ z ≫ f) (w' : b' true ≫ j = Flat.eval E)

include u v hc hb l w l' w' in
theorem generic_natural (hf : f ≫ e = d) (Q : LocalOperations e)
    (se : SmallFibers.{u+1,u} e)
    (C : ReflexiveComparison r c (z.app here))
    (B' : ReflexiveComparison t b' ((z ≫ f).app here)) :
    ∃ (g : M ⟶ N) (h : g ≫ t = r ≫ delta (f.app here))
      (k : ∀ n, c n ≫ g = delta (f.app here) ≫ b' n),
      g ≫ j = i ≫ f ∧ Witness.Joined (target t b') (source r c ≫ delta (f.app here))
        (C.decode ≫ mapBoxPath h k) (mapPathBox h k ≫ B'.decode) := by
  obtain ⟨g, h, k, a⟩ := lift_endpoints (σ := 𝟙 _) u v hc hb l w l' w'
    (hf.trans (Category.comp_id _).symm) (Category.id_comp _).symm
  exact ⟨g, h, k, a, C.natural h k B' rfl hb (Q.pull v) (SmallFibers.pull se v)⟩
end
end SquareKit.Cubical.SmoothModes.Flat
