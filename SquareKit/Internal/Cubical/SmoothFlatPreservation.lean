import SquareKit.Internal.Cubical.SmoothComparisonNatural
import SquareKit.Internal.Cubical.SmoothExchangeSource

/-! Specialize recovered identity equivalences to arbitrary sections.
Use their action on both specified homotopies of a crisp equivalence. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Decoding
universe u
variable {K : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (h : IsPullback m q p (delta (p.app here)))
    {a : Bool → (δ (A.obj here) ⟶ B)} (ha : ∀ j, a j ≫ q = 𝟙 _)
    {b : Bool → (δ K ⟶ A)} (hb : ∀ j, b j ≫ p = 𝟙 _)
    (l : a false ≫ m = raw.map p ≫ b false) (r : a true ≫ m = Flat.eval A)

include h ha hb l r in
theorem at_sections :
    ∃ j : A ⟶ B, IsPullback j p q (delta ((b true).app here)) ∧
      j ≫ m = 𝟙 _ ∧ ∀ k, b k ≫ j = delta ((b true).app here) ≫ a k := by
  have e : delta ((b true).app here) ≫ delta (p.app here) = 𝟙 (δ K) := congrArg raw.map (hb true)
  have w : 𝟙 A ≫ p = (p ≫ delta ((b true).app here)) ≫ delta (p.app here) := by
    erw [Category.assoc, e, Category.comp_id, Category.id_comp]
  let j := h.lift _ _ w
  have u : j ≫ m = 𝟙 _ := h.lift_fst _ _ _
  have v : j ≫ q = p ≫ delta ((b true).app here) := h.lift_snd _ _ _
  refine ⟨j, IsPullback.of_right ?_ v h, u, ?_⟩
  · erw [u, e]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  intro k
  apply h.hom_ext
  · erw [Category.assoc, u, Category.comp_id, Category.assoc]
    cases k
    · erw [l, ← Category.assoc, e, Category.id_comp]
    · erw [r]
      exact (raw_eval (b true)).symm
  · erw [Category.assoc, v, ← Category.assoc, hb, Category.id_comp, Category.assoc, ha,
      Category.comp_id]
    rfl

include h ha hb l r in
theorem specialize_comparison (U : ReflexiveComparison q a ((b false).app here)) :
    ∃ (j : A ⟶ B) (e : IsPullback j p q (delta ((b true).app here)))
      (k : ∀ i, b i ≫ j = delta ((b true).app here) ≫ a i)
      (f : space (proj p b) ⟶ paths (display p) (introEnds p b))
      (v : VerticalInverse (source p b) (target p b) f),
      j ≫ m = 𝟙 _ ∧ U.laws.Restricts v (onSource e k hb ha) (onTarget e k) := by
  obtain ⟨j, e, w, k⟩ := at_sections h ha hb l r
  obtain ⟨f, v, o⟩ := VerticalInverse.restrict_exists
    (source_square e k hb ha) (target_square e k hb ha) U.laws
  exact ⟨j, e, k, f, v, w, o⟩

variable (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)

include P s hb in
theorem at_pair :
    ∃ f : space (proj p b) ⟶ paths (display p) (introEnds p b),
      ∃ v : VerticalInverse (source p b) (target p b) f,
      let t := IsPullback.of_hasPullback p (delta (p.app here))
      let d := pullback.snd p (delta (p.app here))
      let n := pullback.fst p (delta (p.app here))
      ∃ (a : Bool → (δ (A.obj here) ⟶ _)) (u : ∀ j, a j ≫ d = 𝟙 _)
        (c : Extension (box p) (source d a)) (D : Decoded (hb false) c)
        (U : ReflexiveComparison d a ((b false).app here))
        (i : paths (display d) (introEnds d a) ⟶ (Recenter.singleton (intro_over p (hb false))).total)
        (j : A ⟶ _) (e : IsPullback j p d (delta ((b true).app here)))
        (k : ∀ l, b l ≫ j = delta ((b true).app here) ≫ a l),
        a false ≫ n = raw.map p ≫ b false ∧ a true ≫ n = Flat.eval A ∧ j ≫ n = 𝟙 _ ∧
        D.laws.Restricts U.laws c.unit i ∧ U.path = D.reflPath ∧
        Witness.Joined (proj d a) (source d a) (U.decode ≫ Flat.ap (P.pull t).patch (P.pull t).lawful a)
          (pathsCounit (P.pull t).patch (P.pull t).lawful u) ∧
        U.laws.Restricts v (onSource e k hb u) (onTarget e k) := by
  let t := IsPullback.of_hasPullback p (delta (p.app here))
  obtain ⟨a, u, k, j⟩ := match_arguments (hb false) t
  obtain ⟨c, _, _⟩ := match_code t u P s
  let E := Pair.instanceAt (t.paste_horiz (classifyLocal s P).square) u Pair.localRule
  obtain ⟨D⟩ := reconstruct (hb false) t u k j P c E.inverse s
  obtain ⟨U, i, w, y, z⟩ := D.coherent t u k j (P.pull t) (SmallFibers.pull s t)
  obtain ⟨m, e, d, f, v, o, t₁⟩ := specialize_comparison t u hb k j U
  exact ⟨f, v, a, u, c, D, U, i, m, e, d, k, j, o, w, y, z, t₁⟩

def boxPath (L : Line (δ K) A) (u : L.Above p (Line.const (𝟙 _)))
    (e : ∀ j, L.atEnd j = b j) : Line (δ K) (space p) :=
  let z := abstractPath (𝟙 _) L u (a := b) (fun j => (e j).trans (Category.id_comp _).symm)
  Vertical.eval (introMap (proj p b) z ≫ (at_pair hb P s).choose)

theorem boxPath_laws (L : Line (δ K) A) (u : L.Above p (Line.const (𝟙 _)))
    (e : ∀ j, L.atEnd j = b j) :
    (boxPath hb P s L u e).Above (display p) (Line.const (𝟙 _)) ∧
    ∀ j, (boxPath hb P s L u e).atEnd j = introMap p (b j) := by
  let z := abstractPath (𝟙 _) L u (a := b) (fun j => (e j).trans (Category.id_comp _).symm)
  have k : z ≫ proj p b = 𝟙 _ := rfl
  obtain ⟨v, _⟩ := (at_pair hb P s).choose_spec
  let g := introMap (proj p b) z ≫ (at_pair hb P s).choose
  have o : g ≫ target p b = 𝟙 _ := by
    unfold g
    rw [Category.assoc, v.over]
    exact intro_over _ k
  have d : (Vertical.eval g).Above (display p) (Line.const (g ≫ target p b)) := eval_above g
  rw [o] at d
  exact ⟨d, fun j => (eval_end g j).trans
    ((congrArg (· ≫ introEnds p b j) o).trans (Category.id_comp _))⟩

section
variable {D : Ordinary.{u+1}} {d : D ⟶ δ K} {f g : A ⟶ D}
    (hf : f ≫ d = p ≫ delta (𝟙 K)) (hg : g ≫ d = p ≫ delta (𝟙 K))
    (Q : LocalOperations d) (t : SmallFibers.{u+1,u} d)

theorem raw_eval_id (A : Ordinary.{u+1}) : raw.map (eval A) = 𝟙 _ :=
  congrArg delta (show (eval A).app here = 𝟙 _ from
    constantMode.adjunction.right_triangle_components A |> fun w => by
      erw [constant_unit, Category.id_comp] at w
      exact w)

variable {n : B ⟶ D} (e : IsPullback n q d (delta (p.app here)))

theorem map_leaf {z : δ (A.obj here) ⟶ B} (l : z ≫ n = eval A ≫ f) :
    introMap q z ≫ change e = box p ≫ onMap hf := by
  erw [introMap, change, box, Category.assoc, mapTrees_leaf, ← Category.assoc,
    ← raw.map_comp, l, raw.map_comp, raw_eval_id, Category.id_comp]
  exact (onMap_box hf).symm

include Q t in
theorem homotopy (L : Line A D) (a : L.Above d (Line.const p))
    (l : L.atEnd false = f) (r : L.atEnd true = g) :
    ∃ (H : Line (space p) (space d)) (U : Line (δ (A.obj here)) B)
      (u : U.Above q (Line.const (𝟙 _))),
      H.Above (display d) (Line.const (display p)) ∧
      H.atEnd false = onMap hf ∧ H.atEnd true = onMap hg ∧
      U.post n = L.reindex (eval A) ∧
      H.reindex (box p) =
        (boxPath (b := U.atEnd) (fun j => Line.Above.atEnd u j) (Q.pull e)
          (SmallFibers.pull t e) U u (fun _ => rfl)).post (change e) := by
  have c : (L.reindex (eval A)).post d = (Line.const (𝟙 _)).post (delta (p.app here)) := by
    apply Line.ext
    intro X I z j
    exact (a (atLabel (eval A) z) j).trans (congrArg (fun m => atLabel m z) (eval_over p))
  obtain ⟨U, v, w⟩ := Line.pullback e _ _ c
  have u : U.Above q (Line.const (𝟙 _)) := fun z j => congrArg (fun R => Line.val R z j) w
  have k (j) : U.atEnd j ≫ n = eval A ≫ L.atEnd j := congrArg (fun R => Line.atEnd R j) v
  let Z := boxPath (b := U.atEnd) (fun j => Line.Above.atEnd u j) (Q.pull e)
    (SmallFibers.pull t e) U u (fun _ => rfl)
  obtain ⟨o, b⟩ := boxPath_laws (b := U.atEnd) (fun j => Line.Above.atEnd u j) (Q.pull e)
    (SmallFibers.pull t e) U u (fun _ => rfl)
  have start : (Z.post (change e)).atEnd false = box p ≫ onMap hf :=
    (congrArg (· ≫ change e) (b false)).trans (map_leaf hf e ((k false).trans (congrArg (eval A ≫ ·) l)))
  have finish : (Z.post (change e)).atEnd true = box p ≫ onMap hg :=
    (congrArg (· ≫ change e) (b true)).trans (map_leaf hg e ((k true).trans (congrArg (eval A ≫ ·) r)))
  have over : (Z.post (change e)).Above (display d) (Line.const (box p ≫ display p)) := by
    erw [box, display, leaf_over]
    intro X I z j
    exact (congrArg (fun m => atLabel m (Z.val z j)) (square e).w).trans
      (congrArg (atLabel (delta (p.app here))) (o z j))
  obtain ⟨H, y, z, x, b'⟩ := LocalLifting.line (LocalLifting.leaf _) (patch d) (filled Q.lawful)
    ((onMap_over hf).trans (Category.comp_id _)) ((onMap_over hg).trans (Category.comp_id _))
    _ over start finish
  exact ⟨H, U, u, y, z, x, v, b'⟩
end

section
variable {D : Ordinary.{u+1}} {d : D ⟶ δ K} {f : A ⟶ D} {g : D ⟶ A}
    (hf : f ≫ d = p) (hg : g ≫ p = d)

abbrev mapped := onMap (hf.trans (show p = p ≫ delta (𝟙 K) from (Category.comp_id _).symm))

theorem mapped_over : mapped hf ≫ display d = display p :=
  (onMap_over _).trans (Category.comp_id _)

theorem mapped_comp :
    mapped (show (f ≫ g) ≫ p = p by rw [Category.assoc, hg, hf]) = mapped hf ≫ mapped hg :=
  onMap_comp (hf.trans (show p = p ≫ delta (𝟙 K) from (Category.comp_id _).symm))
    (hg.trans (show d = d ≫ delta (𝟙 K) from (Category.comp_id _).symm))

variable (L : Line A A) (u : L.Above p (Line.const p))
    (l : L.atEnd false = f ≫ g) (r : L.atEnd true = 𝟙 _)

abbrev lift_recovery :=
  homotopy (f := f ≫ g) (g := 𝟙 A) (p := p) (d := p)
    (by erw [Category.assoc, hg, hf, Category.comp_id]) (by erw [Category.id_comp])
    P s (IsPullback.of_hasPullback p (delta (p.app here))) L u l r

def recovery := (lift_recovery P s hf hg L u l r).choose

theorem recovery_laws :
    (recovery P s hf hg L u l r).Above (display p) (Line.const (display p)) ∧
    (recovery P s hf hg L u l r).atEnd false = mapped hf ≫ mapped hg ∧
    (recovery P s hf hg L u l r).atEnd true = 𝟙 _ := by
  obtain ⟨_, _, a, b, c, _⟩ := (lift_recovery P s hf hg L u l r).choose_spec
  exact ⟨a, b.trans (mapped_comp hf hg), c.trans (onMap_id p)⟩

variable (Q : LocalOperations d) (t : SmallFibers.{u+1,u} d) (v : VerticalInverse p d f)

/-- Reuse the supplied inverse and both supplied recovery paths on leaves. -/
def preserve : VerticalInverse (display p) (display d) (mapped v.over) :=
  let left := recovery_laws P s v.over v.inv_over v.left v.left_over v.left_start v.left_finish
  let right := recovery_laws Q t v.inv_over v.over v.right v.right_over v.right_start v.right_finish
  ⟨mapped_over v.over, mapped v.inv_over, mapped_over v.inv_over,
    _, left.1, left.2.1, left.2.2, _, right.1, right.2.1, right.2.2⟩

include P s Q t in
theorem preserve_term :
    ∃ z : δ K ⟶ EquivalenceSpace.total (display p) (display d),
      EquivalenceSpace.Represents (display p) (display d) (𝟙 _) z
        (display p) (display d) (mapped v.over) (𝟙 _) (𝟙 _) :=
  EquivalenceSpace.represents (preserve P s Q t v) (filled Q.lawful) (filled P.lawful)

end
section
variable {D : Ordinary.{u+1}} {d : D ⟶ δ K} (Q : LocalOperations d)
    (t : SmallFibers.{u+1,u} d)

include P s Q t in
theorem preserve_internal {z : δ K ⟶ EquivalenceSpace.total p d}
    (e : z ≫ EquivalenceSpace.display p d = 𝟙 _) :
    ∃ (f : A ⟶ D) (hf : f ≫ d = p) (w : δ K ⟶ EquivalenceSpace.total (display p) (display d)),
      EquivalenceSpace.Represents p d (𝟙 _) z p d f (𝟙 _) (𝟙 _) ∧
      EquivalenceSpace.Represents (display p) (display d) (𝟙 _) w
        (display p) (display d) (mapped hf) (𝟙 _) (𝟙 _) := by
  have l : IsPullback (𝟙 A) p p (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have r : IsPullback (𝟙 D) d d (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨f, u, ⟨v⟩⟩ := LineTransport.read l r z e
  obtain ⟨w, k⟩ := preserve_term P s Q t v
  exact ⟨f, v.over, w, u, k⟩

end
end SquareKit.Cubical.SmoothModes.Flat
