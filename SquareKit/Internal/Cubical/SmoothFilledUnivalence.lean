import SquareKit.Internal.Cubical.SmoothPatchPaths
import SquareKit.Internal.Cubical.SmoothUnivalence

/-! Transport for the filled decoder, including comparison with local transport. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Decoding
open CategoryTheory Limits IndexedTree LineTransport Witness Realign
universe u
variable {W T A : Ordinary.{u+1}} {t : T ⟶ W} {a : A ⟶ W}

private theorem filled_transport {α : T ⟶ codeSpace} {β : A ⟶ codeSpace}
    {c d : W ⟶ baseCodes} {g : T ⟶ A}
    (s : IsPullback α t decoderMap c) (q : IsPullback β a decoderMap d)
    (v : VerticalInverse t a g) :
    ∃ (L : Line W baseCodes) (z : L.atEnd false = c) (o : L.atEnd true = d),
      Joined a t g (LineTransport.map L composition_lawful (z.symm ▸ s) (o.symm ▸ q)) := by
  obtain ⟨L, z, o, h⟩ := code_path_transport s q v
  subst c d
  exact ⟨L, rfl, rfl, h (forward L composition s) _
    (Composition.followLine_over _ composition_lawful _)
    (Composition.followLine_start _ composition_lawful _)
    (LineTransport.label composition_lawful L s q).symm (LineTransport.over composition_lawful L s q)⟩

/-- Apply Glue to the generic equivalence. Lift its computation path with
both complete witnesses fixed using only the pulled compositions. -/
theorem filled_right : Witness.RightInverse composition_lawful.{u} := by
  intro W T A t a α β c s q
  let i := EquivalenceSpace.display t a
  let l := IsPullback.of_hasPullback t i
  let m := IsPullback.of_hasPullback a i
  obtain ⟨g, hg, ⟨v⟩⟩ := LineTransport.read l m (𝟙 _) (Category.id_comp _)
  obtain ⟨L, z, o, H, h, h₀, h₁⟩ := filled_transport (l.paste_horiz s) (m.paste_horiz q) v
  obtain ⟨u, w, e⟩ := (paths c).line_exists i L (fun _ _ => rfl)
    (by intro j; cases j; exact z; exact o)
  have d : (LineTransport.generic c).reindex u = L := by
    rw [LineTransport.generic, ← Vertical.Along.line_pre, Category.comp_id, e]
  have hf := LineTransport.apply composition_lawful c s q l m u w L d
    (z.symm ▸ l.paste_horiz s) (o.symm ▸ m.paste_horiz q)
  exact ⟨u, w, equiv_joined l m (Composition.pull_lawful composition_lawful s)
    (Composition.pull_lawful composition_lawful q) hf hg
    ⟨H.reverse, fun x r => h x (Chain.reverse r),
      (H.reverse_atEnd false).trans h₁, (H.reverse_atEnd true).trans h₀⟩⟩

/-- Univalence for every pair of filled codes, without any local lift. -/
theorem filled_univalence {α : T ⟶ codeSpace} {β : A ⟶ codeSpace}
    (c : Bool → (W ⟶ baseCodes)) (s : IsPullback α t decoderMap (c false))
    (q : IsPullback β a decoderMap (c true)) : Univalent composition_lawful c s q :=
  Witness.of_right composition_lawful c s q universeComposition_lawful filled_right

open PatchCode
variable {α : T ⟶ E} {β : A ⟶ E}

/-- Dropping patches preserves the actual transport function. -/
theorem forget_transport (L : Line W V)
    (s : IsPullback α t localMap (L.atEnd false)) (q : IsPullback β a localMap (L.atEnd true)) :
    LineTransport.map L local_lawful s q =
      LineTransport.map (L.post drop) composition_lawful
        (s.paste_horiz forget_square) (q.paste_horiz forget_square) := by
  apply (q.paste_horiz forget_square).hom_ext
  · refine (Category.assoc _ β dropTotal).symm.trans ?_
    refine (congrArg (· ≫ dropTotal) (LineTransport.label local_lawful L s q)).trans ?_
    refine Eq.trans ?_ (LineTransport.label composition_lawful (L.post drop)
      (s.paste_horiz forget_square) (q.paste_horiz forget_square)).symm
    refine (congrArg (· ≫ dropTotal) (Composition.fill_finish _ _ local_lawful)).trans ?_
    refine Eq.trans ?_ (Composition.fill_finish _ _ composition_lawful).symm
    exact Composition.pull_label composition_lawful forget_square _
  · exact (LineTransport.over local_lawful L s q).trans (LineTransport.over composition_lawful
      (L.post drop) (s.paste_horiz forget_square) (q.paste_horiz forget_square)).symm

private theorem same_function {P X Y : Ordinary.{u+1}} {i : P ⟶ W} {r : X ⟶ P} {b : Y ⟶ P}
    {j : X ⟶ T} {k : Y ⟶ A} (l : IsPullback j r t i)
    {z z' : P ⟶ EquivalenceSpace.total t a} {g f : X ⟶ Y}
    (u : EquivalenceSpace.Represents t a i z r b g j k)
    (v : EquivalenceSpace.Represents t a i z' r b f j k) (e : g = f) :
    z ≫ EquivalenceSpace.forget t a = z' ≫ EquivalenceSpace.forget t a := by
  have w : (z ≫ EquivalenceSpace.forget t a) ≫ FunctionGraph.base t a = i :=
    (Category.assoc _ _ _).trans u.2.1
  have w' : (z' ≫ EquivalenceSpace.forget t a) ≫ FunctionGraph.base t a = i :=
    (Category.assoc _ _ _).trans v.2.1
  exact SectionSpace.atSquare_ext l.flip (i := t) (q := a) w w'
    ((eval_eq l u w).trans ((congrArg (· ≫ k) e).trans (eval_eq l v w').symm))

/-- Project a local code path to the filled universe. The complete forward
maps are joined over their common underlying function. -/
theorem forget_equivalence (c : Bool → (W ⟶ V))
    (s : IsPullback α t localMap (c false)) (q : IsPullback β a localMap (c true)) :
    let d := fun n => c n ≫ drop
    ∃ f : (paths c).total ⟶ (paths d).total,
      f ≫ (paths d).display = (paths c).display ∧
      (paths d).line f = (LineTransport.generic c).post drop ∧
      let z := pathToEquiv local_lawful c s q
      let z' := f ≫ pathToEquiv composition_lawful d
        (s.paste_horiz forget_square) (q.paste_horiz forget_square)
      z ≫ EquivalenceSpace.forget t a = z' ≫ EquivalenceSpace.forget t a ∧
      Joined (EquivalenceSpace.forget t a) (z' ≫ EquivalenceSpace.forget t a) z z' := by
  intro d
  let L := LineTransport.generic c
  let f := pathProjection c
  have w : f ≫ (paths d).display = (paths c).display := projection_over c
  have h : (paths d).line f = L.post drop := projection_line c
  refine ⟨f, w, h, ?_⟩
  intro z z'
  have e : (LineTransport.generic d).reindex f = L.post drop := by
    rw [LineTransport.generic, ← Vertical.Along.line_pre, Category.comp_id, h]
  have u := (represents local_lawful c s q).choose_spec
  have v := evaluate (source c) (target c) composition_lawful d
    (s.paste_horiz forget_square) (q.paste_horiz forget_square) w e
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
    ((start c s).paste_horiz forget_square) ((finish c q).paste_horiz forget_square)
  have eq := same_function (source c) u v (forget_transport L (start c s) (finish c q))
  let ops : LocalOperations localMap.{u} := ⟨_, local_lawful, localPatch⟩
  exact ⟨eq, witnesses (ops.pull s) (ops.pull q) eq⟩

end SquareKit.Cubical.SmoothModes.Mixed.Decoding
