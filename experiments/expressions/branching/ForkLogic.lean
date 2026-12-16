import MergingBand
import SquareKit.SheafQuantifier
import SquareKit.SheafDecidableEquality
import SquareKit.ListInitial.Presheaves

/-! Instantiate the predicate operations on the bottom topology. Model codes
live one universe above letters and observations. -/

namespace Branch
open CategoryTheory SquareKit SquareKit.RepresentableClassification FreeMagma
variable {w v u : World}

theorem restrict_lists {D : Model letters w} (h : D.Lists) (i : w ⟶ v) :
    (D.later i).Lists := by
  obtain ⟨xs, cover⟩ := h
  refine ⟨xs.map (D.send i), fun u j x => ?_⟩
  rw [List.map_map]
  have comp : D.send (i ≫ j) = D.send i ≫ (D.later i).send j :=
    (D.algebra.map_comp (representableGenericHom i.unop)
      ((representableMap i.unop).mapElements.map (representableGenericHom j.unop)))
  have h := cover u (i ≫ j) x
  rw [comp] at h
  exact h

theorem restrict_decision {D : Model letters w} (h : D.Decides) (i : w ⟶ v) :
    (D.later i).Decides :=
  fun u j => h u (i ≫ j)

theorem eval_later (D : Model letters w) (i : w ⟶ v) (a : FreeMagma Cut.Fork.Letter) :
    D.send i (D.eval (tree w a)) = (D.later i).eval (tree v a) := by
  rw [Model.eval_move, tree_move]

def witnesses : Subfunctor (models letters).codes where
  obj w := {D : Model letters w |
    D.Lists ∧ D.Decides ∧ D.Apart (D.eval (tree w p)) (D.eval (tree w q))}
  map {w v} i D h := by
    obtain ⟨l, d, ne⟩ := h
    refine ⟨restrict_lists l i, restrict_decision d i, ?_⟩
    intro u j e
    apply ne u (i ≫ j)
    rw [eval_later, eval_later]
    change (Model.later D i).send j ((Model.later D i).eval (tree v p)) =
      (Model.later D i).send j ((Model.later D i).eval (tree v q)) at e
    rw [eval_later, eval_later] at e
    exact e


open CategoryTheory SquareKit SheafPredicate
abbrev sh (A : World ⥤ Type 1) : Sheaf (⊥ : GrothendieckTopology Site) (Type 1) :=
  ⟨A, Presheaf.isSheaf_bot _⟩

theorem collapse {A : World ⥤ Type 1} (P : Subfunctor A) : P.sheafify ⊥ = P :=
  (P.eq_sheafify Presieve.isSheaf_bot Presieve.isSheaf_bot).symm

abbrev unitDiagram : World ⥤ Type 1 := (Functor.const World).obj PUnit
def forgetWitness : sh (models letters).codes ⟶ sh unitDiagram :=
  ⟨{app _ := ↾fun _ => PUnit.unit, naturality := by intros; rfl}⟩

def existsCounter : Subfunctor unitDiagram :=
  SheafImage.localImage witnesses forgetWitness

theorem existential (w : World) :
    (existsCounter.obj w) PUnit.unit ↔ HasCounter w := by
  unfold existsCounter SheafImage.localImage
  rw [collapse]
  constructor
  · rintro ⟨D, h, _⟩
    exact ⟨D, h⟩
  · rintro ⟨D, h⟩
    exact ⟨D, h, rfl⟩

def negative (P : Subfunctor unitDiagram) :=
  implication (A := sh unitDiagram) P (bottom (sh unitDiagram))

theorem deny (P : Subfunctor unitDiagram) (w : World) :
    ((negative P).obj w) PUnit.unit ↔ Deny (fun v => (P.obj v) PUnit.unit) w := by
  unfold negative bottom
  rw [collapse]
  constructor
  · exact fun h v i => h i
  · exact fun h v i => h v i

theorem internal_gap :
    ¬ (existsCounter.obj root) PUnit.unit ∧
    ¬ ((negative existsCounter).obj root) PUnit.unit ∧
    ((negative (negative existsCounter)).obj root) PUnit.unit := by
  simp only [deny, existential]
  exact ⟨gap.1, gap.2, dense root⟩

def equalFolds : Subfunctor (models letters).codes where
  obj w := {D : Model letters w | D.eval (tree w p) = D.eval (tree w q)}
  map {w v} i D h := by
    change Model.eval (Model.later D i) (tree v p) = Model.eval (Model.later D i) (tree v q)
    rw [← eval_later, ← eval_later]
    exact congrArg (Model.send D i) h

def validity : Subfunctor unitDiagram := all equalFolds forgetWitness

theorem universal (w : World) :
    (validity.obj w) PUnit.unit ↔ Holds letters w (tree w p) (tree w q) := by
  simp only [Holds, tree_move]
  exact ⟨fun h v i D => h i D rfl, fun h v i D _ => h v i D⟩

theorem negative_valid : ((negative validity).obj root) PUnit.unit := by
  rw [deny]
  exact fun v _ h => invalid _ ((universal v).mp h)


open CategoryTheory Cut.Fork SquareKit SquareKit.ListInitial.Presheaves

def eqAt (X : World ⥤ Type) (s t : (w : World) → X.obj w)
    (hs : ∀ {w v} (i : w ⟶ v), X.map i (s w) = s v)
    (ht : ∀ {w v} (i : w ⟶ v), X.map i (t w) = t v) : Subfunctor unitDiagram where
  obj w := fun _ => s w = t w
  map i _ e := (hs i).symm.trans ((congrArg (X.map i) e).trans (ht i))

def heads := eqAt letters (fun w => showAt w l) (fun w => showAt w l')
  (fun i => move i l) (fun i => move i l')

def tails := eqAt (listObject letters) (fun w => [showAt w r]) (fun w => [showAt w r'])
  (fun i => congrArg (fun a => [a]) (move i r))
  (fun i => congrArg (fun a => [a]) (move i r'))

def compared := eqAt (listObject letters) (fun w => [showAt w l, showAt w r])
  (fun w => [showAt w l', showAt w r'])
  (fun i => congrArg₂ (fun a b => [a, b]) (move i l) (move i r))
  (fun i => congrArg₂ (fun a b => [a, b]) (move i l') (move i r'))

def split : Subfunctor unitDiagram :=
  SheafPredicate.join (A := sh unitDiagram) (negative heads) (negative tails)

theorem no_local_split : ((negative compared).obj root) PUnit.unit ∧
    ¬ (split.obj root) PUnit.unit := by
  unfold split SheafPredicate.join
  rw [collapse]
  constructor
  · rw [deny]
    intro v _ e
    exact unequal v.unop.point (congrArg (List.map (fun x : letters.obj v => x.val)) e)
  · rintro (h|h)
    · exact (deny heads root).mp h _ (branch false) rfl
    · exact (deny tails root).mp h _ (branch true) rfl


open CategoryTheory SquareKit SheafPredicate SheafDecidableEquality
open MonoidalCategory

abbrev small (A : World ⥤ Type) : Sheaf (⊥ : GrothendieckTopology Site) Type :=
  ⟨A, Presheaf.isSheaf_bot _⟩

abbrev pairs := SheafRelation.product (small letters) (small letters)
abbrev tests := SheafRelation.product pairs (small (letters.functorHom bits))

def inputs : tests ⟶ pairs :=
  ⟨{ app _ := ↾fun p => p.1, naturality := by intros; rfl }⟩

def separated : Subfunctor tests.obj where
  obj w := {z | z.2.app w (𝟙 w) z.1.1 ≠ z.2.app w (𝟙 w) z.1.2}
  map {w v} i z ne := by
    have e (x : letters.obj w) : z.2.app v i (letters.map i x) = z.2.app w (𝟙 w) x :=
      ConcreteCategory.congr_hom (z.2.naturality i (𝟙 w)) x
    exact fun h => ne ((e _).symm.trans (h.trans (e _)))

theorem observable :
    inequality (small letters) ≤ SheafImage.localImage separated inputs := by
  unfold SheafImage.localImage inequality bottom
  rw [← Subfunctor.eq_sheafify _ Presieve.isSheaf_bot Presieve.isSheaf_bot,
    ← Subfunctor.eq_sheafify _ Presieve.isSheaf_bot Presieve.isSheaf_bot]
  intro w ab ne
  obtain ⟨f, h⟩ := distinguishes w ab.1 ab.2 (fun v i => ne i)
  refine ⟨(ab, f), ?_, rfl⟩
  have d := h w (𝟙 w)
  rw [letters.map_id] at d
  exact d


/-- A single substitution refutes the local implication at the root. -/
theorem no_extraction :
    ¬ ((implication (A := sh unitDiagram) (negative validity) existsCounter).obj root)
        PUnit.unit := by
  intro h
  exact internal_gap.1 (h (𝟙 root) negative_valid)

theorem no_splitting :
    ¬ ((implication (A := sh unitDiagram) (negative compared) split).obj root)
        PUnit.unit := by
  intro h
  exact no_local_split.2 (h (𝟙 root) no_local_split.1)

theorem reversed_order :
    Counter letters root (tree root p) (tree root (FreeMagma.of Cut.Fork.r * FreeMagma.of Cut.Fork.l)) :=
  (local_iff _ _ _).mpr root_success

/-- The witness separating the two orders retains its full carrier at each tip
even though the alphabet loses a distinction. -/
theorem reversed_bijections :
    ∃ D : Model letters root, D.Lists ∧ D.Decides ∧
      D.Apart (D.eval (tree root p))
        (D.eval (tree root (FreeMagma.of Cut.Fork.r * FreeMagma.of Cut.Fork.l))) ∧
      ∀ (v : World) (i : root ⟶ v), Function.Bijective (D.send i) := by
  obtain ⟨D,listed,decides,separates⟩ := reversed_order
  exact ⟨D,listed,decides,separates,fun _ i => Model.transports decides listed i⟩

end Branch
