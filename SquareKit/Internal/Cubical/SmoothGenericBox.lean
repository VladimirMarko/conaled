import SquareKit.Internal.Cubical.SmoothTubeComposition
import SquareKit.Internal.Cubical.SmoothExtentPart

/-! A single parameter object for all boxes in a closed mixed type. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {M P Q : Ordinary.{u}} {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ}

abbrev unitContext : Ordinary.{u} := constantMode.inverseImage.obj Presheaf.terminal.{u}
def toUnit (M : Ordinary.{u}) : M ⟶ unitContext where
  app X := Presheaf.terminalSub (M.obj X)
  naturality _ _ _ := rfl

structure OpenBox (M : Ordinary.{u}) (X : Siteᵒᵖ) (I : Cubeᵒᵖ) where
  cap : Value M X I
  face : Face.Carrier I.unop.dimension
  tube : TubeBranches (Value M) X (I := I) face
  good : TubeOver (Projection.ofMap (toUnit M)) cap tube

namespace OpenBox
variable (z : OpenBox M X I)
theorem ext {z w : OpenBox M X I} (c : z.cap = w.cap) (p : z.face = w.face)
    (r : ∀ {J : Cubeᵒᵖ} (k : I ⟶ J) (h h') {Y : Siteᵒᵖ} (f : X ⟶ Y) (j),
      z.tube k h f j = w.tube k h' f j) : z = w := by
  cases z
  cases w
  cases c
  cases p
  congr 1
  funext J k h Y f j
  exact r k h h f j

def act (z : OpenBox M X I) (f : X ⟶ Y) (k : I ⟶ J) : OpenBox M Y J :=
  ⟨_, _, _, z.good.restrict f k⟩

theorem act_id : z.act (𝟙 X) (𝟙 I) = z := by
  refine ext (z := z.act (𝟙 X) (𝟙 I)) (w := z) (move_id z.cap) rfl ?_
  intro J k h h' Y f j
  change z.tube (𝟙 I ≫ k) _ (𝟙 X ≫ f) j = _
  generalize_proofs
  simp

theorem act_act (f : X ⟶ Y) (k : I ⟶ J) (g : Y ⟶ Z) (l : J ⟶ K) :
    (z.act f k).act g l = z.act (f ≫ g) (k ≫ l) := by
  refine ext ?_ ?_ ?_
  · exact move_move z.cap f k g l
  · exact Face.substitute_comp l.unop k.unop z.face
  intro R n h h' U i j
  change z.tube (k ≫ l ≫ n) _ (f ≫ g ≫ i) j = z.tube ((k ≫ l) ≫ n) _ ((f ≫ g) ≫ i) j
  generalize_proofs
  simp

def all (M : Ordinary.{u}) : Ordinary.{u} :=
  Functor.curry.obj ({
    obj x := OpenBox M x.1 x.2
    map f := TypeCat.ofHom fun z => z.act f.1 f.2
    map_id _ := ConcreteCategory.hom_ext _ _ fun z => z.act_id
    map_comp f g := ConcreteCategory.hom_ext _ _ fun z => (z.act_act f.1 f.2 g.1 g.2).symm
  } : Siteᵒᵖ × Cubeᵒᵖ ⥤ Type u)

theorem move_eq (f : X ⟶ Y) (k : I ⟶ J) :
    move (W := all M) z f k = z.act f k := by
  refine (z.act_act f (𝟙 I) (𝟙 Y) k).trans ?_
  rw [Category.comp_id, Category.id_comp]

def base (M : Ordinary.{u}) : all M ⟶ M :=
  transformation (P := all M) (W := M) (fun x => x.cap) (by
    intro X Y I J x f k
    erw [move_eq]
    rfl)

def extent (M : Ordinary.{u}) : Extent (all M) where
  val z := z.face
  natural z f k := by erw [move_eq]; rfl

def sides (M : Ordinary.{u}) : Line (extent M).part M where
  val {X I} x r := x.val.tube (𝟙 I) x.property (𝟙 X) r
  natural {X Y I J} x r f k := by
    erw [Extent.part_move]
    have h : Face.Full (Face.substitute ((𝟙 I) ≫ k).unop x.val.face) := by
      rw [Category.id_comp]
      exact Face.full_substitute _ _ x.property
    refine (x.val.good.natural (𝟙 X) (𝟙 I) x.property r f k h).trans ?_
    let j := ((extent M).act x f k).property
    have l : ∀ (z : OpenBox M Y J) (p : Face.Full z.face), z = x.val.act f k →
        x.val.tube ((𝟙 I) ≫ k) h ((𝟙 X) ≫ f) (Cube.comp k.unop r) =
          z.tube (𝟙 J) p (𝟙 Y) (Cube.comp k.unop r) := by
      rintro _ p rfl
      unfold act
      dsimp only
      generalize_proofs
      simp
    exact l _ j (move_eq _ _ _)

theorem start (M : Ordinary.{u}) : (sides M).atEnd false = (extent M).incl ≫ base M := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact (x.val.good.bottom (𝟙 I) x.property (𝟙 X)).trans (move_id x.val.cap)

variable {L : Line P unitContext} {φ : Extent P} (b : Box (toUnit M) L φ)

def recordAt (x : Value P X I) : OpenBox M X I where
  cap := atLabel b.cap x
  face := φ.val x
  tube {_} k hk {_} f j := b.tube (move x f k) (by rw [← φ.natural]; exact hk) j
  good := {
    over := by intros; rfl
    bottom := fun {_} k hk {_} f => (b.bottom (move x f k) _).trans (label_move b.cap x f k)
    natural := by
      intro Y Z J K f k hk r g l hl
      have h : Face.Full (φ.val (move (move x f k) g l)) := by
        rw [move_move, ← φ.natural]; exact hl
      refine (b.natural _ _ _ g l h).trans ?_
      generalize_proofs
      simp only [move_move]
  }

def record : P ⟶ all M :=
  transformation (P := P) (W := all M) (recordAt b) (by
    intro X Y I J x f k
    erw [move_eq]
    refine ext ?_ ?_ ?_
    · exact (label_move b.cap x f k).symm
    · exact φ.natural x f k
    · intro K l h h' Z g j
      unfold recordAt act
      dsimp only
      generalize_proofs
      simp only [move_move])

theorem record_pre (σ : Q ⟶ P) : record (b.reindex σ) = σ ≫ record b := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  change recordAt (b.reindex σ) x = recordAt b (atLabel σ x)
  refine ext rfl rfl ?_
  intro J k h h' Y f j
  unfold recordAt Box.reindex
  dsimp only
  generalize_proofs
  simp only [label_move]

def composition (c : all M ⟶ M) : Composition (toUnit M) where
  comp _ _ b := record b ≫ c

theorem lawful {c : all M ⟶ M} (h : (extent M).incl ≫ c = (sides M).atEnd true) :
    (composition c).Lawful where
  over _ _ _ := by
    apply NatTrans.ext
    funext X
    exact (Presheaf.terminal_unique _).trans (Presheaf.terminal_unique _).symm
  full {P} L φ b {X I} x hx := by
    let z : Value (extent M).part X I := ⟨recordAt b x, hx⟩
    refine (congrArg (fun m => atLabel m z) h).trans ?_
    change b.tube (move x (𝟙 X) (𝟙 I)) _ _ = _
    generalize_proofs
    simp only [move_id]
  uniform _ _ b σ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (record_pre b σ).symm)
end OpenBox
end SquareKit.Cubical.SmoothModes
