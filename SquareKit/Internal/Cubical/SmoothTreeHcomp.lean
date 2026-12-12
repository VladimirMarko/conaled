import SquareKit.Internal.Cubical.SmoothComposition

/-! Compose a homogeneous box by its tree constructor. The value on
a newly full face is the specified top of the tube. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {A P Q R W : Ordinary.{u}}
variable {π : A ⟶ W} {φ : Extent P}
namespace IndexedTree

theorem Total.move_eq (t : Total π X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (W := trees π) t f k = t.restrict f k := by
  have e := t.restrict_comp f (𝟙 I) (𝟙 Y) k
  rw [Category.id_comp, Category.comp_id] at e
  exact e

namespace Homogeneous
variable {p : P ⟶ W} (b : Box (baseMap π) (Line.const p) φ)

theorem cap_over (x : Value P X I) : (atLabel b.cap x).base = atLabel p x :=
  congrArg (fun a : P ⟶ W => atLabel a x) b.start

theorem tube_over (x : Value P X I) (h r) : (b.tube x h r).base = atLabel p x :=
  b.over _ _ _

def sides (x : Value P X I) : TubeBranches (Raw A) X (I := I) (φ.val x) :=
  fun {_} k hk {_} f r => (b.tube (move x f k) (by rw [← φ.natural]; exact hk) r).tree

theorem sides_compatible (x : Value P X I) : Raw.Compatible (sides b x) := by
  intro Y Z J K f k hk r g l hl
  have h : Face.Full (φ.val (move x f k)) := by rw [← φ.natural]; exact hk
  have h' : Face.Full (φ.val (move (move x f k) g l)) := by
    rw [move_move, ← φ.natural]; exact hl
  have e := b.natural _ h r g l h'
  have e := (Total.move_eq (b.tube _ h r) g l).symm.trans e
  have t := congrArg Total.tree e
  have eq : ∀ (y : Value P Z K) (hy : Face.Full (φ.val y)), y = move x (f ≫ g) (k ≫ l) →
      (b.tube y hy (Cube.comp l.unop r)).tree = sides b x (k ≫ l) hl (f ≫ g) (Cube.comp l.unop r) := by
    rintro _ _ rfl
    rfl
  exact t.trans (eq _ _ (move_move _ _ _ _ _))

theorem sides_bottom (x : Value P X I) (k : I ⟶ J) (hk) (f : X ⟶ Y) :
    sides b x k hk f (Cube.endpoint _ false) = (atLabel b.cap x).tree.act f k := by
  have h : Face.Full (φ.val (move x f k)) := by rw [← φ.natural]; exact hk
  exact congrArg Total.tree ((b.bottom _ h).trans
    ((label_move b.cap x f k).trans (Total.move_eq _ _ _)))

open Classical in
def result (x : Value P X I) : Total π X I :=
  if h : Face.Full (φ.val x) then b.tube x h (Cube.endpoint _ true)
  else {
    base := atLabel p x
    tree := .hcomp _ h (atLabel b.cap x).tree (sides b x)
    good := by
      refine Good.hcomp ?_ (sides_compatible b x) (fun {_} k hk {_} f => sides_bottom b x k hk f) ?_
      · rw [← cap_over b x]
        exact (atLabel b.cap x).good
      · intro J k hk Y f r
        have ht : Face.Full (φ.val (move x f k)) := by rw [← φ.natural]; exact hk
        rw [← label_move, ← tube_over b _ ht r]
        exact (b.tube _ ht r).good }

theorem result_full (x : Value P X I) (h : Face.Full (φ.val x)) :
    result b x = b.tube x h (Cube.endpoint _ true) := by simp only [result, h, ↓reduceDIte]; rfl

theorem result_base (x : Value P X I) : (result b x).base = atLabel p x := by
  by_cases hx : Face.Full (φ.val x)
  · rw [result_full b x hx]; exact tube_over b x hx _
  · simp only [result, hx, ↓reduceDIte]

theorem result_natural (x : Value P X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (W := trees π) (result b x) f k = result b (move x f k) := by
  by_cases h : Face.Full (φ.val x)
  · have h' : Face.Full (φ.val (move x f k)) := by
      rw [← φ.natural]; exact Face.full_substitute _ _ h
    rw [result_full b x h, result_full b _ h']
    exact (b.natural x h _ f k h').trans (by rw [Cube.comp_endpoint])
  rw [Total.move_eq]
  apply Total.ext
  · change move (result b x).base f k = _
    rw [result_base, result_base, label_move]
  by_cases h' : Face.Full (φ.val (move x f k))
  · rw [result_full b _ h']
    simp only [result, h, ↓reduceDIte, Total.restrict]
    exact Raw.comp_full _ _ f k (by rw [φ.natural]; exact h')
  simp only [result, h, h', ↓reduceDIte, Total.restrict]
  rw [Raw.comp_partial _ _ f k (by rw [φ.natural]; exact h')]
  refine Raw.hcomp_ext (φ.natural x f k) ?_ ?_
  · exact congrArg Total.tree ((Total.move_eq _ _ _).symm.trans (label_move b.cap x f k).symm)
  · intro K l hl hm Z g r
    have eq : ∀ (y : Value P Z K) (hy : Face.Full (φ.val y)), y = move x (f ≫ g) (k ≫ l) →
        (b.tube y hy r).tree = sides b x (k ≫ l) (by rw [Face.substitute_comp] at hl; exact hl) (f ≫ g) r := by
      rintro _ _ rfl
      rfl
    exact (eq _ (by rw [← φ.natural]; exact hm) (move_move x f k g l)).symm

def top : P ⟶ trees π := transformation (result b) (result_natural b)

theorem top_over : top b ≫ baseMap π = p := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact result_base b x

theorem uniform (σ : Q ⟶ P) :
    σ ≫ top b = top (p := σ ≫ p) (φ := φ.reindex σ) (b.reindex σ) := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  let y := atLabel σ x
  let c : Box (baseMap π) (Line.const (σ ≫ p)) (φ.reindex σ) := b.reindex σ
  change result b y = result c x
  by_cases h : Face.Full (φ.val y)
  · rw [result_full b y h, result_full c x h]; rfl
  have h' : ¬ Face.Full ((φ.reindex σ).val x) := h
  simp only [result, h, h', ↓reduceDIte]
  refine Total.ext rfl ?_
  refine Raw.hcomp_ext rfl rfl ?_
  intro J k hk hl Y f r
  have eq : ∀ (z : Value P Y J) (hz : Face.Full (φ.val z)), z = move y f k →
      (b.tube z hz r).tree = sides b y k hk f r := by
    rintro _ _ rfl
    rfl
  exact (eq _ (show Face.Full (φ.val (atLabel σ (move x f k))) by
    rw [label_move, ← φ.natural]; exact hk) (label_move σ x f k)).symm

end Homogeneous
end IndexedTree

end SquareKit.Cubical.SmoothModes
