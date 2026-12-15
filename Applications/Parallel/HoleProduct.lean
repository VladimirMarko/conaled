import Applications.Parallel.Holes
import Applications.Convolution.ShufflePositions

/-! Product rule before counting. The shuffle colors the successive choices
of holes, irrespective of the order in which the leaves occur in the tree. -/
namespace Applications.Parallel.Holes
open Convolution.Shuffle

variable {α : Type*} {A : Type} {l r : Shape} {a : α} {w : List α}

abbrev Parts (A : Type) (l r : Shape) (w : List α) :=
  Σ c : Coloring Bool w, Context A l (subword false w c).length ×
    Context A r (subword true w c).length

private def onLeft (p : Pos l) (z : Parts A (erase l p) r w) : Parts A l r (a :: w) :=
  ⟨(false,z.1),⟨p,z.2.1⟩,z.2.2⟩

private def onRight (p : Pos r) (z : Parts A l (erase r p) w) : Parts A l r (a :: w) :=
  ⟨(true,z.1),z.2.1,⟨p,z.2.2⟩⟩

def partition : (w : List α) → (l r : Shape) →
    Context A (.prod l r) w.length → Parts A l r w
  | [], _, _, h => ⟨PUnit.unit,h⟩
  | _ :: w, l, r, ⟨.inl p,h⟩ => onLeft p (partition w (erase l p) r h)
  | _ :: w, l, r, ⟨.inr p,h⟩ => onRight p (partition w l (erase r p) h)

def combine : (w : List α) → (l r : Shape) →
    Parts A l r w → Context A (.prod l r) w.length
  | [], _, _, z => z.2
  | _ :: w, l, r, ⟨(false,c),x,y⟩ =>
    ⟨.inl x.1,combine w (erase l x.1) r ⟨c,x.2,y⟩⟩
  | _ :: w, l, r, ⟨(true,c),x,y⟩ =>
    ⟨.inr y.1,combine w l (erase r y.1) ⟨c,x,y.2⟩⟩

def leibniz (A : Type) (w : List α) (l r : Shape) :
    Context A (.prod l r) w.length ≃ Parts A l r w where
  toFun := partition w l r
  invFun := combine w l r
  left_inv := by
    induction w generalizing l r with
    | nil => intro; rfl
    | cons a w ih =>
      rintro ⟨p,h⟩
      cases p with
      | inl p =>
        exact congrArg (fun z => (⟨.inl p,z⟩ : Context A (.prod l r) (w.length+1)))
          (ih (erase l p) r h)
      | inr p =>
        exact congrArg (fun z => (⟨.inr p,z⟩ : Context A (.prod l r) (w.length+1)))
          (ih l (erase r p) h)
  right_inv := by
    induction w generalizing l r with
    | nil => rintro ⟨c,x⟩; cases c; rfl
    | cons a w ih =>
      rintro ⟨⟨b,c⟩,x,y⟩
      cases b with
      | false => exact congrArg (onLeft (a := a) (l := l) x.1) (ih (erase l x.1) r ⟨c,x.2,y⟩)
      | true => exact congrArg (onRight (a := a) (r := r) y.1) (ih l (erase r y.1) ⟨c,x,y.2⟩)

/-- The data at each mark move with its color. Equal inputs need no equality test. -/
theorem fill_combine (w : List A) (l r : Shape) (z : Parts A l r w) :
    fill (.prod l r) w.length (combine w l r z) w.get =
      (fill l _ z.2.1 (subword false w z.1).get,
       fill r _ z.2.2 (subword true w z.1).get) := by
  induction w generalizing l r with
  | nil => rfl
  | cons a w ih =>
    rcases z with ⟨⟨b,c⟩,x,y⟩
    cases b with
    | false =>
      exact congrArg (fun z : (Shape.prod (erase l x.1) r).Data A => (put l x.1 a z.1,z.2))
        (ih (erase l x.1) r ⟨c,x.2,y⟩)
    | true =>
      exact congrArg (fun z : (Shape.prod l (erase r y.1)).Data A => (z.1,put r y.1 a z.2))
        (ih l (erase r y.1) ⟨c,x,y.2⟩)

theorem fill_partition (w : List A) (l r : Shape) (h : Context A (.prod l r) w.length) :
    let z := partition w l r h
    fill (.prod l r) w.length h w.get =
      (fill l _ z.2.1 (subword false w z.1).get,
       fill r _ z.2.2 (subword true w z.1).get) := by
  have e := fill_combine w l r (partition w l r h)
  rw [show combine w l r (partition w l r h) = h from (leibniz A w l r).left_inv h] at e
  exact e

private theorem side_keep (l r : Shape) (p : Pos (.prod l r)) :
    (Sum.isRight : Pos l ⊕ Pos r → Bool) ∘ keep (.prod l r) p =
      match p with
      | .inl q => (Sum.isRight : Pos (erase l q) ⊕ Pos r → Bool)
      | .inr q => (Sum.isRight : Pos l ⊕ Pos (erase r q) → Bool) := by
  cases p <;> funext q <;> cases q <;> rfl

/-- Each position in the shuffle records the original side of that mark. -/
theorem partition_positions (w : List α) (l r : Shape) (h : Context A (.prod l r) w.length) :
    (addresses _ _ (marks _ _ h)).map (Sum.isRight : Pos l ⊕ Pos r → Bool) =
      List.ofFn (positionEquiv w (partition w l r h).1) := by
  induction w generalizing l r with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨p,h⟩ := h
    simp only [List.length_cons, marks, addresses, List.map_cons, List.map_map, side_keep, List.ofFn_succ]
    cases p with
    | inl p => exact congrArg (false :: ·) (ih (erase l p) r h)
    | inr p => exact congrArg (true :: ·) (ih l (erase r p) h)

end Applications.Parallel.Holes
