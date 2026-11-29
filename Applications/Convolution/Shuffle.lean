import Applications.Convolution.Decomposition

/-!
# Position-sensitive shuffle

A colouring assigns each output position to a factor. Equal letters at
different positions remain distinct choices. Enumeration and factor extraction
do not require decidable equality on letters.
-/

namespace Convolution.Shuffle

universe u v

variable {α : Type u} {C : Type v}

/-- One colour per position, represented recursively without equality tests on letters. -/
def Coloring (C : Type v) : List α → Type v
  | [] => PUnit
  | _ :: w => C × Coloring C w

instance coloringFintype [Fintype C] : (w : List α) → Fintype (Coloring C w)
  | [] => inferInstanceAs (Fintype PUnit)
  | _ :: w =>
    letI := coloringFintype w
    inferInstanceAs (Fintype (C × Coloring C w))

/-- Read one colour in the original order of the output positions. -/
def subword [DecidableEq C] (c : C) : (w : List α) → Coloring C w → List α
  | [], _ => []
  | a :: w, (b, bs) =>
    if b = c then a :: subword c w bs else subword c w bs

def uniform (c : C) : (w : List α) → Coloring C w
  | [] => PUnit.unit
  | _ :: w => (c, uniform c w)

theorem subword_uniform_self [DecidableEq C] (c : C) (w : List α) :
    subword c w (uniform c w) = w := by
  induction w <;> simp [subword, uniform, *]

theorem subword_uniform_other [DecidableEq C] {c d : C} (h : c ≠ d) (w : List α) :
    subword c w (uniform d w) = [] := by
  induction w <;> simp [subword, uniform, Ne.symm h, *]

def decomposition (α : Type u) : Decomposition (List α) where
  Witness := Coloring Bool
  left := subword false _
  right := subword true _

theorem subword_false_eq_nil (w : List α) (s : Coloring Bool w) :
    subword false w s = [] → s = uniform true w := by
  induction w with
  | nil => cases s; intro _; rfl
  | cons a w ih =>
    rcases s with ⟨b, bs⟩
    cases b
    · simp [subword]
    · intro h
      have hs := ih bs (by simpa [subword] using h)
      change (true, bs) = (true, uniform true w)
      exact congrArg (fun t => (true, t)) hs

theorem subword_true_eq_nil (w : List α) (s : Coloring Bool w) :
    subword true w s = [] → s = uniform false w := by
  induction w with
  | nil => cases s; intro _; rfl
  | cons a w ih =>
    rcases s with ⟨b, bs⟩
    cases b
    · intro h
      have hs := ih bs (by simpa [subword] using h)
      change (false, bs) = (false, uniform false w)
      exact congrArg (fun t => (false, t)) hs
    · simp [subword]

/-- The unique all-right and all-left colourings supply the empty-word units. -/
def units (α : Type u) : (decomposition α).UnitData where
  isUnit w := w = []
  decidable w := match w with
    | [] => isTrue rfl
    | _ :: _ => isFalse (by intro h; cases h)
  left := uniform true
  right := uniform false
  left_isUnit := subword_uniform_other (by decide)
  left_factor := subword_uniform_self true
  left_unique := subword_false_eq_nil
  right_isUnit := subword_uniform_other (by decide)
  right_factor := subword_uniform_self false
  right_unique := subword_true_eq_nil

/-- Ordered colours name factors rather than the values of their letters. -/
inductive Three
  | first | second | third
  deriving DecidableEq

instance : Fintype Three :=
  ⟨{.first, .second, .third}, by intro c; cases c <;> simp⟩

abbrev Left (w : List α) := (decomposition α).LeftIterated w
abbrev Right (w : List α) := (decomposition α).RightIterated w

/-- Flatten a split of the left factor into three ordered colours. -/
def encodeLeft : (w : List α) → Left w → Coloring Three w
  | [], _ => PUnit.unit
  | _ :: w, ⟨(false, bs), (false, cs)⟩ => (.first, encodeLeft w ⟨bs, cs⟩)
  | _ :: w, ⟨(false, bs), (true, cs)⟩ => (.second, encodeLeft w ⟨bs, cs⟩)
  | _ :: w, ⟨(true, bs), cs⟩ => (.third, encodeLeft w ⟨bs, cs⟩)

def decodeLeft : (w : List α) → Coloring Three w → Left w
  | [], _ => ⟨PUnit.unit, PUnit.unit⟩
  | _ :: w, (.first, cs) =>
    let d := decodeLeft w cs
    ⟨(false, d.1), (false, d.2)⟩
  | _ :: w, (.second, cs) =>
    let d := decodeLeft w cs
    ⟨(false, d.1), (true, d.2)⟩
  | _ :: w, (.third, cs) =>
    let d := decodeLeft w cs
    ⟨(true, d.1), d.2⟩

/-- Flatten a split of the right factor into the same three colours. -/
def encodeRight : (w : List α) → Right w → Coloring Three w
  | [], _ => PUnit.unit
  | _ :: w, ⟨(false, bs), cs⟩ => (.first, encodeRight w ⟨bs, cs⟩)
  | _ :: w, ⟨(true, bs), (false, cs)⟩ => (.second, encodeRight w ⟨bs, cs⟩)
  | _ :: w, ⟨(true, bs), (true, cs)⟩ => (.third, encodeRight w ⟨bs, cs⟩)

def decodeRight : (w : List α) → Coloring Three w → Right w
  | [], _ => ⟨PUnit.unit, PUnit.unit⟩
  | _ :: w, (.first, cs) =>
    let d := decodeRight w cs
    ⟨(false, d.1), d.2⟩
  | _ :: w, (.second, cs) =>
    let d := decodeRight w cs
    ⟨(true, d.1), (false, d.2)⟩
  | _ :: w, (.third, cs) =>
    let d := decodeRight w cs
    ⟨(true, d.1), (true, d.2)⟩

theorem decodeLeft_encodeLeft (w : List α) (d : Left w) :
    decodeLeft w (encodeLeft w d) = d := by
  induction w with
  | nil => rcases d with ⟨⟨⟩, ⟨⟩⟩; rfl
  | cons a w ih =>
    rcases d with ⟨⟨b, bs⟩, cs⟩
    cases b
    · rcases cs with ⟨c, cs⟩
      cases c
      · exact congrArg (fun t : Left w =>
          (⟨(false, t.1), (false, t.2)⟩ : Left (a :: w))) (ih ⟨bs, cs⟩)
      · exact congrArg (fun t : Left w =>
          (⟨(false, t.1), (true, t.2)⟩ : Left (a :: w))) (ih ⟨bs, cs⟩)
    · exact congrArg (fun t : Left w =>
        (⟨(true, t.1), t.2⟩ : Left (a :: w))) (ih ⟨bs, cs⟩)

theorem encodeLeft_decodeLeft (w : List α) (cs : Coloring Three w) :
    encodeLeft w (decodeLeft w cs) = cs := by
  induction w with
  | nil => cases cs; rfl
  | cons a w ih =>
    rcases cs with ⟨c, cs⟩
    cases c <;> simp only [decodeLeft, encodeLeft, ih] <;> rfl

theorem decodeRight_encodeRight (w : List α) (d : Right w) :
    decodeRight w (encodeRight w d) = d := by
  induction w with
  | nil => rcases d with ⟨⟨⟩, ⟨⟩⟩; rfl
  | cons a w ih =>
    rcases d with ⟨⟨b, bs⟩, cs⟩
    cases b
    · exact congrArg (fun t : Right w =>
        (⟨(false, t.1), t.2⟩ : Right (a :: w))) (ih ⟨bs, cs⟩)
    · rcases cs with ⟨c, cs⟩
      cases c
      · exact congrArg (fun t : Right w =>
          (⟨(true, t.1), (false, t.2)⟩ : Right (a :: w))) (ih ⟨bs, cs⟩)
      · exact congrArg (fun t : Right w =>
          (⟨(true, t.1), (true, t.2)⟩ : Right (a :: w))) (ih ⟨bs, cs⟩)

theorem encodeRight_decodeRight (w : List α) (cs : Coloring Three w) :
    encodeRight w (decodeRight w cs) = cs := by
  induction w with
  | nil => cases cs; rfl
  | cons a w ih =>
    rcases cs with ⟨c, cs⟩
    cases c <;> simp only [decodeRight, encodeRight, ih] <;> rfl

def leftEquiv (w : List α) : Left w ≃ Coloring Three w where
  toFun := encodeLeft w
  invFun := decodeLeft w
  left_inv := decodeLeft_encodeLeft w
  right_inv := encodeLeft_decodeLeft w

def rightEquiv (w : List α) : Right w ≃ Coloring Three w where
  toFun := encodeRight w
  invFun := decodeRight w
  left_inv := decodeRight_encodeRight w
  right_inv := encodeRight_decodeRight w

def threeFactors (w : List α) (cs : Coloring Three w) : List α × List α × List α :=
  (subword .first w cs, subword .second w cs, subword .third w cs)

theorem leftFactors_encodeLeft (w : List α) (d : Left w) :
    (decomposition α).leftFactors d = threeFactors w (encodeLeft w d) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases d with ⟨⟨b, bs⟩, cs⟩
    cases b
    · rcases cs with ⟨c, cs⟩
      have h := ih ⟨bs, cs⟩
      simp only [Decomposition.leftFactors, decomposition, threeFactors, Prod.mk.injEq] at h
      cases c <;>
        simp [Decomposition.leftFactors, decomposition, threeFactors, encodeLeft, subword,
          h.1, h.2.1, h.2.2]
    · have h := ih ⟨bs, cs⟩
      simp only [Decomposition.leftFactors, decomposition, threeFactors, Prod.mk.injEq] at h
      simp [Decomposition.leftFactors, decomposition, threeFactors, encodeLeft, subword,
        h.1, h.2.1, h.2.2]

theorem rightFactors_encodeRight (w : List α) (d : Right w) :
    (decomposition α).rightFactors d = threeFactors w (encodeRight w d) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases d with ⟨⟨b, bs⟩, cs⟩
    cases b
    · have h := ih ⟨bs, cs⟩
      simp only [Decomposition.rightFactors, decomposition, threeFactors, Prod.mk.injEq] at h
      simp [Decomposition.rightFactors, decomposition, threeFactors, encodeRight, subword,
        h.1, h.2.1, h.2.2]
    · rcases cs with ⟨c, cs⟩
      have h := ih ⟨bs, cs⟩
      simp only [Decomposition.rightFactors, decomposition, threeFactors, Prod.mk.injEq] at h
      cases c <;>
        simp [Decomposition.rightFactors, decomposition, threeFactors, encodeRight, subword,
          h.1, h.2.1, h.2.2]

/-- Reindex both bracketings through ordered three-colour position assignments. -/
def reassociation (α : Type u) : (decomposition α).Reassociation where
  equiv w := (leftEquiv w).trans (rightEquiv w).symm
  factors w d := by
    change (decomposition α).leftFactors d =
      (decomposition α).rightFactors (decodeRight w (encodeLeft w d))
    rw [leftFactors_encodeLeft, rightFactors_encodeRight, encodeRight_decodeRight]

variable {R : Type*} [Semiring R]

abbrev convolution (f g : List α → R) (w : List α) : R :=
  (decomposition α).convolution f g w

abbrev unit : List α → R := (units α).coeff

@[simp] theorem convolution_nil (f g : List α → R) :
    convolution f g [] = f [] * g [] := by
  change (∑ _ : PUnit, f [] * g []) = _
  simp

/-- Assign the head position to the left or right input, keeping its multiplicity. -/
theorem convolution_cons (f g : List α → R) (a : α) (w : List α) :
    convolution f g (a :: w) =
      convolution (fun u => f (a :: u)) g w +
      convolution f (fun v => g (a :: v)) w := by
  change (∑ d : Bool × Coloring Bool w,
    f (subword false (a :: w) d) * g (subword true (a :: w) d)) = _
  simp [Fintype.sum_prod_type, subword, convolution,
    Decomposition.convolution, decomposition, add_comm]
  rfl

theorem convolution_assoc (f g h : List α → R) (w : List α) :
    convolution (convolution f g) h w = convolution f (convolution g h) w :=
  (decomposition α).convolution_assoc (reassociation α) f g h w

theorem unit_left (f : List α → R) (w : List α) :
    convolution unit f w = f w := (units α).unit_left f w

theorem unit_right (f : List α → R) (w : List α) :
    convolution f unit w = f w := (units α).unit_right f w

end Convolution.Shuffle
