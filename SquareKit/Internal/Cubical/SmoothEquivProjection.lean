import SquareKit.Internal.Cubical.SmoothLineTransport

/-! A proof over a specified map is a section of the isEquiv display
over the transpose of that map. Compare this judgment with evaluation
of an internal equivalence on the same domain and range squares. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.EquivalenceSpace
open CategoryTheory Limits IndexedTree FunctionGraph
universe u
variable {W T A V X Y : Ordinary.{u}} {t : T ⟶ W} {a : A ⟶ W}
    {r : X ⟶ V} {b : Y ⟶ V} {i : V ⟶ W} {j : X ⟶ T} {k : Y ⟶ A}
    (l : IsPullback j r t i) (m : IsPullback k b a i)
    {g : X ⟶ Y} (o : g ≫ b = r)

include l m o in
theorem transpose_exists :
    ∃ (d : V ⟶ functions t a) (w : d ≫ base t a = i),
      SectionSpace.atSquare l.flip (i := t) (q := a) d w = g ≫ k :=
  SectionSpace.atSquare_exists l.flip (i := t) (q := a) (g ≫ k)
    (by rw [Category.assoc, m.w, ← Category.assoc, o, l.w])

def transpose := (transpose_exists l m o).choose

theorem transpose_over : transpose l m o ≫ base t a = i :=
  (transpose_exists l m o).choose_spec.choose

theorem transpose_eval : SectionSpace.atSquare l.flip (i := t) (q := a) _
    (transpose_over l m o) = g ≫ k :=
  (transpose_exists l m o).choose_spec.choose_spec

abbrev ProofAt := {z : V ⟶ total t a // z ≫ forget t a = transpose l m o}

variable {z : V ⟶ total t a}

include l in
theorem Represents.function_eq (u : Represents t a i z r b g j k)
    {d : V ⟶ functions t a} (w : d ≫ base t a = i)
    (e : SectionSpace.atSquare l.flip (i := t) (q := a) d w = g ≫ k) :
    z ≫ forget t a = d := by
  have p : (z ≫ forget t a) ≫ base t a = i := (Category.assoc _ _ _).trans u.2.1
  exact SectionSpace.atSquare_ext l.flip (i := t) (q := a) p w
    ((LineTransport.eval_eq l u p).trans e.symm)

include l in
theorem Represents.same_function {z' : V ⟶ total t a} {f : X ⟶ Y}
    (u : Represents t a i z r b g j k) (v : Represents t a i z' r b f j k) (e : g = f) :
    z ≫ forget t a = z' ≫ forget t a := by
  subst f
  have w : (z' ≫ forget t a) ≫ base t a = i := (Category.assoc _ _ _).trans v.2.1
  exact u.function_eq l w (LineTransport.eval_eq l v w)

def Represents.snd (u : Represents t a i z r b g j k) : ProofAt l m u.1 :=
  ⟨z, u.function_eq l (transpose_over l m u.1) (transpose_eval l m u.1)⟩

theorem ProofAt.represents (p : ProofAt l m o) :
    Represents t a i p.val r b g j k := by
  have w : p.val ≫ display t a = i :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ base t a) p.property).trans (transpose_over l m o))
  obtain ⟨f, u, _⟩ := LineTransport.read l m p.val w
  have e : f ≫ k = g ≫ k := by
    have h : (p.val ≫ forget t a) ≫ base t a = i := (Category.assoc _ _ _).trans w
    have v := LineTransport.eval_eq l u h
    simp only [p.property] at v
    exact v.symm.trans (transpose_eval l m o)
  have eq := m.hom_ext e (u.1.trans o.symm)
  exact eq ▸ u

variable {D N P : Ordinary.{u}} {r' : D ⟶ P} {b' : N ⟶ P} {g' : D ⟶ N}
    {σ : P ⟶ V} {x : D ⟶ X} {y : N ⟶ Y}
    (l' : IsPullback x r' r σ) (m' : IsPullback y b' b σ)
    (o' : g' ≫ b' = r') (w : g' ≫ y = x ≫ g)

include w in
theorem transpose_pre :
    transpose (l'.paste_horiz l) (m'.paste_horiz m) o' = σ ≫ transpose l m o := by
  have e := SectionSpace.atSquare_pre l.flip (l'.paste_horiz l).flip σ x rfl l'.w rfl
    (i := t) (q := a) _ (transpose_over l m o)
  apply SectionSpace.atSquare_ext (l'.paste_horiz l).flip (i := t) (q := a)
    (transpose_over _ _ o') ((Category.assoc _ _ _).trans (congrArg (σ ≫ ·) (transpose_over l m o)))
  rw [transpose_eval, e, transpose_eval, ← Category.assoc, w, Category.assoc]

def ProofAt.pre (w : g' ≫ y = x ≫ g) (p : ProofAt l m o) :
    ProofAt (l'.paste_horiz l) (m'.paste_horiz m) o' :=
  ⟨σ ≫ p.val, by rw [Category.assoc, p.property, transpose_pre l m o l' m' o' w]⟩

end SquareKit.Cubical.SmoothModes.EquivalenceSpace
