import SquareKit.Internal.Cubical.SmoothPatchComposition

/-! A lifted datum over a canonical one gives descent data for the
motive itself. Evaluate these data along the prescribed inverse line. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u
variable {I J : Cubeᵒᵖ} {X Y : Siteᵒᵖ} {M W A P : Ordinary.{u}} {p : M ⟶ W} {q : A ⟶ M}
namespace PatchInput

theorem over_of_unit (x : PatchInput p X I) (a : Covered M X I) (e : x = Covered.unit p a) :
    ∀ {J : Cubeᵒᵖ} (k : I ⟶ J) {Y Z : Siteᵒᵖ} (f : X ⟶ Y) (hf : x.sieve f.unop)
      (c : Chain J Y Z) (hc), x.data.get k f hf c hc = move a.val (f ≫ c.path) k := by
  subst x
  intros
  rfl

def rebase (x : PatchInput (q ≫ p) X I) (a : Covered M X I)
    (e : atLabel (induced p q) x = Covered.unit p a) : PatchInput q X I where
  sieve := x.sieve
  covers := x.covers
  base := a.val
  data := x.data
  over := over_of_unit _ _ e

theorem rebase_move {x : PatchInput (q ≫ p) X I} {a : Covered M X I}
    (e : atLabel (induced p q) x = Covered.unit p a) (f : X ⟶ Y) (k : I ⟶ J)
    {y : PatchInput (q ≫ p) Y J} {b : Covered M Y J}
    (d : atLabel (induced p q) y = Covered.unit p b)
    (h : move (W := all (q ≫ p)) x f k = y) (g : move a.val f k = b.val) :
    move (W := all q) (rebase x a e) f k = rebase y b d := by
  rw [move_eq]
  have t := (move_eq x f k).symm.trans h
  clear h
  subst y
  refine ext rfl g ?_
  intros
  rfl

variable (H : Patching (Projection.ofMap q))

def eval (x : PatchInput (q ≫ p) X I) (a : Covered M X I)
    (e : atLabel (induced p q) x = Covered.unit p a) : Value A X I :=
  atLabel (apply H) (rebase x a e)

theorem eval_over (x : PatchInput (q ≫ p) X I) (a : Covered M X I)
    (e : atLabel (induced p q) x = Covered.unit p a) :
    atLabel q (eval H x a e) = a.val := H.patch_over _ _ _ _

theorem eval_eq {x y : PatchInput (q ≫ p) X I} {a b : Covered M X I}
    (e : atLabel (induced p q) x = Covered.unit p a)
    (d : atLabel (induced p q) y = Covered.unit p b)
    (h : x = y) (g : a.val = b.val) : eval H x a e = eval H y b d := by
  subst y
  apply congrArg (atLabel (apply H))
  refine ext rfl g ?_
  intros
  rfl

theorem eval_move {x : PatchInput (q ≫ p) X I} {a : Covered M X I}
    (e : atLabel (induced p q) x = Covered.unit p a) (f : X ⟶ Y) (k : I ⟶ J)
    {y : PatchInput (q ≫ p) Y J} {b : Covered M Y J}
    (d : atLabel (induced p q) y = Covered.unit p b)
    (h : move (W := all (q ≫ p)) x f k = y) (g : move a.val f k = b.val) :
    move (eval H x a e) f k = eval H y b d :=
  (label_move (apply H) _ f k).symm.trans (congrArg (atLabel (apply H)) (rebase_move e f k d h g))

variable (R : Patching (Projection.ofMap p))

def target (x : PatchInput (q ≫ p) X I) : Covered M X I :=
  patched R (atLabel (induced p q) x)

/-- The new input projects to the canonical datum of the base patch. -/
abbrev IntoUnit (R : Patching (Projection.ofMap p)) (b : all (q ≫ p) ⟶ all (q ≫ p)) :=
  b ≫ induced p q = induced p q ≫ (adjustment R).second.atEnd true

variable {b : all (q ≫ p) ⟶ all (q ≫ p)}

theorem target_eq (hb : IntoUnit R b) (x : PatchInput (q ≫ p) X I) :
    atLabel (induced p q) (atLabel b x) = Covered.unit p (target R x) :=
  (congrArg (fun z => atLabel z x) hb).trans (adjustment_end _ _)

def totalPatch (hb : IntoUnit R b) : all (q ≫ p) ⟶ A :=
  transformation (P := all (q ≫ p)) (W := A) (fun x => eval H _ _ (target_eq R hb x))
    (fun x f k => eval_move H _ f k _ (label_move b _ _ _).symm
      (label_move (induced p q ≫ apply R) x f k).symm)

variable {K : Line (Covered.all A) (all (q ≫ p))}
abbrev AboveUnit (R : Patching (Projection.ofMap p)) (K : Line (Covered.all A) (all (q ≫ p))) :=
  K.Above (induced p q) ((inverse R).reindex (Covered.postMap q ≫ Covered.unitMap p))

def alongInverse (R : Patching (Projection.ofMap p)) (q : A ⟶ M)
    (x : Covered A X I) (s : Chain.Weight I) : Covered M X I :=
  ⟨_,x.covers,(Covered.inverseLine q R).val x s⟩

theorem alongInverse_eq (hK : AboveUnit R K) (x : Covered A X I) (s : Chain.Weight I) :
    atLabel (induced p q) (K.val x s) = Covered.unit p (alongInverse R q x s) :=
  (hK x s).trans (mapInverse_unit R (Covered.post q x) s)

def totalLine (hK : AboveUnit R K) : Line (Covered.all A) A where
  val x s := eval H _ _ (alongInverse_eq R hK x s)
  natural x s f k := eval_move H _ f k _ (K.natural x s f k) ((Covered.inverseLine q R).natural x s f k)

theorem totalLine_over (hK : AboveUnit R K) :
    (totalLine H R hK).Above q (Covered.inverseLine q R) :=
  fun x s => eval_over H _ _ (alongInverse_eq R hK x s)

theorem totalLine_zero (hb : IntoUnit R b) (hK : AboveUnit R K)
    (e : K.atEnd false = Covered.unitMap (q ≫ p) ≫ b) :
    (totalLine H R hK).atEnd false = Covered.unitMap (q ≫ p) ≫ totalPatch H R hb := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  refine eval_eq H (alongInverse_eq R hK x (Cube.endpoint _ false))
    (target_eq R hb (Covered.unit (q ≫ p) x)) (congrArg (fun z => atLabel z x) e) ?_
  refine (R.zero x.sieve x.covers (atLabel q x.val)).trans ?_
  exact congrArg (fun z => atLabel (apply R) (atLabel z x)) (Covered.unitMap_induced p q).symm

theorem totalLine_one (hK : AboveUnit R K) (e : K.atEnd true = Covered.unitMap (q ≫ p)) :
    (totalLine H R hK).atEnd true = (Covered.inverseLine (𝟙 A) H).atEnd false := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  have d := congrArg (fun z => atLabel z x) (Covered.unitMap_induced p q)
  refine Eq.trans ?_ (H.zero x.sieve x.covers x.val).symm
  exact eval_eq H (alongInverse_eq R hK x (Cube.endpoint _ true))
    (x := K.val x (Cube.endpoint _ true)) (y := Covered.unit (q ≫ p) x) (b := Covered.post q x)
    d (congrArg (fun z => atLabel z x) e) (R.one _ _ _)

end PatchInput
end SquareKit.Cubical.SmoothModes
