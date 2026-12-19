import SquareKit.Internal.Cubical.SmoothDatumEvaluation

/-! Substituting expressions retains the selected composition squares.
Restriction acts on every such square by the cylinder map. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.Datum
open CategoryTheory Limits IndexedTree Box PathStart
universe u v
variable {P Q W M : Ordinary.{u}} {p : M ⟶ W} {w : P ⟶ W}
    {I J : Variables.{v}} {i j : Node} {L : Line P M}
    {A : Data p w} {r : Maps I P M} {s : Maps J P M} {e : Expr I i j}
    (f : Assignment I J)

def Reads.subst (a : Reads A r e L)
    (h : ∀ {i j} (x : I i j), Reads A s (f x) (r.value x)) :
    Reads A s (e.subst f) L := by
  induction a with
  | var x => exact h x
  | refl i => exact .refl i
  | mapBeta => exact .mapBeta
  | encodeRefl => exact .encodeRefl
  | symm _ b => exact .symm b
  | comp _ _ C b c => exact .comp b c C

theorem assignment {F : Composition p} (h : F.Lawful) (o : Valid A s) :
    ∃ r : Maps I P M, Valid A r ∧ Nonempty (∀ {i j} (x : I i j), Reads A s (f x) (r.value x)) := by
  have d (i j : Node) (x : I i j) : Nonempty (Σ L, Reads A s (f x) L) := by
    obtain ⟨L, ⟨t⟩⟩ := evaluate o h (f x)
    exact ⟨L, t⟩
  let v (i j : Node) (x : I i j) := Classical.choice (d i j x)
  exact ⟨⟨fun x => (v _ _ x).1⟩, fun x => (v _ _ x).2.typed o, ⟨fun x => (v _ _ x).2⟩⟩

variable (g : Q ⟶ P)

theorem Segment.pre {x y : P ⟶ M} (t : Segment p w x y L) :
    Segment p (g ≫ w) (g ≫ x) (g ≫ y) (L.reindex g) :=
  ⟨fun z k => t.above (atLabel g z) k, congrArg (g ≫ ·) t.start, congrArg (g ≫ ·) t.finish⟩

def Data.pre (A : Data p w) : Data p (g ≫ w) :=
  ⟨fun i => g ≫ A.node i, A.mapped.reindex g, A.transport.reindex g,
    A.beta.pre g, A.computation.pre g⟩

def Maps.pre (r : Maps I P M) : Maps I Q M := ⟨fun x => (r.value x).reindex g⟩

theorem Valid.pre (o : Valid A r) : Valid (A.pre g) (r.pre g) := fun x => (o x).pre g

def Reads.pre (a : Reads A r e L) : Reads (A.pre g) (r.pre g) e (L.reindex g) := by
  induction a with
  | var x => exact .var x
  | refl i => exact .refl i
  | mapBeta => exact .mapBeta
  | encodeRefl => exact .encodeRefl
  | symm _ b => exact .symm b
  | comp _ _ C b c => exact .comp b c (C.reindex g)

theorem Reads.pre_subst (a : Reads A r e L)
    (h : ∀ {i j} (x : I i j), Reads A s (f x) (r.value x)) :
    (a.subst f h).pre g = (a.pre g).subst f (fun x => (h x).pre g) := by
  induction a with
  | symm _ b => exact congrArg Reads.symm b
  | comp _ _ C b c => exact congrArg₂ (fun x y => Reads.comp x y (C.reindex g)) b c
  | _ => rfl

theorem Reads.pre_paste {T : Ordinary.{u}} (l : T ⟶ Q) (a : Reads A r e L) :
    (a.pre g).pre l = a.pre (l ≫ g) := by
  induction a with
  | symm _ b => exact congrArg Reads.symm b
  | comp _ _ C b c => exact congrArg₂ (fun x y => Reads.comp x y (C.reindex (l ≫ g))) b c
  | _ => rfl

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.Datum
