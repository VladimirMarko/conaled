import SquareKit.Internal.Cubical.SmoothDatumSyntax
import SquareKit.Internal.Cubical.SmoothCompositeChange

/-! Evaluate open paths with specified primitive lines. Each composition
retains its filling square. Different fillings need not coincide. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.Datum
open CategoryTheory Limits IndexedTree Box PathStart
universe u v
variable {P W M : Ordinary.{u}} {p : M ⟶ W} {w : P ⟶ W}
    {I J : Variables.{v}} {i j : Node} {L : Line P M}

structure Segment (p : M ⟶ W) (w : P ⟶ W) (x y : P ⟶ M) (L : Line P M) : Prop where
  above : L.Above p (Line.const w)
  start : L.atEnd false = x
  finish : L.atEnd true = y

structure Data (p : M ⟶ W) (w : P ⟶ W) where
  node : Node → (P ⟶ M)
  mapped : Line P M
  transport : Line P M
  beta : Segment p w (node (.encode .boxPath)) (node (.encode .refl)) mapped
  computation : Segment p w (node (.encode .refl)) (node .boxRefl) transport

theorem Data.over (A : Data p w) (i : Node) : A.node i ≫ p = w := by
  match i with
  | .encode .boxPath => rw [← A.beta.start]; exact Line.Above.atEnd A.beta.above false
  | .encode .refl => rw [← A.beta.finish]; exact Line.Above.atEnd A.beta.above true
  | .boxRefl => rw [← A.computation.finish]; exact Line.Above.atEnd A.computation.above true

structure Maps (I : Variables.{v}) (P M : Ordinary.{u}) where
  value : ∀ {i j : Node}, I i j → Line P M
def Valid (A : Data p w) (r : Maps I P M) :=
  ∀ {i j : Node} (x : I i j), Segment p w (A.node i) (A.node j) (r.value x)

inductive Reads (A : Data p w) (r : Maps I P M) :
    {i j : Node} → Expr I i j → Line P M → Type (max u v) where
  | var {i j : Node} (x : I i j) : Reads A r (.var x) (r.value x)
  | refl (i : Node) : Reads A r (.refl i) (Line.const (A.node i))
  | mapBeta : Reads A r .mapBeta A.mapped
  | encodeRefl : Reads A r .encodeRefl A.transport
  | symm {i j : Node} {e : Expr I i j} {L : Line P M} (a : Reads A r e L) : Reads A r (.symm e) L.reverse
  | comp {i j k : Node} {e : Expr I i j} {f : Expr I j k} {L R : Line P M}
      (a : Reads A r e L) (b : Reads A r f R) (C : PathComposite p w L R) :
      Reads A r (.comp e f) C.path

variable {A : Data p w} {r : Maps I P M} (o : Valid A r) {e : Expr I i j}

include o in
theorem Reads.typed (a : Reads A r e L) : Segment p w (A.node i) (A.node j) L := by
  induction a with
  | var x => exact o x
  | refl i =>
    refine ⟨?_, rfl, rfl⟩
    intro X Y t k
    exact congrArg (fun g => atLabel g t) (A.over i)
  | mapBeta => exact A.beta
  | encodeRefl => exact A.computation
  | @symm _ _ _ H _ h =>
    exact ⟨fun t k => h.above t (Chain.reverse k),
      (H.reverse_atEnd false).trans h.finish, (H.reverse_atEnd true).trans h.start⟩
  | comp _ _ C a b =>
    exact ⟨C.above, C.start.trans a.start, C.finish.trans b.finish⟩

include o in
theorem evaluate {F : Composition p} (h : F.Lawful) (e : Expr I i j) :
    ∃ L, Nonempty (Reads A r e L) := by
  induction e with
  | var x => exact ⟨_, ⟨.var x⟩⟩
  | refl i => exact ⟨_, ⟨.refl i⟩⟩
  | mapBeta => exact ⟨_, ⟨.mapBeta⟩⟩
  | encodeRefl => exact ⟨_, ⟨.encodeRefl⟩⟩
  | symm _ a =>
    obtain ⟨_, ⟨b⟩⟩ := a
    exact ⟨_, ⟨.symm b⟩⟩
  | comp _ _ a b =>
    obtain ⟨_, ⟨s⟩⟩ := a
    obtain ⟨_, ⟨t⟩⟩ := b
    obtain ⟨C⟩ := compose_lines h (s.typed o).above (t.typed o).above
      ((s.typed o).finish.trans (t.typed o).start.symm)
    exact ⟨_, ⟨.comp s t C⟩⟩

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.Datum
