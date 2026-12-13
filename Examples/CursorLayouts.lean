import Examples.NamedCursor

/-! Compare the direct queue update with two compiled layouts.
The ordinal is observable even at equal-valued occurrences. -/
namespace Examples.NamedCursor
open CategoricalCompiler Sequences.AbstractFIFO Sequences.AbstractFIFO.CursorExtension
open Sequences.Symmetric SemanticTypeExtension

def direct (cs : List (Command Nat)) (l : Layout) (d : Semantic) : Runtime :=
  run (ops (symmetric Nat) size) cs (turn (symmetric Nat) size (load l d))

def expected (cs : List (Command Nat)) (d : Semantic) : Semantic :=
  run (ops (lists Nat) List.length) cs (turn (lists Nat) List.length d)

theorem direct_related (cs : List (Command Nat)) (l : Layout) (d : Semantic) :
    Related (representation Nat).Rel (direct cs l d) (expected cs d) :=
  direct_run _ (symmetric_correct Nat) admissible cs
    (turn_related _ (symmetric_correct Nat) admissible (load_related l d))

theorem reference_word (cs : List (Command Nat)) (d : Semantic) :
    reference (Extension.program cs) d = expected cs d := by
  unfold reference Extension.program eval
  rw [SquareKit.STLCSignature.eval_map]
  exact Syntax.eval_plug (ops (lists Nat) List.length) cs (.var .here) _

theorem matches_direct (cs : List (Command Nat)) (l : Layout) (d : Semantic) :
    observe (compiled (Extension.program cs) l d) = observe (direct cs l d) := by
  rw [agrees, reference_word]
  have h := direct_related cs l d
  exact Prod.ext h.1.2.symm h.2.symm

theorem transport (t : Program Nat) (l : Layout) (d : Semantic) :
    Fin.cast (congrArg (fun n => n+1) (admissible _ _
      (execute_related _ (symmetric_correct Nat) admissible t (load_related l d)).1))
      (compiled t l d).position = (reference t d).position :=
  execute_selected _ (symmetric_correct Nat) admissible t (load_related l d)

def sample : Semantic := ⟨[3,7,8,7], ⟨2, by decide⟩⟩
def atEnd : Semantic := ⟨[3,7,8,7], ⟨4, by decide⟩⟩
def rotation : Program Nat := Extension.program []

theorem keep_position (l : Layout) (d : Semantic) :
    (compiled rotation l d).position.val = d.position.val :=
  rotate_preserves _ (symmetric_correct Nat) admissible (load_related l d)

example : (load .front sample).value = ([3,7,8],[7]) ∧
    (load .back sample).value = ([3],[7,8,7]) := ⟨rfl,rfl⟩

example : parse ["input","q","3,7,8,7","at","2","let","r","rotate","q","return","r"] =
    .ok (sample, rotation) := rfl

theorem rotated (l : Layout) :
    observe (compiled rotation l sample) = ([7,8,7,3],2) :=
  (agrees _ _ _).trans rfl

def focus (c : Runtime) : Option Nat := (fromSL c.value)[c.position.val]?

theorem reject_reset (l : Layout) :
    let c := compiled rotation l sample
    focus c = some 7 ∧ focus (reset c) = some 7 ∧
    ¬ Related (representation Nat).Rel (reset c) (reference rotation sample) := by
  intro c
  refine ⟨?_, ?_, fun h => (by decide : (0 : Nat) ≠ 2) h.2⟩
  · change ((observe c).1)[(observe c).2]? = _
    rw [show observe c = _ from rotated l]
    rfl
  · change ((observe c).1)[0]? = _
    rw [show observe c = _ from rotated l]
    rfl

/-- Decomposing rotation at the cursor level clips the end during deletion. -/
example (l : Layout) :
    observe (compiled rotation l atEnd) = ([7,8,7,3],4) ∧
    view (Extension.rotate (ops (lists Nat) List.length) atEnd) = ([7,8,7,3],3) :=
  ⟨(agrees _ _ _).trans rfl, rfl⟩

end Examples.NamedCursor
