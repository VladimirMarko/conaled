import SquareKit.Internal.Cubical.SmoothPathSections
import SquareKit.Internal.Cubical.SmoothConstructorCode
import SquareKit.Internal.Cubical.SmoothContractionSpace

/-! The path code has two endpoints over the same input code. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Mixed Mixed.Decoding
universe u v
namespace Vertical.Along
variable {A W D B V : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ V}
    {w : D ⟶ W} {a : Bool → (D ⟶ A)} (e : Along p w a)
    {m : A ⟶ B} {n : W ⟶ V} (h : IsPullback m p q n)

def endpoints (e : Along p w a) (h : IsPullback m p q n) :=
  pullback.lift (a false ≫ m) (a true ≫ m) (show (a false ≫ m) ≫ q = (a true ≫ m) ≫ q by
    rw [Category.assoc, Category.assoc, h.w, ← Category.assoc, e.over, ← Category.assoc (a true), e.over])

theorem classify :
    ∃ f : e.total ⟶ (ContractionSpace.family q).total,
      IsPullback f e.display (ContractionSpace.family q).display (endpoints e h) ∧
      (ContractionSpace.family q).line f = (e.line (𝟙 _)).post m :=
  e.change (ContractionSpace.family q) h (i := endpoints e h) (by
    intro j
    cases j
    · exact (pullback.lift_fst _ _ _).symm
    · exact (pullback.lift_snd _ _ _).symm)
end Vertical.Along

namespace ConstructorSpace
open ContractionSpace

def filledPath := classifyFilled ((family decoderMap.{u}).small (universal_small underlying))
  ((family decoderMap).lawful composition_lawful)

def localPath := classifyLocal ((family localMap.{u}).small local_bound) (decoderOps.paths (family localMap))

variable {A W : Ordinary.{u+1}} {p : A ⟶ W} {a : Bool → (W ⟶ A)}
    (ha : ∀ j, a j ≫ p = 𝟙 _) (P : LocalOperations p) (c : LocalCode P decoderOps)

theorem specialize :
    let e : Vertical.Along p (𝟙 W) a := ⟨ha⟩
    let w := e.endpoints c.square
    ∃ (j : Vertical.paths p a ⟶ (family localMap).total)
      (Q : LocalOperations (Vertical.proj p a)) (d : LocalCode Q decoderOps),
      IsPullback j (Vertical.proj p a) (family localMap).display w ∧
      (family localMap).line j = (Vertical.eval (𝟙 _)).post c.map ∧
      d.code = w ≫ localPath.code ∧ d.map = j ≫ localPath.map := by
  intro e w
  obtain ⟨f, s, x⟩ := e.sections
  obtain ⟨g, k, y⟩ := e.classify c.square
  have l := s.paste_horiz k
  rw [Category.id_comp] at l
  refine ⟨f ≫ g, _, localPath.pre l, l, ?_, rfl, rfl⟩
  rw [Vertical.Along.line_pre, y]
  exact congrArg (fun L => Line.post L c.map) x
end ConstructorSpace
end SquareKit.Cubical.SmoothModes
