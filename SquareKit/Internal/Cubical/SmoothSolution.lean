import SquareKit.Internal.Cubical.SmoothApplyNested
import SquareKit.Internal.Cubical.SmoothDiagonalRule
import SquareKit.Internal.Cubical.SmoothExchangeSource

/-! Close the section and its own vertical computation over the two argument lists. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Solution
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf SectionSpace
universe u
variable {A X : Context.{u}} {x : A ⟶ X} {U M : Ordinary.{u}}
    {P : δ X ⟶ U} {d : M ⟶ U} {z : δ A ⟶ M}
    (S : Solution x P d z)

def sectionTerm : Sections (pullback.snd d P) :=
  ⟨pullback.lift S.value (𝟙 _) (S.over.trans (Category.id_comp _).symm), pullback.lift_snd _ _ _⟩

def ends (b : Bool) := if b then z else delta x ≫ S.value

include S in
theorem along : Vertical.Along d (delta x ≫ P) S.ends := by
  constructor
  intro b
  cases b
  · exact (Category.assoc _ _ _).trans (congrArg (delta x ≫ ·) S.over)
  · exact (congrArg (· ≫ d) S.finish.symm).trans (Line.Above.atEnd S.vertical true)

include S in
theorem computation :
    ∃ w : Sections S.along.display, S.along.line w.val = S.beta := by
  have v : ∃ w, w ≫ S.along.display = 𝟙 _ ∧ S.along.line w = S.beta := by
    apply Vertical.Along.line_exists
    · rw [Category.id_comp]
      exact S.vertical
    · intro b
      rw [Category.id_comp]
      cases b
      · exact S.start
      · exact S.finish
  obtain ⟨w, h, e⟩ := v
  exact ⟨⟨w, h⟩, e⟩

end SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Solution

namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Solution
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf SectionSpace
universe u
variable {K L N A B X : Context.{u}} {x : A ⟶ X} {U M : Ordinary.{u}}
    {P : δ X ⟶ U} {d : M ⟶ U} {z : δ A ⟶ M}
    (S : Solution x P d z)
    (types : δ K ⟶ unitContext) (motives : L ⟶ K) (data : N ⟶ L)
    (first : A ⟶ N) (second : B ⟶ A) (path : X ⟶ B)

def induction :=
  curryThree types (delta motives) (delta data) _
    (curryThree (delta first) (delta second) (delta path) _ S.sectionTerm)

def reflection :=
  curryThree types (delta motives) (delta data) _
    (currySection (delta first) _ S.computation.choose)

def run {T : Ordinary.{u}} (s : T ⟶ δ X) : T ⟶ M :=
  applySix types (delta motives) (delta data) (delta first) (delta second) (delta path)
    (pullback.snd d P) (S.induction types motives data first second path) s ≫ pullback.fst d P

def runBeta {T : Ordinary.{u}} (s : T ⟶ δ A) : Line T M :=
  S.along.line (applyFour types (delta motives) (delta data) (delta first) S.along.display
    (S.reflection types motives data first) s)

theorem value_at {T : Ordinary.{u}} (s : T ⟶ δ X) :
    S.run types motives data first second path s = s ≫ S.value := by
  unfold run induction
  rw [applySix_curry, Category.assoc, sectionTerm, pullback.lift_fst]

theorem beta_at {T : Ordinary.{u}} (s : T ⟶ δ A) :
    S.runBeta types motives data first s = S.beta.reindex s := by
  unfold runBeta reflection
  rw [applyFour_curry, Vertical.Along.line_pre, S.computation.choose_spec]

variable {types motives data first second path}
    {FT : Composition types} {FP : Composition (delta motives)} {FD : Composition (delta data)}
    {FX : Composition (delta first)} {FY : Composition (delta second)} {FZ : Composition (delta path)}
    (ht : FT.Lawful) (hp : FP.Lawful) (hd : FD.Lawful)
    (hx : FX.Lawful) (hy : FY.Lawful) (hz : FZ.Lawful)
    (Q : LocalOperations d)

def inductionOps (P : δ X ⟶ U) (Q : LocalOperations d)
    (ht : FT.Lawful) (hp : FP.Lawful) (hd : FD.Lawful)
    (hx : FX.Lawful) (hy : FY.Lawful) (hz : FZ.Lawful) :
    LocalOperations (telescope types (delta motives) (delta data)
      (telescope (delta first) (delta second) (delta path) (pullback.snd d P))) :=
  Flat.Pair.telescopeOps ht hp hd
    (Flat.Pair.telescopeOps hx hy hz (Q.pull (IsPullback.of_hasPullback d P)))

def reflectionOps (Q : LocalOperations d)
    (ht : FT.Lawful) (hp : FP.Lawful) (hd : FD.Lawful) (hx : FX.Lawful) :
    LocalOperations (telescope types (delta motives) (delta data)
      (productMap (delta first) S.along.display)) :=
  Flat.Pair.telescopeOps ht hp hd ((Q.paths S.along).product (𝟙 _) hx)

universe v
theorem value_small (P : δ X ⟶ U) (s : SmallFibers.{u,v} d)
    (a : SmallFibers.{u,v} (delta first)) (b : SmallFibers.{u,v} (delta second))
    (c : SmallFibers.{u,v} (delta path)) :
    SmallFibers.{u,v} (telescope (delta first) (delta second) (delta path) (pullback.snd d P)) :=
  SectionSpace.small_fibers _ a (SectionSpace.small_fibers _ b
    (SectionSpace.small_fibers _ c (SmallFibers.pull s (IsPullback.of_hasPullback d P))))

theorem beta_small (s : SmallFibers.{u,v} d) (a : SmallFibers.{u,v} (delta first)) :
    SmallFibers.{u,v} (productMap (delta first) S.along.display) :=
  SectionSpace.small_fibers _ a (Vertical.small_fibers
    (SmallFibers.pull s (IsPullback.of_hasPullback d (delta x ≫ P))))

end SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Solution
