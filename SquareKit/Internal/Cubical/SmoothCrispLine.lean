import SquareKit.Internal.Cubical.SmoothCrispGeneric
import SquareKit.Internal.Cubical.SmoothFlatDuplicate

/-! Actual arguments for the generic crisp inducer and its computation. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Presheaf Points StageFilling SectionSpace
universe u
variable {A B C K L : Context.{u}} {D M : Ordinary.{u}}
    {p : A ⟶ K} {r : B ⟶ L} {m : B ⟶ A} {σ : L ⟶ K}
    {i : δ A ⟶ D} {q : M ⟶ D}

theorem read_argument (e : IsPullback m r p σ)
    {n : C ⟶ A} {s : C ⟶ (space (delta p) i q).left.obj here}
    (a : IsPullback n s p (parameter p i q))
    {x : L ⟶ (space (delta p) i q).left.obj here}
    (hx : x ≫ parameter p i q = σ) (u : B ⟶ C) (l : u ≫ s = r ≫ x) (k : u ≫ n = m) :
    delta u ≫ applyAt a (i := i) (q := q) (𝟙 _) (Category.id_comp _) =
      applyAt e x hx := by
  unfold applyAt
  have w := atSquare_pre (constant_square a).flip (constant_square e).flip (delta x)
    (delta u) (congrArg delta hx) (congrArg delta l) (congrArg delta k)
    _ (over (i := i) (q := q) (𝟙 _) (Category.id_comp _))
  refine w.symm.trans (atSquare_congr _ _ _ _ rfl ?_)
  erw [← Category.assoc]

theorem present {T : Context.{u}} {n : C ⟶ A} {s : C ⟶ T} {t : T ⟶ K}
    (e : IsPullback m r p σ) (a : IsPullback n s p t) {x : L ⟶ T} (hx : x ≫ t = σ) :
    ∃ u : B ⟶ C, IsPullback u r s x ∧ u ≫ n = m := by
  have h : m ≫ p = (r ≫ x) ≫ t := by rw [Category.assoc, hx, e.w]
  refine ⟨a.lift _ _ h, IsPullback.of_right ?_ (a.lift_snd _ _ _) a, a.lift_fst _ _ _⟩
  rw [a.lift_fst, hx]
  exact e

theorem present_motive (e : IsPullback m r p σ) (b : δ (V r) ⟶ D) :
    ∃ (x : L ⟶ _) (u : B ⟶ _) (a : IsPullback u r (first p D) x),
      x ≫ motives p D = σ ∧ u ≫ original p D = m ∧
      delta ((action a.w).app here) ≫ motive p D = b := by
  obtain ⟨x, hx, h⟩ := applyAt_exists (point_square p e)
    (i := toUnit (δ (V p))) (q := toUnit D) b rfl
  obtain ⟨u, a, k⟩ := present e (first_square p D) hx
  refine ⟨x, u, a, hx, k, ?_⟩
  apply Eq.trans _ h
  apply read_argument _ _ _ _ (point_square _ a).w
  have c := action_comp a.w (first_square p D).w
  subst m σ
  exact NatTrans.congr_app c.symm here

theorem present_branch (e : IsPullback m r p σ) (θ : δ (V p) ⟶ D)
    (z : δ B ⟶ M) (hz : z ≫ q = delta (j r) ≫ delta ((action e.w).app here) ≫ θ) :
    ∃ (x : L ⟶ _) (u : B ⟶ _) (a : IsPullback u r (last p θ q) x),
      x ≫ branches p θ q = σ ∧ u ≫ forget p θ q = m ∧
      delta ((action a.w).app here) ≫ family p θ q =
        delta ((action e.w).app here) ≫ θ ∧
      delta u ≫ datum p θ q = z := by
  have k : z ≫ q = delta m ≫ branchType p θ := by
    exact hz.trans (congrArg (fun y => delta y ≫ θ) (unit_natural e.w))
  obtain ⟨x, hx, h⟩ := applyAt_exists e (i := branchType p θ) z k
  obtain ⟨u, a, l⟩ := present e (last_square p θ q) hx
  refine ⟨x, u, a, hx, l, ?_, (read_argument e (last_square p θ q) hx u a.w l).trans h⟩
  have c := action_comp a.w (last_square p θ q).w
  subst m σ
  exact congrArg (fun y => delta (y.app here) ≫ θ) c.symm

abbrev arguments (p : A ⟶ K) (q : M ⟶ D) := last (first p D) (motive p D) q

/-- Construct both argument maps before evaluating either of the closed rules. -/
theorem present_arguments (e : IsPullback m r p σ) (b : δ (V r) ⟶ D)
    (z : δ B ⟶ M) (hz : z ≫ q = delta (j r) ≫ b) :
    ∃ (x : L ⟶ _) (u : B ⟶ _) (a : IsPullback u r (arguments p q) x),
      x ≫ branches (first p D) (motive p D) q ≫ motives p D = σ ∧
      u ≫ forget (first p D) (motive p D) q ≫ original p D = m ∧
      delta ((action a.w).app here) ≫ family (first p D) (motive p D) q = b ∧
      delta u ≫ datum (first p D) (motive p D) q = z := by
  obtain ⟨_, _, a, h, k, l⟩ := present_motive e b
  obtain ⟨x, u, c, f, g, y, w⟩ := present_branch a (motive p D) z (by rw [l]; exact hz)
  exact ⟨x, u, c, by erw [← Category.assoc, f, h], by erw [← Category.assoc, g, k], y.trans l, w⟩

variable {N : Ordinary.{u}} {d : N ⟶ δ (V r)} (Q : LocalOperations q)
    {P : LocalOperations d} (c : LocalCode P Q) (z : δ B ⟶ N)

abbrev chosen (p : A ⟶ K) := induce (first p D) (motive p D) Q.lawful
abbrev beta (p : A ⟶ K) := witness (first p D) (motive p D) Q.lawful

/-- The argument square and section are shared by induction and computation. -/
structure Application (e : IsPullback m r p σ) where
  contextMap : L ⟶ (space (delta (first p D)) (branchType (first p D) (motive p D)) q).left.obj here
  variableMap : B ⟶ pullback (first p D) (branches (first p D) (motive p D) q)
  square : IsPullback variableMap r (arguments p q) contextMap
  term : δ (V r) ⟶ N
  base_eq : contextMap ≫ branches (first p D) (motive p D) q ≫ motives p D = σ
  variable_eq : variableMap ≫ forget (first p D) (motive p D) q ≫ original p D = m
  over : term ≫ d = 𝟙 _
  value : term ≫ c.map = delta ((action square.w).app here) ≫ chosen Q p
  on_box : delta (j r) ≫ term = z
  computation_eq : (computation (induce_over (first p D) (motive p D) Q.lawful)).line
    (delta variableMap ≫ (beta Q p).choose) = Line.const (z ≫ c.map)

/-- Read the separate computation term in the generic path display. -/
theorem specialize (e : IsPullback m r p σ) (hz : z ≫ d = delta (j r)) :
    Nonempty (Application Q c z e) := by
  have b : (z ≫ c.map) ≫ q = delta (j r) ≫ c.code := by
    erw [Category.assoc, c.square.w, ← Category.assoc, hz]
  obtain ⟨x, u, a, hx, hu, l, k⟩ := present_arguments e c.code (z ≫ c.map) b
  let i := delta ((action a.w).app here)
  have h : (i ≫ chosen Q p) ≫ q = 𝟙 _ ≫ c.code := by
    erw [Category.assoc, chosen, induce_over, Category.id_comp]
    exact l
  let t := c.square.lift _ _ h
  have ht : t ≫ d = 𝟙 _ := c.square.lift_snd _ _ _
  have ht' : t ≫ c.map = i ≫ chosen Q p := c.square.lift_fst _ _ _
  refine ⟨⟨x, u, a, t, hx, hu, ht, ht', c.square.hom_ext ?_ ?_, ?_⟩⟩
  · have jn : delta (j r) ≫ i = delta u ≫ delta (j (arguments p q)) :=
      congrArg delta (unit_natural a.w)
    erw [Category.assoc, ht', ← Category.assoc, jn, Category.assoc, chosen, on_box]
    exact k
  · erw [Category.assoc, ht, Category.comp_id, hz]
  · erw [Vertical.Along.line_pre, (beta Q p).choose_spec.2, ← k]
    rfl

end SquareKit.Cubical.SmoothModes.Crisp

namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory IndexedTree Presheaf Points StageFilling Mixed Decoding
universe u
variable {K : Context.{u+1}} {A : Ordinary.{u+1}} {p : A ⟶ δ K}
    (s : SmallFibers.{u+1,u} p) (P : LocalOperations p)

abbrev etaCode := classifyLocal ((etaMotive (p.app here)).small (small (small s)))
  ((outer (lawful P.lawful)).paths (etaMotive (p.app here)))

def etaArguments := Classical.choice (Crisp.specialize decoderOps (etaCode s P)
  (reflexivity (p.app here)).choose ((classifyLocal s P).square.app here)
  (reflexivity (p.app here)).choose_spec.1)

abbrev idempotent := equivalence (lawful P.lawful) (etaArguments s P).term (etaArguments s P).over

end SquareKit.Cubical.SmoothModes.Flat
