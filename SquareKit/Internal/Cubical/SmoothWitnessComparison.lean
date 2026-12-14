import SquareKit.Internal.Cubical.SmoothPathToEquiv
import SquareKit.Internal.Cubical.SmoothBasedPath

/-! Compare complete contraction data by moving centers and then comparing
paths with both ends fixed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Box PathStart
universe u
namespace Witness
variable {M W P D : Ordinary.{u}} {p : M ⟶ W} {i : P ⟶ W}

def turn (H : Line (cylinder P) M) : Line (cylinder P) M where
  val {X I} x r := H.val (X := X) (I := I) ⟨x.x,rfl,r⟩ x.r
  natural {X Y I J} x r f k := by
    have h := H.natural (X := X) (I := I) ⟨x.x,rfl,r⟩ x.r f k
    rw [Side.move_eq] at h
    rw [Side.move_eq (φ := Extent.top P) x f k]
    exact h

/-- Two parallel lines with a common deformation to the same line, moving
their endpoints in lockstep, are homotopic relative to the endpoints. -/
theorem parallel {F : Composition p} (hp : F.Lawful)
    (R S : Line (cylinder P) M)
    (r : R.Above p (Line.const (parameter (Extent.top P) ≫ i)))
    (s : S.Above p (Line.const (parameter (Extent.top P) ≫ i)))
    (k : ∀ j, R.reindex (Vertical.insert P j) = S.reindex (Vertical.insert P j))
    (h : R.atEnd true = S.atEnd true) :
    ∃ H : Line (cylinder P) M, H.Above p (Line.const (parameter (Extent.top P) ≫ i)) ∧
      H.atEnd false = R.atEnd false ∧ H.atEnd true = S.atEnd false ∧
      ∀ j, H.reindex (Vertical.insert P j) = Line.const (Vertical.insert P j ≫ R.atEnd false) := by
  let w := parameter (Extent.top P) ≫ i
  let a := fun j => (turn R).atEnd j
  have t : (turn R).Above p (Line.const w) := by
    intro X I z b
    exact r (X := X) (I := I) ⟨z.x,rfl,b⟩ z.r
  have e : Vertical.Along p w a := ⟨fun j => Line.Above.atEnd t j⟩
  obtain ⟨x, dx, ex⟩ := e.line_exists (𝟙 _) (turn R) t (fun _ => rfl)
  obtain ⟨y, dy, ey⟩ := e.line_exists (𝟙 _) (turn S)
    (by intro X I z b; exact s (X := X) (I := I) ⟨z.x,rfl,b⟩ z.r)
    (fun j => congrArg Line.traceMap (k j).symm)
  have eq : Vertical.insert P true ≫ x = Vertical.insert P true ≫ y := by
    apply e.line_ext
    · rw [Category.assoc, dx, Category.assoc, dy]
    · rw [Vertical.Along.line_pre, Vertical.Along.line_pre, ex, ey]
      exact congrArg Line.fromTrace h
  let L := Line.fromTrace (𝟙 (cylinder P))
  have u : (L.post x).Above e.display L := fun z b =>
    congrArg (fun f => atLabel f (L.val z b)) dx
  have v : (L.post y).Above e.display L := fun z b =>
    congrArg (fun f => atLabel f (L.val z b)) dy
  obtain ⟨K, b, b₀, b₁⟩ := compare_lifts (e.lawful hp) u v eq
  have d : K.traceMap ≫ e.display = parameter (Extent.top P) ≫ Vertical.insert P false :=
    congrArg Line.traceMap (show K.post e.display = Line.const _ from Line.ext b)
  let J := e.line K.traceMap
  have f (j) : J.atEnd j = (parameter (Extent.top P) ≫ Vertical.insert P false) ≫ a j :=
    (e.line_end _ j).trans (congrArg (· ≫ a j) d)
  refine ⟨turn J, ?_, ?_, ?_, fun j => congrArg Line.fromTrace (f j)⟩
  · intro X I z l
    have g : J.Above p (Line.const (K.traceMap ≫ e.display ≫ w)) := e.line_above _
    rw [← Category.assoc, d] at g
    exact g (X := X) (I := I) ⟨z.x,rfl,l⟩ z.r
  · have g : J.reindex (Vertical.insert P false) = Line.fromTrace (R.atEnd false) := by
      unfold J
      rw [← Vertical.Along.line_pre]
      change e.line (K.atEnd false) = _
      rw [b₀]
      exact (e.line_pre x (Vertical.insert P false)).trans (congrArg (fun B => Line.reindex B (Vertical.insert P false)) ex)
    exact congrArg Line.traceMap g
  · have g : J.reindex (Vertical.insert P true) = Line.fromTrace (S.atEnd false) := by
      unfold J
      rw [← Vertical.Along.line_pre]
      change e.line (K.atEnd true) = _
      rw [b₁]
      exact (e.line_pre y (Vertical.insert P false)).trans (congrArg (fun B => Line.reindex B (Vertical.insert P false)) ey)
    exact congrArg Line.traceMap g

/-- A vertical path between two generalized elements over the same parameter. -/
def Joined (p : M ⟶ W) (i : P ⟶ W) (x y : P ⟶ M) : Prop :=
  ∃ H : Line P M, H.Above p (Line.const i) ∧ H.atEnd false = x ∧ H.atEnd true = y

variable {w : D ⟶ W} {a : Bool → (D ⟶ M)} (e : Vertical.Along p w a)
    {x y : P ⟶ e.total} {v : P ⟶ D}

theorem encode (hx : x ≫ e.display = v) (hy : y ≫ e.display = v)
    (H : Line (cylinder P) M)
    (h : H.Above p (Line.const (parameter (Extent.top P) ≫ v ≫ w)))
    (l : H.atEnd false = (e.line x).traceMap) (r : H.atEnd true = (e.line y).traceMap)
    (k : ∀ j, H.reindex (Vertical.insert P j) = Line.const (v ≫ a j)) :
    Joined e.display v x y := by
  have b : (turn H).Above p (Line.const ((parameter (Extent.top P) ≫ v) ≫ w)) :=
    fun {X I} z s => h (X := X) (I := I) ⟨z.x,rfl,s⟩ z.r
  obtain ⟨m, d, t⟩ := e.line_exists _ _ b (fun j => congrArg Line.traceMap (k j))
  have j (i) : (Line.fromTrace m).atEnd i ≫ e.display = v :=
    congrArg (Vertical.insert P i ≫ ·) d
  refine ⟨Line.fromTrace m, ?_, e.line_ext ((j false).trans hx.symm) ?_,
    e.line_ext ((j true).trans hy.symm) ?_⟩
  · intro X I z s
    exact congrArg (fun f : cylinder P ⟶ D => atLabel f (X := X) (I := I) ⟨z,rfl,s⟩) d
  · exact (e.line_pre m (Vertical.insert P false)).trans
      ((congrArg (fun L => Line.reindex L (Vertical.insert P false)) t).trans (congrArg Line.fromTrace l))
  · exact (e.line_pre m (Vertical.insert P true)).trans
      ((congrArg (fun L => Line.reindex L (Vertical.insert P true)) t).trans (congrArg Line.fromTrace r))

open SectionSpace
variable {A B : Ordinary.{u}} {f : A ⟶ W} {j : A ⟶ B} {q : M ⟶ B}

theorem sections {s t : P ⟶ (space f j q).left}
    (u : s ≫ display f j q = i) (v : t ≫ display f j q = i)
    (k : Joined q (pullback.snd i f ≫ j)
      (atSquare (IsPullback.of_hasPullback i f) s u)
      (atSquare (IsPullback.of_hasPullback i f) t v)) :
    Joined (display f j q) i s t := by
  obtain ⟨K, b, l, r⟩ := k
  let h := IsPullback.of_hasPullback i f
  let d := (cylinder_square (pullback.fst i f)).paste_vert h
  have w : K.traceMap ≫ q = (parameter (Extent.top _) ≫ pullback.snd i f) ≫ j :=
    congrArg Line.traceMap (show K.post q = Line.const _ from Line.ext b)
  obtain ⟨n, o, y⟩ := atSquare_exists d _ w
  have a (z : Bool) : atSquare h (Vertical.insert P z ≫ n)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) o)) = K.atEnd z := by
    have g := atSquare_pre d h (Vertical.insert P z) (Vertical.insert _ z) rfl rfl rfl n o
    rw [y] at g
    exact g
  refine ⟨Line.fromTrace n, ?_, atSquare_ext h _ u ((a false).trans l),
    atSquare_ext h _ v ((a true).trans r)⟩
  intro X I z r
  exact congrArg (fun g : cylinder P ⟶ W => atLabel g (X := X) (I := I) ⟨z,rfl,r⟩) o

/-- In a contracted fiber, any two paths with the same endpoints are joined
in the display of paths with those endpoints. -/
theorem path_unique {F : Composition p} (hp : F.Lawful)
    (hx : x ≫ e.display = v) (hy : y ≫ e.display = v)
    (z : P ⟶ ContractionSpace.total p) (hz : z ≫ ContractionSpace.projection p = v ≫ w) :
    Joined e.display v x y := by
  let m := pullback.fst p (v ≫ w)
  let n := pullback.snd p (v ≫ w)
  have c : (n ≫ z) ≫ ContractionSpace.projection p = m ≫ p := by
    rw [Category.assoc, hz]; exact pullback.condition.symm
  obtain ⟨K, u, l, r⟩ := LineTransport.Read.contract c
  let b := parameter (Extent.top P) ≫ v ≫ w
  have g (j : P ⟶ e.total) (d : j ≫ e.display = v) :
      (e.line j).traceMap ≫ p = b := by
    have a : (e.line j).post p = Line.const (j ≫ e.display ≫ w) := Line.ext (e.line_above j)
    rw [← Category.assoc, d] at a
    exact congrArg Line.traceMap a
  let X := pullback.lift _ (parameter (Extent.top P)) (g x hx)
  let Y := pullback.lift _ (parameter (Extent.top P)) (g y hy)
  have xm : X ≫ m = (e.line x).traceMap := pullback.lift_fst _ _ _
  have ym : Y ≫ m = (e.line y).traceMap := pullback.lift_fst _ _ _
  have xn : X ≫ n = parameter (Extent.top P) := pullback.lift_snd _ _ _
  have yn : Y ≫ n = parameter (Extent.top P) := pullback.lift_snd _ _ _
  have same (j) : Vertical.insert P j ≫ X = Vertical.insert P j ≫ Y := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, xm, ym]
      change (e.line x).atEnd j = (e.line y).atEnd j
      rw [e.line_end, e.line_end, hx, hy]
    · rw [Category.assoc, xn, Category.assoc, yn]
  have a {t : cylinder P ⟶ pullback p (v ≫ w)} (h : t ≫ n = parameter (Extent.top P)) :
      (K.reverse.reindex t).Above p (Line.const b) := by
    have d : t ≫ m ≫ p = b := by
      rw [show m ≫ p = n ≫ v ≫ w from pullback.condition, ← Category.assoc, h]
    exact fun {_ _} x r => (u (atLabel t x) (Chain.reverse r)).trans (congrArg (fun f => atLabel f x) d)
  have t : (K.reverse.reindex X).atEnd true = (K.reverse.reindex Y).atEnd true := by
    change X ≫ K.reverse.atEnd true = Y ≫ K.reverse.atEnd true
    rw [K.reverse_atEnd, show (!true) = false from rfl, l, ← Category.assoc, ← Category.assoc X,
      xn, ← Category.assoc Y, ← Category.assoc Y, yn]
  obtain ⟨H, h, h₀, h₁, k⟩ := parallel hp _ _ (a xn) (a yn)
    (fun j => congrArg K.reverse.reindex (same j)) t
  have s : (K.reverse.reindex X).atEnd false = (e.line x).traceMap :=
    (congrArg (X ≫ ·) ((K.reverse_atEnd false).trans r)).trans xm
  refine encode e hx hy H h (h₀.trans s) (h₁.trans
    ((congrArg (Y ≫ ·) ((K.reverse_atEnd false).trans r)).trans ym)) ?_
  intro j
  rw [k, s]
  exact congrArg Line.const ((e.line_end x j).trans (congrArg (· ≫ _) hx))

set_option maxHeartbeats 600000 in
/-- Move the first center to the second one, then compare their families
of contraction paths while keeping that center fixed. -/
theorem contractions {F : Composition p} (hp : F.Lawful)
    {s t : P ⟶ ContractionSpace.total p}
    (u : s ≫ ContractionSpace.projection p = i) (v : t ≫ ContractionSpace.projection p = i) :
    Joined (ContractionSpace.projection p) i s t := by
  let c := t ≫ ContractionSpace.display p
  have o : c ≫ p = i := (Category.assoc _ _ _).trans v
  obtain ⟨L, b, l, r⟩ := LineTransport.Read.contract (u.trans o.symm)
  rw [o] at b
  let e := ContractionSpace.family p
  have hF := SectionSpace.compose_lawful (𝟙 _) (Composition.pull_lawful hp
    (IsPullback.of_hasPullback p p).flip) (e.lawful hp)
  let K := Composition.followLine (π := ContractionSpace.display p)
    (F := SectionSpace.compose (𝟙 _) (Composition.pull_lawful hp
      (IsPullback.of_hasPullback p p).flip) (e.lawful hp)) L s l.symm
  have h : K.Above (ContractionSpace.display p) L := Composition.followLine_over _ hF _
  have z : K.atEnd true ≫ ContractionSpace.display p = c := (Line.Above.atEnd h true).trans r
  have j : Joined (ContractionSpace.display p) c (K.atEnd true) t := by
    apply sections z rfl
    let m := IsPullback.of_hasPullback c (ContractionSpace.first p)
    apply path_unique e hp (atSquare_over m _ z) (atSquare_over m _ rfl) (pullback.fst _ _ ≫ t)
    rw [Category.assoc, v, ← o, ← Category.assoc, m.w]
    rw [Category.comp_id, Category.assoc, show ContractionSpace.first p ≫ p =
      ContractionSpace.second p ≫ p from pullback.condition]
  obtain ⟨J, a, a₀, a₁⟩ := j
  rw [← r] at a
  obtain ⟨H, d, d₀, d₁⟩ := change_end (Composition.homogeneous_lawful hF) h a a₀.symm
  exact ⟨H, fun x s => (congrArg (atLabel p) (d x s)).trans (b x s),
    d₀.trans (Composition.followLine_start _ hF _), d₁.trans a₁⟩

theorem proofs {N : Ordinary.{u}} {q : N ⟶ A} {F : Composition q} (hq : F.Lawful)
    {s t : P ⟶ DisplayedFiber.proofs f q} (u : s ≫ DisplayedFiber.isEquiv f q = i)
    (v : t ≫ DisplayedFiber.isEquiv f q = i) :
    Joined (DisplayedFiber.isEquiv f q) i s t :=
  sections u v (contractions hq (atSquare_over _ _ _) (atSquare_over _ _ _))

open FunctionGraph EquivalenceSpace
variable {T : Ordinary.{u}} {t : T ⟶ W} {a : A ⟶ W}

def fiberOps (X : LocalOperations t) (Y : LocalOperations a) :=
  DisplayedFiber.localOps (FunctionGraph.over t a)
    (X.pull (IsPullback.of_hasPullback (base t a) t).flip)
    (Y.pull (IsPullback.of_hasPullback (base t a) a).flip)

theorem witnesses (X : LocalOperations t) (Y : LocalOperations a)
    {z z' : P ⟶ EquivalenceSpace.total t a}
    (h : z ≫ EquivalenceSpace.forget t a = z' ≫ EquivalenceSpace.forget t a) :
    Joined (EquivalenceSpace.forget t a) (z' ≫ EquivalenceSpace.forget t a) z z' :=
  proofs (fiberOps X Y).lawful h rfl

theorem comparison {W T A : Ordinary.{u+1}} {t : T ⟶ W} {a : A ⟶ W} (X : LocalOperations t) (Y : LocalOperations a) :
    Mixed.Decoding.WitnessComparison t a := by
  intro z h
  have a := witnesses X Y (h.trans (Category.id_comp _).symm)
  rw [Category.id_comp] at a
  exact a

/-- Composition on the contractibility data uses paths, sections and sums.
No patch operation is needed on the display. -/
private theorem proof_filling {N : Ordinary.{u}} {q : N ⟶ A}
    {F : Composition f} {G : Composition q} (hf : F.Lawful) (hq : G.Lawful) :
    ∃ R : Composition (DisplayedFiber.isEquiv f q), R.Lawful := by
  have paths := (ContractionSpace.family q).lawful hq
  have sections := SectionSpace.compose_lawful (𝟙 _)
    (Composition.pull_lawful hq (IsPullback.of_hasPullback q q).flip) paths
  exact ⟨_, SectionSpace.compose_lawful (𝟙 _) hf (Composition.total_lawful sections hq)⟩

/-- Lift a homotopy of functions with both complete equivalence witnesses prescribed. -/
theorem lift_of_lawful {z z' : P ⟶ EquivalenceSpace.total t a}
    {F : Composition t} {G : Composition a} (ht : F.Lawful) (ha : G.Lawful)
    (h : Joined (base t a) i (z ≫ EquivalenceSpace.forget t a) (z' ≫ EquivalenceSpace.forget t a)) :
    Joined (EquivalenceSpace.display t a) i z z' := by
  obtain ⟨L, l, l₀, l₁⟩ := h
  have x := Composition.pull_lawful ht (IsPullback.of_hasPullback (base t a) t).flip
  have y := Composition.pull_lawful ha (IsPullback.of_hasPullback (base t a) a).flip
  have fibers := Composition.total_lawful ((DisplayedFiber.family (FunctionGraph.over t a)).lawful y)
    (Composition.pull_lawful x (IsPullback.of_hasPullback (domain t a) (rangeMap t a)))
  obtain ⟨R, hR⟩ := proof_filling y fibers
  let H := R.followLine L _ l₀.symm
  have k : H.Above (EquivalenceSpace.forget t a) L := R.followLine_over hR _
  obtain ⟨K, b, x, y⟩ := proofs fibers (Line.Above.atEnd k true) l₁.symm
  obtain ⟨J, j, j₀, j₁⟩ := change_end (Composition.homogeneous_lawful hR) k b x.symm
  exact ⟨J, fun x s => (congrArg (atLabel (base t a)) (j x s)).trans (l x s),
    j₀.trans (R.followLine_start hR _), j₁.trans y⟩

theorem lift {z z' : P ⟶ EquivalenceSpace.total t a}
    (X : LocalOperations t) (Y : LocalOperations a)
    (h : Joined (base t a) i (z ≫ EquivalenceSpace.forget t a) (z' ≫ EquivalenceSpace.forget t a)) :
    Joined (EquivalenceSpace.display t a) i z z' :=
  lift_of_lawful X.lawful Y.lawful h

end Witness
end SquareKit.Cubical.SmoothModes
