import SquareKit.Internal.Cubical.SmoothGlueFiber
import SquareKit.Internal.Cubical.SmoothGlueBoundary

/-! Backward transport between the endpoint displays of a partial line. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {W T A P Q B C : Ordinary.{u}} {a : A ⟶ W} {t : T ⟶ B}
    {φ : Extent P} {θ : Extent W} {π : B ⟶ C} {i : W ⟶ C} {α : A ⟶ B}
    {F : Composition π}

structure EndpointData (θ : Extent W) (a : A ⟶ W) (π : B ⟶ C)
    (i : W ⟶ C) (α : A ⟶ B) (t : T ⟶ B) (p : T ⟶ θ.part) where
  line : Line θ.part C
  start : line.atEnd false = θ.incl ≫ i
  near : IsPullback α a π i
  far : IsPullback t p π (line.atEnd true)

namespace EndpointData
variable {p : T ⟶ θ.part} (D : EndpointData θ a π i α t p) (hF : F.Lawful)

abbrev back (D : EndpointData θ a π i α t p) (F : Composition π) :=
  F.returnLine (D.line.reindex p) t D.far.w

include hF in
theorem back_over : (D.back F).atEnd false ≫ π = (p ≫ θ.incl) ≫ i := by
  refine (Line.Above.atEnd (F.returnLine_over hF (L := D.line.reindex p) D.far.w) false).trans ?_
  exact (congrArg (p ≫ ·) D.start).trans (Category.assoc _ _ _).symm

def map (D : EndpointData θ a π i α t p) (hF : F.Lawful) :=
  D.near.lift _ _ (D.back_over hF)

theorem map_left (hF : F.Lawful) : D.map hF ≫ α = (D.back F).atEnd false :=
  D.near.lift_fst _ _ _

theorem map_right (hF : F.Lawful) : D.map hF ≫ a = p ≫ θ.incl :=
  D.near.lift_snd _ _ _

theorem glue (hF : F.Lawful) : Glue θ a p (D.map hF) := ⟨D.map_right hF⟩

variable (d : PartialFiber a (D.map hF) φ) (h : (θ.reindex (d.b ≫ a)).Full)
abbrev base (d : PartialFiber a (D.map hF) φ) (h : (θ.reindex (d.b ≫ a)).Full) :=
  θ.into (d.b ≫ a) h

theorem boundary (d : PartialFiber a (D.map hF) φ) (h : (θ.reindex (d.b ≫ a)).Full) :
    d.y ≫ p = φ.incl ≫ D.base hF d h := by
  apply (cancel_mono θ.incl).1
  rw [Category.assoc, ← D.map_right hF]
  exact d.over

include hF in
theorem transport_pre (m : P ⟶ T) (s : P ⟶ θ.part) (w : m ≫ p = s)
    (e : (m ≫ t) ≫ π = (D.line.reindex s).atEnd true) :
    (D.back F).reindex m = F.returnLine (D.line.reindex s) (m ≫ t) e := by
  subst s
  exact F.backwards_uniform _ hF m

def problem (d : PartialFiber a (D.map hF) φ) (h : (θ.reindex (d.b ≫ a)).Full) :
    Transport.Problem F (D.line.reindex (D.base hF d h)) φ where
  a := d.b ≫ α
  ha := by
    rw [Category.assoc, D.near.w]
    exact congrArg (D.base hF d h ≫ ·) D.start.symm
  t := d.y ≫ t
  ht := by
    rw [Category.assoc, D.far.w, ← Category.assoc, D.boundary hF d h]
    rfl
  p := d.path.post α
  above := by
    intro X I x j
    exact (Patching.square D.near.w (d.path.val x j)).trans
      ((congrArg (atLabel i) (d.above x j)).trans
        (congrArg (fun m => atLabel m (atLabel (D.base hF d h) (atLabel φ.incl x))) D.start.symm))
  start := by
    refine (congrArg (· ≫ α) d.start).trans ?_
    rw [Category.assoc, D.map_left]
    exact congrArg (fun K => Line.atEnd K false)
      (D.transport_pre hF d.y _ (D.boundary hF d h) _)
  finish := congrArg (· ≫ α) d.finish

def lift (d : PartialFiber a (D.map hF) φ) (h : (θ.reindex (d.b ≫ a)).Full) : P ⟶ T :=
  D.far.lift _ (D.base hF d h) ((D.problem hF d h).lift_over hF)

theorem lift_t : D.lift hF d h ≫ t = (D.problem hF d h).lift hF :=
  D.far.lift_fst _ _ _

theorem lift_p : D.lift hF d h ≫ p = D.base hF d h :=
  D.far.lift_snd _ _ _

theorem transport_lift : (D.back F).reindex (D.lift hF d h) = (D.problem hF d h).down hF := by
  have aux (m : P ⟶ T) (s : P ⟶ θ.part) (v : P ⟶ B) (w : m ≫ p = s) (l : m ≫ t = v)
      (r : v ≫ π = (D.line.reindex s).atEnd true) :
      (D.back F).reindex m = F.returnLine (D.line.reindex s) v r := by
    subst v
    exact D.transport_pre hF m s w _
  exact aux _ _ _ (D.lift_p hF d h) (D.lift_t hF d h) _

theorem path_base {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I) (j) :
    atLabel π (((D.problem hF d h).path hF).val x j) = atLabel i (atLabel (d.b ≫ a) x) :=
  ((D.problem hF d h).path_over hF x j).trans
    (congrArg (fun m => atLabel m (atLabel (D.base hF d h) x)) D.start)

theorem path_exists : ∃ K : Line P A, K.post α = (D.problem hF d h).path hF ∧
    K.post a = Line.const (d.b ≫ a) :=
  Line.pullback D.near _ _ (Line.ext (D.path_base hF d h))

def path (d : PartialFiber a (D.map hF) φ) (h : (θ.reindex (d.b ≫ a)).Full) : Line P A :=
  (D.path_exists hF d h).choose

theorem path_post : (D.path hF d h).post α = (D.problem hF d h).path hF :=
  (D.path_exists hF d h).choose_spec.1

theorem path_over : (D.path hF d h).Above a (Line.const (d.b ≫ a)) :=
  fun x j => congrArg (fun K : Line P W => K.val x j) (D.path_exists hF d h).choose_spec.2

include D in
theorem path_ext {K M : Line P A} (l : K.post α = M.post α) (r : K.post a = M.post a) :
    K = M := by
  have q : K.traceMap = M.traceMap := D.near.hom_ext (congrArg Line.traceMap l) (congrArg Line.traceMap r)
  exact congrArg Line.fromTrace q

def extension (D : EndpointData θ a π i α t p) (hF : F.Lawful) :
    FiberExtension a (D.map hF) θ where
  lift := D.lift hF
  path := D.path hF

theorem lawful : (D.extension hF).Lawful where
  above d h := D.path_over hF d h
  start d h := by
    apply D.near.hom_ext
    · refine (congrArg (fun K => Line.atEnd K false) (D.path_post hF d h)).trans ?_
      rw [Category.assoc, D.map_left]
      exact ((D.problem hF d h).path_start hF).trans
        (congrArg (fun K => Line.atEnd K false) (D.transport_lift hF d h).symm)
    · rw [Category.assoc, D.map_right, ← Category.assoc, show (D.extension hF).lift d h ≫ p = _
        from D.lift_p hF d h]
      exact Line.Above.atEnd (D.path_over hF d h) false
  finish d h := by
    apply D.near.hom_ext
    · exact (congrArg (fun K => Line.atEnd K true) (D.path_post hF d h)).trans
        ((D.problem hF d h).path_finish hF)
    · exact Line.Above.atEnd (D.path_over hF d h) true
  lift_face d h := by
    apply D.far.hom_ext
    · rw [Category.assoc, show (D.extension hF).lift d h ≫ t = _ from D.lift_t hF d h]
      exact (D.problem hF d h).lift_face hF
    · rw [Category.assoc, show (D.extension hF).lift d h ≫ p = _ from D.lift_p hF d h]
      exact (D.boundary hF d h).symm
  path_face {P φ} d h := by
    apply D.path_ext
    · exact (congrArg (fun K => Line.reindex K φ.incl) (D.path_post hF d h)).trans
        ((D.problem hF d h).path_face hF)
    · apply Line.ext
      intro X I x j
      exact (D.path_over hF d h (atLabel φ.incl x) j).trans (d.above x j).symm
  lift_pre d h σ := by
    apply D.far.hom_ext
    · rw [Category.assoc]
      exact (congrArg (σ ≫ ·) (D.lift_t hF d h)).trans
        (((D.problem hF d h).lift_pre hF σ).trans (D.lift_t hF (d.pre σ) (fun z => h (atLabel σ z))).symm)
    · rw [Category.assoc]
      exact (congrArg (σ ≫ ·) (D.lift_p hF d h)).trans (D.lift_p hF (d.pre σ) (fun z => h (atLabel σ z))).symm
  path_pre d h σ := by
    apply D.path_ext
    · exact (congrArg (fun K => Line.reindex K σ) (D.path_post hF d h)).trans
        (((D.problem hF d h).path_pre hF σ).trans (D.path_post hF (d.pre σ) (fun z => h (atLabel σ z))).symm)
    · apply Line.ext
      intro X I x j
      exact (D.path_over hF d h (atLabel σ x) j).trans (D.path_over hF (d.pre σ) (fun z => h (atLabel σ z)) x j).symm

end EndpointData
end SquareKit.Cubical.SmoothModes
