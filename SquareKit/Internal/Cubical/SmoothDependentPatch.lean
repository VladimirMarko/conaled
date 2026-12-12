import SquareKit.Internal.Cubical.SmoothTreeFold

/-! Homogeneous filling in the trees. At one this must give the tree
constructor itself, even when there is no transport on the labels. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {A W P Q M : Ordinary.{u}}
variable {π : A ⟶ W} {φ : Extent P} {p : P ⟶ W}

namespace HomogeneousOp
open Box

variable (F : HomogeneousOp π) (b : Box π (Line.const p) φ)

def atCoord (r : Coordinate P) : P ⟶ A := F.run p _ (b.cut r)

theorem atCoord_full (hF : F.Lawful) (r : Coordinate P) (x : Value P X I) (h : Face.Full (φ.val x)) :
    atLabel (F.atCoord b r) x = b.tube x h (r.val x) := by
  have hx : Face.Full ((φ.join (r.wall false)).val x) := (Face.full_join _ _).mpr (.inl h)
  exact (hF.full p _ (b.cut r) x hx).trans
    ((b.cutSide_full r x h _).trans (congrArg (b.tube x h) (Cube.meet_one _)))

theorem atCoord_zero (hF : F.Lawful) (r : Coordinate P) (x : Value P X I) (e : r.val x = Cube.endpoint _ false) :
    atLabel (F.atCoord b r) x = atLabel b.cap x := by
  have hx : Face.Full ((φ.join (r.wall false)).val x) :=
    (Face.full_join _ _).mpr (.inr ((Face.full_endpoint_iff _ _).mpr e))
  exact (hF.full p _ (b.cut r) x hx).trans (b.cutSide_zero r x _ (by rw [e, Cube.zero_meet]))

def fill : Line P A where
  val {X I} x r := atLabel (F.atCoord (p := parameter (Extent.top P) ≫ p)
    (b.reindex (parameter (Extent.top P))) (axis _)) (X := X) (I := I) ⟨x, rfl, r⟩
  natural {_ _ _ _} x r f k := by
    let t : Side (Extent.top P) _ _ := ⟨x, rfl, r⟩
    let a := F.atCoord (p := parameter (Extent.top P) ≫ p) (b.reindex (parameter (Extent.top P))) (axis _)
    exact (label_move a t f k).symm.trans (congrArg (atLabel a) (Side.move_eq t f k))

theorem fill_over (hF : F.Lawful) (x : Value P X I) (r : Chain.Weight I) :
    atLabel π ((F.fill b).val x r) = atLabel p x :=
  congrArg (fun a : Box.sides (Extent.top P) ⟶ W => atLabel a (X := X) (I := I) ⟨x,rfl,r⟩)
    (hF.over (parameter (Extent.top P) ≫ p) _ ((b.reindex (parameter (Extent.top P))).cut (axis _)))

theorem fill_tube (hF : F.Lawful) (x : Value P X I) (h : Face.Full (φ.val x)) (r : Chain.Weight I) :
    (F.fill b).val x r = b.tube x h r :=
  F.atCoord_full (p := parameter (Extent.top P) ≫ p) (b.reindex (parameter (Extent.top P)))
    hF (axis _) (X := X) (I := I) ⟨x,rfl,r⟩ h

theorem fill_start (hF : F.Lawful) : (F.fill b).atEnd false = b.cap := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact F.atCoord_zero (p := parameter (Extent.top P) ≫ p) (b.reindex (parameter (Extent.top P)))
    hF (axis _) (X := X) (I := I) ⟨x,rfl,Cube.endpoint _ false⟩ rfl

theorem fill_uniform (hF : F.Lawful) (σ : Q ⟶ P) :
    (F.fill b).reindex σ = F.fill (p := σ ≫ p) (b.reindex σ) := by
  have e := hF.uniform (parameter (Extent.top P) ≫ p) _
    ((b.reindex (parameter (Extent.top P))).cut (axis _)) (sideChange (Extent.top P) σ)
  unfold fill Line.reindex
  congr 1
  funext X I x r
  exact congrArg (fun a : Box.sides (Extent.top Q) ⟶ A =>
    atLabel a (X := X) (I := I) ⟨x,rfl,r⟩) e

theorem fill_finish (hF : F.Lawful) : (F.fill b).atEnd true = F.run p φ b := by
  have e : (F.fill b).atEnd true = F.atCoord b (.endpt P true) :=
    hF.uniform (parameter (Extent.top P) ≫ p) _ ((b.reindex (parameter (Extent.top P))).cut (axis _))
      (sectionOn (Extent.top P) (𝟙 P) (fun _ => rfl) (.endpt P true))
  refine e.trans ?_
  unfold atCoord
  refine F.run_congr _ rfl ?_ ?_ ?_
  · unfold Extent.join
    cases φ
    congr 1
    funext X I x
    apply Face.Carrier.ext
    intro ρ
    exact Bool.or_false _
  · rfl
  · intro X I x hx hy r
    refine (b.cutSide_full (.endpt P true) x hy r).trans ?_
    exact congrArg (b.tube x hy) (Cube.one_meet r)
end HomogeneousOp

namespace Box
variable {q : M ⟶ trees π} (b : Box (q ≫ baseMap π) (Line.const p) φ)

def project : Box (baseMap π) (Line.const p) φ where
  cap := b.cap ≫ q
  start := (Category.assoc _ _ _).trans b.start
  tube x hx r := atLabel q (b.tube x hx r)
  over x hx r := b.over x hx r
  bottom x hx := congrArg (atLabel q) (b.bottom x hx)
  natural x hx r f k hy := by rw [← label_move, b.natural _ _ _ _ _ hy]

def above : Box q ((treeOp π).fill b.project) φ where
  cap := b.cap
  start := ((treeOp π).fill_start b.project (treeOp_lawful π)).symm
  tube := b.tube
  over x hx r := ((treeOp π).fill_tube b.project (treeOp_lawful π) x hx r).symm
  bottom := b.bottom
  natural := b.natural

def aboveTop (F : Composition q) : P ⟶ M := F.comp _ _ b.above

theorem aboveTop_over {F : Composition q} (hF : F.Lawful) :
    b.aboveTop F ≫ q = Homogeneous.top b.project :=
  (hF.over _ _ b.above).trans ((treeOp π).fill_finish b.project (treeOp_lawful π))

theorem aboveTop_full {F : Composition q} (hF : F.Lawful) (x : Value P X I)
    (h : Face.Full (φ.val x)) : atLabel (b.aboveTop F) x = b.tube x h (Cube.endpoint _ true) :=
  hF.full _ _ b.above x h

theorem aboveTop_uniform {F : Composition q} (hF : F.Lawful) (σ : Q ⟶ P) :
    σ ≫ b.aboveTop F = aboveTop (p := σ ≫ p) (b.reindex σ) F := by
  unfold aboveTop
  rw [hF.uniform]
  exact Composition.comp_congr _ _ ((treeOp π).fill_uniform b.project (treeOp_lawful π) σ) rfl rfl (by intros; rfl)
end Box

namespace IndexedTree
variable {q : M ⟶ trees π} {F : Composition q}

def aboveOp (F : Composition q) : HomogeneousOp (q ≫ baseMap π) where
  run _ _ b := b.aboveTop F

theorem aboveOp_lawful (hF : F.Lawful) : (aboveOp F).Lawful where
  over p φ b := by
    change b.aboveTop F ≫ q ≫ baseMap π = _
    rw [← Category.assoc, Box.aboveTop_over b hF, Homogeneous.top_over]
  full {_} _ _ b {_ _} x h := b.aboveTop_full hF x h
  uniform _ _ b σ := b.aboveTop_uniform hF σ

namespace TubeOver
open StageBox
variable {ψ : Face.Carrier I.unop.dimension} {m : Value M X I}
  {t : TubeBranches (Value M) X (I := I) ψ}

theorem finish_above (ht : TubeOver (Projection.ofMap (q ≫ baseMap π)) m t)
    (hF : F.Lawful) (h : ¬ Face.Full ψ) :
    (atLabel q (ht.finish (aboveOp F))).tree = .hcomp ψ h (atLabel q m).tree
      (fun {_} k hk {_} f r => (atLabel q (t k hk f r)).tree) := by
  have e := congrArg (fun a => atLabel a (origin X I)) (ht.box.aboveTop_over hF)
  change atLabel q (ht.finish (aboveOp F)) = Homogeneous.result ht.box.project (origin X I) at e
  rw [e]
  have n : ¬ Face.Full ((face.{u} (X := X) (I := I) ψ).val (origin X I)) := h
  simp only [Homogeneous.result, n, ↓reduceDIte]
  refine Raw.hcomp_ext rfl ?_ ?_
  · exact congrArg (fun y => (atLabel q y).tree) (observe_origin m)
  · intro J k hk hl Y f r
    unfold Homogeneous.sides
    have eq : ∀ (z : Value (probe.{u} X I) Y J) (hz : Face.Full ((face (I := I) ψ).val z)),
        z = (f, ⟨k.unop⟩) →
        (ht.box.project.tube z hz r).tree = (atLabel q (t k hl f r)).tree := by
      rintro _ _ rfl
      rfl
    exact eq _ _ (move_origin f k)

end TubeOver
end IndexedTree

namespace IndexedTree
variable {q : M ⟶ trees π} {F : Composition q}

/-- A dependent patch lifts the base constructors. No filling or branch
data are included. -/
structure DependentPatch (q : M ⟶ trees π) extends Patching (Projection.ofMap (q ≫ baseMap π)) where
  on_patch : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {S : Sieve X.unop}
    (hs : S ∈ SmoothOpenSite.topology X.unop) (w : Value W X I) (d : Descent M S I) (hd),
    (atLabel q (patch hs w d hd)).tree = .patch S hs
      (fun {_} k {_ _} f hf c hc => (atLabel q (d.get k f hf c hc)).tree)
  on_inverse : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (S : Sieve X.unop) (hs) (m : Value M X I) (r) (h0 h1),
    (atLabel q (inverse S hs m r)).tree = .linv S hs (atLabel q m).tree r h0 h1

namespace DependentPatch
variable (D : DependentPatch q) (a : A ⟶ M)

def algebra (D : DependentPatch q) (ha : a ≫ q = includeLeaf π) (hF : F.Lawful) :
    Algebra π (Projection.ofMap (q ≫ baseMap π)) :=
  algebraOfPatch D.toPatching a (by rw [← Category.assoc, ha, leaf_over]) (aboveOp_lawful hF)

theorem displays (D : DependentPatch q) (ha : a ≫ q = includeLeaf π) (hF : F.Lawful) :
    (D.algebra a ha hF).Displays (Projection.ofMap q) where
  base _ := rfl
  leaf x := congrArg (fun f : A ⟶ trees π => (atLabel f x).tree) ha
  patch hs w d hd := D.on_patch hs w d hd
  linv S hs m r h0 h1 := D.on_inverse S hs m r h0 h1
  hcomp h _ _ ht := ht.finish_above hF h

def extend (D : DependentPatch q) (ha : a ≫ q = includeLeaf π) (hF : F.Lawful) :
    trees π ⟶ M := (D.algebra a ha hF).foldMap

theorem extend_leaf (D : DependentPatch q) (ha : a ≫ q = includeLeaf π) (hF : F.Lawful) :
    includeLeaf π ≫ D.extend a ha hF = a := rfl

theorem extend_section (D : DependentPatch q) (ha : a ≫ q = includeLeaf π) (hF : F.Lawful) :
    D.extend a ha hF ≫ q = 𝟙 _ := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro t
  exact (D.displays a ha hF).section_fold t

end DependentPatch

def DependentPatch.identity (π : A ⟶ W) : DependentPatch (𝟙 (trees π)) where
  toPatching := treePatching π
  on_patch _ _ _ _ := rfl
  on_inverse S hs m r h0 h1 := by
    change (inverse S hs m r).tree = _
    simp only [inverse, h0, h1, ↓reduceDIte]
    rfl

theorem DependentPatch.extend_identity {F : Composition (𝟙 (trees π))} (hF : F.Lawful) :
    (DependentPatch.identity π).extend (includeLeaf π) (Category.comp_id _) hF = 𝟙 _ :=
  (Category.comp_id _).symm.trans
    ((DependentPatch.identity π).extend_section (includeLeaf π) (Category.comp_id _) hF)

end IndexedTree
end SquareKit.Cubical.SmoothModes
