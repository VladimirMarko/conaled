import Applications.Orbifolds.ProlongTensor

/-! The groupoid on the twice prolonged sheaves and evaluation at a thick parameter. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Orbifolds.ProlongGroupoid
open CategoryTheory Limits SquareKit SmoothOpenSite SheafGroupoid ProlongTensor
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "Op" => Operations SmoothOpenSite.topology

variable (G : Op) {X Y : Sh}

theorem read (f : thick X ⟶ Y) : evaluate (evaluateEquiv.symm f) = f :=
  evaluateEquiv.apply_symm_apply f

abbrev pairs := pullback (map G.target) (map G.source)

def pair : pairs G ⟶ T (pullback G.target G.source) :=
  evaluateEquiv.symm (pullback.lift (evaluate (pullback.fst _ _))
    (evaluate (pullback.snd _ _)) (by
      rw [← evaluate_map,← evaluate_map,pullback.condition]))

theorem pair_fst : pair G ≫ map (pullback.fst G.target G.source) =
    pullback.fst (map G.target) (map G.source) := by
  apply evaluateEquiv.injective
  change evaluate _ = evaluate _
  rw [evaluate_map]
  unfold pair
  rw [read,pullback.lift_fst]

theorem pair_snd : pair G ≫ map (pullback.snd G.target G.source) =
    pullback.snd (map G.target) (map G.source) := by
  apply evaluateEquiv.injective
  change evaluate _ = evaluate _
  rw [evaluate_map]
  unfold pair
  rw [read,pullback.lift_snd]

theorem comp {Z : Sh} (f : X ⟶ Y) (g : Y ⟶ Z) :
    map f ≫ map g = map (f ≫ g) := rfl

def prolonged : Op where
  objects := T G.objects
  arrows := T G.arrows
  source := map G.source
  target := map G.target
  unit := map G.unit
  inverse := map G.inverse
  comp := pair G ≫ map G.comp
  unit_source := by rw [comp,G.unit_source];rfl
  unit_target := by rw [comp,G.unit_target];rfl
  inverse_source := by rw [comp,G.inverse_source]
  inverse_target := by rw [comp,G.inverse_target]
  comp_source := by rw [Category.assoc,comp,G.comp_source,← comp,← Category.assoc,pair_fst]
  comp_target := by rw [Category.assoc,comp,G.comp_target,← comp,← Category.assoc,pair_snd]


def obj (m : (prolonged G).Object X) : G.Object (thick X) := ⟨evaluate m.map⟩

variable {G} {a b d : (prolonged G).Object X}

def arrow (f : (prolonged G).Arrow a b) : G.Arrow (obj G a) (obj G b) where
  map := evaluate f.map
  source := (evaluate_map G.source f.map).symm.trans (congrArg evaluate f.source)
  target := (evaluate_map G.target f.map).symm.trans (congrArg evaluate f.target)

theorem faithful (f g : (prolonged G).Arrow a b) (h : arrow f = arrow g) : f = g :=
  Operations.Arrow.ext _ _ _ (evaluateEquiv.injective (congrArg Operations.Arrow.map h))

theorem arrow_id (a : (prolonged G).Object X) :
    arrow (Operations.Arrow.ident _ a) = Operations.Arrow.ident _ (obj G a) :=
  Operations.Arrow.ext _ _ _ (evaluate_map G.unit a.map)

theorem arrow_inv (f : (prolonged G).Arrow a b) :
    arrow (f.inverse _) = (arrow f).inverse _ :=
  Operations.Arrow.ext _ _ _ (evaluate_map G.inverse f.map)

theorem arrow_comp (f : (prolonged G).Arrow a b) (g : (prolonged G).Arrow b d) :
    arrow (f.comp _ g) = (arrow f).comp _ (arrow g) := by
  apply Operations.Arrow.ext
  let l := pullback.lift f.map g.map (f.target.trans g.source.symm)
  change evaluate (l ≫ pair G ≫ map G.comp) =
    pullback.lift (arrow f).map (arrow g).map _ ≫ G.comp
  rw [← Category.assoc,evaluate_map]
  congr 1
  apply pullback.hom_ext
  · rw [← evaluate_map,Category.assoc,pair_fst,pullback.lift_fst]
    unfold l
    erw [pullback.lift_fst]
    rfl
  · rw [← evaluate_map,Category.assoc,pair_snd,pullback.lift_snd]
    unfold l
    erw [pullback.lift_snd]
    rfl


variable (G) [G.Laws]

instance laws : (prolonged G).Laws where
  id_comp f := by apply faithful; rw [arrow_comp,arrow_id,Operations.Laws.id_comp]
  comp_id f := by apply faithful; rw [arrow_comp,arrow_id,Operations.Laws.comp_id]
  assoc f g h := by apply faithful; simp only [arrow_comp,Operations.Laws.assoc]
  inv_comp f := by apply faithful; rw [arrow_comp,arrow_inv,arrow_id,Operations.Laws.inv_comp]
  comp_inv f := by apply faithful; rw [arrow_comp,arrow_inv,arrow_id,Operations.Laws.comp_inv]

def evaluation (X : Sh) : (prolonged G).Object X ⥤ G.Object (thick X) where
  obj := obj G
  map := arrow
  map_id := arrow_id
  map_comp := arrow_comp

def full (X : Sh) : (evaluation G X).FullyFaithful where
  preimage {a b} f := {
    map := evaluateEquiv.symm f.map
    source := by
      apply evaluateEquiv.injective
      change evaluate (_ ≫ map G.source) = evaluate a.map
      rw [evaluate_map,read,f.source]
      rfl
    target := by
      apply evaluateEquiv.injective
      change evaluate (_ ≫ map G.target) = evaluate b.map
      rw [evaluate_map,read,f.target]
      rfl }
  map_preimage f := Operations.Arrow.ext _ _ _ (read f.map)
  preimage_map f := Operations.Arrow.ext _ _ _ (evaluateEquiv.symm_apply_apply f.map)

instance equivalence (X : Sh) : (evaluation G X).IsEquivalence where
  faithful := (full G X).faithful
  full := (full G X).full
  essSurj := ⟨fun a => ⟨⟨evaluateEquiv.symm a.map⟩,⟨eqToIso (by
    change Operations.Object.mk (evaluate (evaluateEquiv.symm a.map)) = a
    rw [read])⟩⟩⟩


local notation "I" => PresentationGeometry.infinitesimal SmoothOpenSite.topology

theorem restriction (f : Y ⟶ X) :
    (prolonged G).restriction f ⋙ evaluation G Y = evaluation G X ⋙
      G.restriction (SheafFunction.parameterMap I (SheafFunction.parameterMap I f)) := rfl

def automorphisms (a : (prolonged G).Object X) :
    (a ⟶ a) ≃ (obj G a ⟶ obj G a) := (full G X).homEquiv

end Orbifolds.ProlongGroupoid
