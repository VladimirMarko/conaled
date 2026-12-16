import JointViews

/-! A varying rectangular band has decidable fibres, yet fails the
internal decision requirement. -/

namespace Branch
open CategoryTheory Cut.Fork SquareKit.RepresentableClassification

structure Ends (X : Type) where
  first : X
  last : X
  deriving DecidableEq

instance {X : Type} : Semigroup (Ends X) where
  mul a b := ⟨a.first, b.last⟩
  mul_assoc _ _ _ := rfl

def endsMap {X Y : Type} (f : X → Y) : Ends X →ₙ* Ends Y where
  toFun x := ⟨f x.first, f x.last⟩
  map_mul' _ _ := rfl

def band : Model letters root where
  algebra := {
    obj i := Semigrp.of (Ends (letters.obj i.obj))
    map g := Semigrp.ofHom (endsMap (letters.map g.hom))
    map_id i := by
      apply Semigrp.hom_ext
      ext x
      change endsMap (letters.map (𝟙 i.obj)) x = x
      rw [letters.map_id]
      rfl
    map_comp f g := by
      apply Semigrp.hom_ext
      ext x
      exact congrArg₂ Ends.mk
        (ConcreteCategory.congr_hom (letters.map_comp f.hom g.hom) x.first)
        (ConcreteCategory.congr_hom (letters.map_comp f.hom g.hom) x.last) }
  assign := {
    app _ := ↾fun x => ⟨x, x⟩
    naturality := by intros; rfl }

def pair (w : World) (a : Letter × Letter) : Ends (letters.obj w) :=
  ⟨showAt w a.1, showAt w a.2⟩

theorem band_move (v : World) (i : root ⟶ v) (a : Letter × Letter) :
    band.send i (pair root a) = pair v a :=
  congrArg₂ Ends.mk (move i a.1) (move i a.2)

def allLetters := [l, l', r, r']

private theorem mem_all (x : Letter) : x ∈ allLetters := by
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;> decide

theorem band_lists : band.Lists := by
  refine ⟨(allLetters.product allLetters).map (pair root), fun v i x => ?_⟩
  let a : Ends (letters.obj v) := x
  let xy := (a.first.val, a.last.val)
  refine List.mem_map.mpr ⟨pair root xy, List.mem_map.mpr ⟨xy, ?_, rfl⟩, ?_⟩
  · exact List.mem_product.mpr ⟨mem_all _, mem_all _⟩
  · rw [band_move]
    exact congrArg₂ Ends.mk (Subtype.ext a.first.property) (Subtype.ext a.last.property)

theorem band_separates :
    band.Apart (band.eval (tree root p)) (band.eval (tree root q)) := by
  intro v i h
  change band.send i (pair root (l, r)) = band.send i (pair root (l', r')) at h
  rw [band_move, band_move] at h
  exact unequal v.unop.point (congrArg (fun z : Ends (letters.obj v) =>
    [z.first.val, z.last.val]) h)

theorem band_rejected : ¬ band.Decides :=
  fun d => gap.1 ⟨band, band_lists, d, band_separates⟩

def fibreDecision (v : World) (i : root ⟶ v) : DecidableEq (band.later i).here :=
  inferInstanceAs (DecidableEq (Ends {x : Letter // view v.unop.point x = x}))

end Branch
