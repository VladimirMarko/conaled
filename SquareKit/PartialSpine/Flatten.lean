import SquareKit.PartialSpine.Concat
import SquareKit.PartialSpine.Map

namespace SquareKit.PartialSpine.Observations
open Order

variable {A B : Type*}

noncomputable def flatMap (f : A → Observations B) (xs : Observations A) :=
  concat (map f xs)

theorem flatMap_continuous (f : A → Observations B) : ScottContinuous (flatMap f) :=
  (map_continuous f).comp concat_continuous

theorem flatMap_cons (f : A → Observations B) (a : A) (xs : Observations A) :
    flatMap f (cons a xs) = append (f a) (flatMap f xs) := by
  rw [flatMap, map_cons, concat_cons]; rfl

theorem flatMap_ofList (f : A → List B) (xs : List A) :
    flatMap (fun a => Ideal.principal (ofList (f a))) (Ideal.principal (ofList xs)) =
      Ideal.principal (ofList (xs.flatMap f)) := by
  rw [flatMap, map_ofList]
  simpa [List.map_map, Function.comp_def, List.flatMap_def] using concat_ofList (xs.map f)

end SquareKit.PartialSpine.Observations
