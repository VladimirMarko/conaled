import SquareKit.Internal.Cubical.SmoothMotiveApplication
import SquareKit.Internal.Cubical.SmoothSectionCurry
import SquareKit.Internal.Cubical.SmoothFlatPaste
import SquareKit.Internal.Cubical.SmoothNamedCode

/-! Specialize a rule at its original base and along a substitution.
For Flat, compare the values for successive changes of crisp context. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits IndexedTree Mixed Decoding
universe u
variable {A B W U T : Ordinary.{u}} {i : A ⟶ B} {p : B ⟶ W} {q : T ⟶ U}
    (V : Universal i p q)
    {θ : B ⟶ U} {z : A ⟶ T}

abbrev AtBase (θ : B ⟶ U) (z : A ⟶ T) :=
  Run (variableSquare (i ≫ p)) (variableSquare p) V θ z

theorem on_base (e : z ≫ q = i ≫ θ) : Nonempty (AtBase V θ z) :=
  run (variableSquare (i ≫ p)) (variableSquare p) (j := i) rfl (by simp) V e

theorem at_leaf (J : AtBase V θ z) : i ≫ J.result.value = z :=
  Run.compute (variableSquare (i ≫ p)) (variableSquare p) rfl (by simp) V J

section
variable {X Y D : Ordinary.{u}} {r : X ⟶ W}
    {a : D ⟶ X} {b : Y ⟶ X} {c : D ⟶ A} {d : Y ⟶ B}
    (e : IsPullback a c r (i ≫ p)) (k : IsPullback b d r p)
    {j : D ⟶ Y} (l : j ≫ b = a) (w : j ≫ d = c ≫ i)

include l w in
theorem base_change (J : AtBase V θ z) :
    ∃ J' : Run e k V (d ≫ θ) (c ≫ z),
      J'.result.value = d ≫ J.result.value ∧ j ≫ J'.result.value = c ≫ z := by
  have h : (c ≫ z) ≫ q = j ≫ d ≫ θ := by
    rw [Category.assoc, ← at_leaf V J, ← Category.assoc j, w, Category.assoc]
    rw [show J.result.value ≫ q = θ from Run.output _ _ _ J, Category.assoc]
  obtain ⟨J'⟩ := run e k l w V h
  exact ⟨J', J.natural J' (Category.comp_id r) e.w.symm (Category.comp_id _) k.w.symm
    (Category.comp_id _) rfl rfl, Run.compute e k l w V J'⟩
end

end SquareKit.Cubical.SmoothModes.SectionSpace

namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points Presheaf StageFilling Mixed Decoding
universe u
variable {K : Context.{u}} {A M U : Ordinary.{u}} {p : A ⟶ δ K}
    (P : LocalOperations p) (L : LocalOperations (toUnit U)) {q : M ⟶ U} (Q : LocalOperations q)

include P L Q in
theorem elimination : Nonempty (SectionSpace.Universal (Flat.box p) (Flat.display p) q) := by
  have e : Flat.box p ≫ Flat.display p = raw.map p := leaf_over _
  obtain ⟨g, h⟩ : ∃ g : Composition (Flat.box p ≫ Flat.display p), g.Lawful := by
    rw [e]
    exact ⟨_, lawful P.lawful⟩
  exact SectionSpace.universal (LocalLifting.leaf _) Q h L (filled P.lawful)

theorem eliminate_local {K : Context.{u+1}} {A : Ordinary.{u+1}} {p : A ⟶ δ K}
    (P : LocalOperations p) :
    Nonempty (SectionSpace.Universal (Flat.box p) (Flat.display p) localMap.{u}) :=
  elimination P localUniverse decoderOps

end SquareKit.Cubical.SmoothModes.Flat

namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points Presheaf StageFilling Mixed Decoding SectionSpace
universe u
variable {K L : Context.{u}} {A B T U : Ordinary.{u}} {p : A ⟶ δ K} {r : B ⟶ δ L}
    {m : B ⟶ A} {k : L ⟶ K} (h : IsPullback m r p (delta k))
    {q : T ⟶ U} (V : Universal (box p) (Flat.display p) q)
    {θ : Flat.space p ⟶ U} {z : raw.obj A ⟶ T} (J : AtBase V θ z)

include h in
theorem leaf_square :
    IsPullback (raw.map r) (raw.map m) (delta k) (box p ≫ Flat.display p) := by
  erw [show box p ≫ Flat.display p = raw.map p from leaf_over _]
  exact (raw_square h).flip

theorem specialize :
    ∃ J' : Run (leaf_square h) (Flat.square h).flip V (change h ≫ θ) (raw.map m ≫ z),
      J'.result.value = change h ≫ J.result.value ∧ box r ≫ J'.result.value = raw.map m ≫ z :=
  base_change V (leaf_square h) (Flat.square h).flip (leaf_over _) (onMap_box h.w) J

variable {H : Context.{u}} {C : Ordinary.{u}} {s : C ⟶ δ H}
    {n : C ⟶ B} {l : H ⟶ L} (g : IsPullback n s r (delta l))

abbrev Changed :=
  Run (leaf_square h) (Flat.square h).flip V (change h ≫ θ) (raw.map m ≫ z)

theorem paste_specialize (R : Changed h V (θ := θ) (z := z)) :
    ∀ S : Changed (composite g h) V (θ := θ) (z := z),
      S.result.value = change g ≫ R.result.value := by
  intro S
  have d : raw.map n ≫ raw.map m ≫ z = raw.map (n ≫ m) ≫ z := by
    rw [raw.map_comp, Category.assoc]
  have e : change g ≫ change h ≫ θ = change (composite g h) ≫ θ := by
    rw [change_comp, Category.assoc]
  exact SectionSpace.Run.natural R S (f := delta l) (g := raw.map n) (v := change g)
    rfl (raw_square g).w (raw.map_comp n m).symm (Flat.square g).w (change_comp g h).symm d e
end SquareKit.Cubical.SmoothModes.Flat
