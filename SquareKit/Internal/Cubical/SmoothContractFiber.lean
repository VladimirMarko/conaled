import SquareKit.Internal.Cubical.SmoothDisplayedFiber
import SquareKit.Internal.Cubical.SmoothEnds

/-! Extend complete fiber elements, then use both endpoints of the cylinder to contract. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.DisplayedFiber
open CategoryTheory Limits IndexedTree Box PathStart
universe u
variable {W T A P : Ordinary.{u}} {a : A ⟶ W} {t : T ⟶ W} {e : T ⟶ A} (h : e ≫ a = t)
    {F : FiberExtension a e (Extent.top W)} (hF : F.Lawful)

include hF in
theorem extend {φ : Extent P} {b : P ⟶ A} {m : φ.part ⟶ total h} (j : m ≫ target h = φ.incl ≫ b) :
    ∃ z : P ⟶ total h, z ≫ target h = b ∧ φ.incl ≫ z = m := by
  let d : PartialFiber a e φ := {
    b := b
    y := m ≫ source h
    path := (family h).line m
    above := by
      have w : ((family h).line m).Above a (Line.const (m ≫ (family h).display ≫ pullback.snd t a ≫ a)) :=
        (family h).line_above m
      rw [← Category.assoc (family h).display, ← Category.assoc m, j, Category.assoc] at w
      exact @w
    start := (congrArg (m ≫ ·) (start h)).trans (Category.assoc _ _ _).symm
    finish := (congrArg (m ≫ ·) (finish h)).trans j }
  have u : ((Extent.top W).reindex (d.b ≫ a)).Full := fun _ => rfl
  obtain ⟨z, l, r, k⟩ := realize h (F.lift d u) b (F.path d u) (hF.above d u)
    (hF.start d u) (hF.finish d u)
  refine ⟨z, r, ext h ?_ ?_ ?_⟩
  · rw [Category.assoc, l]
    exact hF.lift_face d u
  · rw [Category.assoc, r, j]
  · rw [Vertical.Along.line_pre, k]
    exact hF.path_face d u

include hF in
theorem contract {c : A ⟶ total h} (hc : c ≫ target h = 𝟙 _) :
    ∃ K : Line (total h) (total h), K.Above (target h) (Line.const (target h)) ∧
      K.atEnd false = target h ≫ c ∧ K.atEnd true = 𝟙 _ := by
  let u : Bool → (total h ⟶ total h) := Bool.rec (target h ≫ c) (𝟙 _)
  let b := parameter (Extent.top (total h)) ≫ target h
  have w : Ends.atEnds u ≫ target h = (edge (total h)).incl ≫ b := by
    apply (cancel_epi (Ends.boundary _)).mp
    apply Ends.hom_ext
    intro i
    change Ends.insert _ i ≫ Ends.atEnds u ≫ target h = Ends.insert _ i ≫ _ ≫ b
    rw [← Category.assoc, Ends.insert_atEnds]
    change u i ≫ target h = target h
    cases i
    · change (target h ≫ c) ≫ _ = _
      rw [Category.assoc, hc, Category.comp_id]
    · exact Category.id_comp _
  obtain ⟨z, l, r⟩ := extend h hF w
  have j (i) : (Line.fromTrace z).atEnd i = u i :=
    (congrArg (Ends.insert _ i ≫ ·) r).trans (Ends.insert_atEnds u i)
  refine ⟨Line.fromTrace z, ?_, j false, j true⟩
  intro X I x s
  exact congrArg (fun f : cylinder (total h) ⟶ A => atLabel f (X := X) (I := I) ⟨x, rfl, s⟩) l
end SquareKit.Cubical.SmoothModes.DisplayedFiber
