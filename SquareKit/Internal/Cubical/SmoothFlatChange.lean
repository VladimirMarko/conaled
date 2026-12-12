import SquareKit.Internal.Cubical.SmoothPathSquare
import SquareKit.Internal.Cubical.SmoothFlatEquivalence
import SquareKit.Internal.Cubical.SmoothInverseChange

/-! The two display squares for a change of crisp context. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points Vertical
universe u
variable {K L : Presheaf.Context.{u}} {A B : Ordinary.{u}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {σ : K ⟶ L} {m : A ⟶ B}
    {a : Bool → (δ K ⟶ A)} {b : Bool → (δ L ⟶ B)}
    (h : IsPullback m p q (StageFilling.delta σ))
    (k : ∀ j, a j ≫ m = StageFilling.delta σ ≫ b j)
    (ha : ∀ j, a j ≫ p = 𝟙 _) (hb : ∀ j, b j ≫ q = 𝟙 _)

include h in
theorem raw_square : IsPullback (raw.map m) (raw.map p) (raw.map q) (StageFilling.delta σ) :=
  IsPullback.of_forall_isPullback_app (fun _ => h.app here)

abbrev change (h : IsPullback m p q (StageFilling.delta σ)) := mapTrees (raw_square h).w

theorem square : IsPullback (change h) (display p) (display q) (StageFilling.delta σ) :=
  mapTrees_pullback (raw_square h)

include k in
theorem change_ends (j) :
    introEnds p a j ≫ change h = StageFilling.delta σ ≫ introEnds q b j := by
  have t : raw.map (a j) ≫ raw.map m = StageFilling.delta σ ≫ raw.map (b j) :=
    congrArg raw.map (k j)
  erw [introEnds, introMap, Category.assoc, change, box, mapTrees_leaf, ← Category.assoc, t, Category.assoc]

abbrev onTarget := pathMap (square h).w (change_ends h k)
abbrev onSource := change (pathMap_square h k ha hb)

include ha hb in
theorem target_square :
    IsPullback (onTarget h k) (target p a) (target q b) (StageFilling.delta σ) :=
  pathMap_square (square h) (change_ends h k) (fun j => intro_over _ (ha j)) (fun j => intro_over _ (hb j))

theorem source_square :
    IsPullback (onSource h k ha hb) (source p a) (source q b) (StageFilling.delta σ) :=
  square (pathMap_square h k ha hb)

theorem path_change :
    (Vertical.eval (pathIso q b).hom).reindex (raw.map (pathMap h.w k)) =
      (Vertical.eval (pathIso p a).hom).post (raw.map m) := by
  rw [path_eval, path_eval]
  exact congrArg onLine (pathMap_eval h.w k (𝟙 _))

include ha hb in
theorem Exchange.restrict_exists (e : Exchange q b) :
    ∃ c : Exchange p a, e.inverse.Restricts c.inverse (onSource h k ha hb) (onTarget h k) := by
  obtain ⟨f, v, o⟩ := VerticalInverse.restrict_exists (source_square h k ha hb) (target_square h k ha hb)
    e.inverse
  refine ⟨⟨f, v, ?_⟩, o⟩
  have t : (box (proj p a) ≫ f) ≫ onTarget h k =
      raw.map (pathMap h.w k) ≫ box (proj q b) ≫ e.forward := by
    erw [Category.assoc, o.forward, ← Category.assoc, box, onSource, change, mapTrees_leaf, Category.assoc]
  have j := (pathMap_eval (square h).w (change_ends h k) (box (proj p a) ≫ f)).symm.trans
    ((congrArg Vertical.eval t).trans (congrArg (fun L => Line.reindex L (raw.map (pathMap h.w k))) e.action))
  have w : (Vertical.eval (box (proj p a) ≫ f)).post (change h) =
      ((Vertical.eval (pathIso p a).hom).post (box p)).post (change h) := by
    rw [j]
    change ((Vertical.eval (pathIso q b).hom).reindex (raw.map (pathMap h.w k))).post (box q) =
      (Vertical.eval (pathIso p a).hom).post (box p ≫ change h)
    rw [path_change h k, box, change, mapTrees_leaf]
    rfl
  apply Line.ext
  intro X I x r
  apply Types.ext_of_isPullback (((square h).app X).app I)
  · exact congrArg (fun L => Line.val L x r) w
  · have u := eval_above (box (proj p a) ≫ f) x r
    have n : (box (proj p a) ≫ f) ≫ target p a = raw.map (proj p a) := by
      rw [Category.assoc, v.over]
      exact leaf_over _
    change _ = (Line.const ((box (proj p a) ≫ f) ≫ target p a)).val x r at u
    rw [n] at u
    exact u.trans (((congrArg (fun g => atLabel g ((Vertical.eval (pathIso p a).hom).val x r))
      (leaf_over (raw.map p))).trans (eval_above (pathIso p a).hom x r)).symm)
end SquareKit.Cubical.SmoothModes.Flat
