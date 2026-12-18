import SquareKit.Internal.Cubical.SmoothFlatSource
import SquareKit.Internal.Cubical.SmoothFlatDuplicate
import SquareKit.Internal.Cubical.SmoothDescendedNaturality
import SquareKit.Internal.Cubical.SmoothTreeDisplay

/-! Flat functor and duplicate laws on crisp maps of displays. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory IndexedTree Presheaf Points StageFilling
universe u
variable {K L N : Context.{u}} {A B C : Ordinary.{u}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {r : C ⟶ δ N}
    {x : A ⟶ B} {y : B ⟶ C} {s : K ⟶ L} {t : L ⟶ N}
    (h : x ≫ q = p ≫ delta s) (k : y ≫ r = q ≫ delta t)

theorem onMap_id (p : A ⟶ δ K) :
    onMap (show 𝟙 A ≫ p = p ≫ delta (𝟙 K) by erw [Category.id_comp]) = 𝟙 _ :=
  action_id (p.app here)

theorem onMap_comp :
    onMap (show (x ≫ y) ≫ r = p ≫ delta (s ≫ t) by
      erw [Category.assoc, k, ← Category.assoc, h, Category.assoc]) = onMap h ≫ onMap k :=
  action_comp (atPoint_over h) (atPoint_over k)

private theorem unit_action {U V : Context.{u}} {a : U ⟶ K} {b : V ⟶ L}
    {m : U ⟶ V} (e : m ≫ b = a ≫ s) :
    unitAction a ≫ action (NatTrans.congr_app (action_over e) here) =
      action e ≫ unitAction b := by
  unfold unitAction
  erw [← action_comp, ← action_comp]
  exact mapTrees_congr (congrArg delta (unit_natural e))
    (congrArg delta ((Category.id_comp s).trans (Category.comp_id s).symm))

theorem map_counit_duplicate (P : LocalOperations p) :
    duplicate (p.app here) ≫ onMap ((exit_over P).trans
      (show display p = display p ≫ delta (𝟙 K) from (Category.comp_id _).symm)) = 𝟙 _ := by
  unfold duplicate unitAction onMap
  erw [← action_comp]
  exact (mapTrees_congr (congrArg delta (right_triangle P)) rfl).trans (mapTrees_id _)

theorem duplicate_natural :
    duplicate (p.app here) ≫ onMap (onMap_over h) = onMap h ≫ duplicate (q.app here) :=
  unit_action (atPoint_over h)

theorem duplicate_associative (p : A ⟶ δ K) :
    duplicate (p.app here) ≫ duplicate ((display p).app here) =
      duplicate (p.app here) ≫ onMap ((duplicate_over (p.app here)).trans
        (show display p = display p ≫ delta (𝟙 K) from (Category.comp_id _).symm)) :=
  (unit_action ((unit_over (p.app here)).trans (Category.comp_id _).symm)).symm

/-- Read the naturality path in the direction of Crisp.counit-natural. -/
theorem counit_natural (P : LocalOperations p) (Q : LocalOperations q) :
    ∃ H : Line (space p) B, H.Above q (Line.const (display p ≫ delta s)) ∧
      H.atEnd false = onMap h ≫ exit Q ∧ H.atEnd true = exit P ≫ x ∧
      H.reindex (box p) = Line.const (eval A ≫ x) := by
  obtain ⟨H, a, l, r, e⟩ := exit_natural h P Q
  exact ⟨H.reverse, fun z i => a z (Chain.reverse i), (H.reverse_atEnd false).trans r,
    (H.reverse_atEnd true).trans l, congrArg Line.reverse e⟩

theorem onMap_intro {J : Context.{u}} (z : δ J ⟶ A) :
    introMap p z ≫ onMap h = introMap q (z ≫ x) := by
  unfold introMap
  rw [Category.assoc, onMap_box, raw.map_comp, Category.assoc]

namespace Source
universe v
variable {Γ Δ : Variables.{v}} {J : Context.{u}} {X : Ordinary.{u}}
    {σ : J ⟶ K} {ρ : X ⟶ δ J} {i : Zone} (P : LocalOperations p) (γ : Env Γ p σ ρ)

/-- The map acts on either zone. The function itself is over the crisp base. -/
def Expr.mapValue (z : Expr Γ i .flat) : ValueAt q (σ ≫ s) ρ i .flat :=
  ⟨(z.eval P γ).val ≫ onMap h, by
    erw [Category.assoc, onMap_over, ← Category.assoc, (z.eval P γ).property]
    cases i <;> rfl⟩

theorem Expr.map_box (z : Expr Γ .crisp .atom) :
    ((box z).mapValue h P γ).val = introMap q ((z.eval P γ).val ≫ x) :=
  onMap_intro h _

theorem Expr.map_subst (z : Expr Δ i .flat) (τ : Sub Δ Γ) :
    (z.subst τ).mapValue h P γ = z.mapValue h P (fun x => (τ x).eval P γ) := by
  apply Subtype.ext
  simp only [mapValue, eval_subst]

theorem Expr.map_counit (z : Expr Γ i .flat) :
    ((duplicate z).eval P γ).val ≫ onMap ((exit_over P).trans
      (show display p = display p ≫ delta (𝟙 K) from (Category.comp_id _).symm)) =
      (z.eval P γ).val := by
  simp only [eval]
  erw [Category.assoc, map_counit_duplicate, Category.comp_id]

theorem Expr.map_pre {D : Context.{u}} {Y : Ordinary.{u}} {π : Y ⟶ δ D}
    (j : D ⟶ J) (f : Y ⟶ X) (e : f ≫ ρ = π ≫ delta j) (z : Expr Γ i .flat) :
    (z.mapValue h P (pre γ j f e)).val = change π ρ j f i ≫ (z.mapValue h P γ).val := by
  simp only [mapValue, eval_pre]
  rfl

/-- Keep a single comparison for all valuations and both zones. -/
def naturalLine (Q : LocalOperations q) := (counit_natural h P Q).choose

variable (Q : LocalOperations q)

def Expr.naturality (z : Expr Γ i .flat) :=
  (naturalLine h P Q).reindex (z.eval P γ).val

theorem Expr.naturality_ends (z : Expr Γ i .flat) :
    (z.naturality h P γ Q).Above q (Line.const (baseMapAt σ ρ i ≫ delta s)) ∧
    (z.naturality h P γ Q).atEnd false = (z.mapValue h P γ).val ≫ exit Q ∧
    (z.naturality h P γ Q).atEnd true = (z.counit.eval P γ).val ≫ x := by
  obtain ⟨a, l, r, _⟩ := (counit_natural h P Q).choose_spec
  refine ⟨?_, congrArg ((z.eval P γ).val ≫ ·) l, congrArg ((z.eval P γ).val ≫ ·) r⟩
  have w : (z.eval P γ).val ≫ display p = baseMapAt σ ρ i := (z.eval P γ).property
  rw [← w]
  exact fun {_ _} b j => a (atLabel (z.eval P γ).val b) j

theorem Expr.naturality_box (z : Expr Γ .crisp .atom) :
    z.box.naturality h P γ Q = Line.const ((z.eval P γ).val ≫ x) := by
  have e := (counit_natural h P Q).choose_spec.2.2.2
  refine (congrArg (fun H => Line.reindex H (raw.map (z.eval P γ).val)) e).trans ?_
  exact congrArg Line.const (congrArg (· ≫ x) (raw_eval (z.eval P γ).val))

theorem Expr.naturality_subst (z : Expr Δ i .flat) (τ : Sub Δ Γ) :
    (z.subst τ).naturality h P γ Q = z.naturality h P (fun x => (τ x).eval P γ) Q := by
  simp only [naturality, eval_subst]

theorem Expr.naturality_pre {D : Context.{u}} {Y : Ordinary.{u}} {π : Y ⟶ δ D}
    (j : D ⟶ J) (f : Y ⟶ X) (e : f ≫ ρ = π ≫ delta j) (z : Expr Γ i .flat) :
    z.naturality h P (pre γ j f e) Q = (z.naturality h P γ Q).reindex (change π ρ j f i) := by
  simp only [naturality, eval_pre]
  rfl

end Source
end SquareKit.Cubical.SmoothModes.Flat
