import SquareKit.Internal.Cubical.SmoothCongValues

/-! Evaluate an argument in its own zone. The ordinary projection must
factor through the crisp pair specified by the source expressions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Crisp.Syntax.PathCode
universe u v w l
variable {C D : Type v} [Category.{w} C] [Category.{w} D]
    {Γ : C → Variables.{u}} {Δ : D → Variables.{u}} {I : Slots.{u} C} {J : Slots.{u} D}
    {A B : C} {i : Zone} {F : C ⥤ D}
    {K L : Presheaf.Context.{l+1}} {X : Ordinary.{l+1}} {σ : L ⟶ K} {ρ : X ⟶ δ L}
    {T : Crisp.FlatCodes.{l+1}} {N : Crisp.Syntax.PathCode T}
    {E : N.InductionAt} {H : N.Decoder E} {Z : Leaf H}
    {M : C ⥤ Over (δ K)}
    (G : Diagram Z M) (γ : Valuation Γ M σ ρ)

structure Inputs (I : Slots.{u} C) (G : Diagram Z M) (ρ : X ⟶ δ L) where
  val : ∀ {A i}, I A i → (domain ρ i ⟶ G.carrier A i)

variable (w : Inputs I G ρ) (P : Ends Γ I)
def Valid : Prop :=
  ∀ {A i} (x : I A i), w.val x ≫ G.base A i = baseMapAt (G.pair γ (P.point x)) ρ i

def Arg.eval {A i} : Arg Γ I A i → (domain ρ i ⟶ G.carrier A i)
  | .var x => w.val x
  | .refl x => delta (G.point γ x) ≫ (G.fiber _).M.reflPath
  | .box t => ρ ≫ introMap (proj (G.fiber _).t (G.fiber _).ends) (eval t)
  | .map f t => eval t ≫ G.move f _

theorem Arg.typed (o : Valid G γ w P) (t : Arg Γ I A i) :
    t.eval G γ w ≫ G.base A i = baseMapAt (G.pair γ (t.endAt P)) ρ i := by
  induction t with
  | var x => exact o x
  | @refl A x =>
    change (delta (G.point γ x) ≫ (G.fiber A).M.reflPath) ≫ proj _ _ =
      delta (G.pair γ (fun _ => x))
    rw [Category.assoc, (G.fiber A).M.refl_over, ← G.pair_refl γ x]
    rfl
  | @box A t ih =>
    have h : t.eval G γ w ≫ proj (G.fiber A).t (G.fiber A).ends =
        delta (G.pair γ (t.endAt P)) := ih
    exact (Category.assoc _ _ _).trans (congrArg (ρ ≫ ·) (box_over _ h))
  | @map A B i f t ih =>
    rw [eval, Category.assoc, Diagram.move_over, ← Category.assoc, ih]
    change _ = baseMapAt (G.pair γ (fun j => (t.endAt P j).apply f)) ρ i
    rw [← G.pair_map γ (t.endAt P) f]
    cases i <;> rfl

theorem Arg.box_map (f : A ⟶ B) (t : Arg Γ I A .crisp) :
    (t.box.map f).eval G γ w = (t.map f).box.eval G γ w :=
  (Category.assoc _ _ _).trans (congrArg (ρ ≫ ·)
    (onMap_intro (pathMap_over (G.action f).base (G.action f).ends) _))

variable {U : Presheaf.Context.{l+1}} {Y : Ordinary.{l+1}} {π : Y ⟶ δ U}
    (k : U ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k)

def Inputs.pre (π : Y ⟶ δ U) (k : U ⟶ L) (m : Y ⟶ X) : Inputs I G π :=
  ⟨fun {_ i} x => Source.change π ρ k m i ≫ w.val x⟩

theorem Arg.eval_pre (t : Arg Γ I A i) :
    t.eval G (precompose M γ k m e) (w.pre G π k m) =
      Source.change π ρ k m i ≫ t.eval G γ w := by
  induction t with
  | var => rfl
  | refl x =>
    have h := NatTrans.congr_app (x.eval_pre M G.ops γ k m e) here
    unfold eval Diagram.point
    rw [h]
    rfl
  | box t ih =>
    simp only [eval, ih]
    erw [← Category.assoc m, e, Category.assoc, introMap, raw.map_comp, Category.assoc]
    rfl
  | map f t ih => rw [eval, ih, eval, Category.assoc]

end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong
