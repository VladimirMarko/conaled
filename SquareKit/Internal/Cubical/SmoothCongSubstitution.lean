import SquareKit.Internal.Cubical.SmoothCongEvaluation

/-! Jointly change the endpoint expressions, function words and path
arguments. Retain the two endpoint projections before changing zone. -/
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
    {P : Ends Γ I} {Q : Ends Δ J} {r : Assignment Γ Δ F}
    (G : Diagram Z M) (γ : Valuation Γ M σ ρ) (w : Inputs I G ρ)
    {U : Presheaf.Context.{l+1}} {Y : Ordinary.{l+1}} {π : Y ⟶ δ U}
    (k : U ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k)

theorem Diagram.pair_pre (b : Bool → Term Γ A .crisp .atom) :
    G.pair (precompose M γ k m e) b = k ≫ G.pair γ b := by
  apply ((G.fiber A).first.app here).hom_ext
  · rw [pair_second, Category.assoc, pair_second]
    exact NatTrans.congr_app ((b true).eval_pre M G.ops γ k m e) here
  · rw [pair_first, Category.assoc, pair_first]
    exact NatTrans.congr_app ((b false).eval_pre M G.ops γ k m e) here

theorem Valid.pre (o : Valid G γ w P) :
    Valid G (precompose M γ k m e) (w.pre G π k m) P := by
  intro A i x
  rw [Inputs.pre, Category.assoc, o x, G.pair_pre γ k m e]
  cases i
  · rfl
  · exact (Category.assoc m ρ _).symm.trans (congrArg (· ≫ delta (G.pair γ (P.point x))) e)

variable {M' : D ⥤ Over (δ K)} (a : Sub P Q r) (B₀ : Diagram Z M')
    (η : Valuation Δ M' σ ρ) (v : Inputs J B₀ ρ)

def Sub.act : Inputs I (B₀.pre F) ρ := ⟨fun x => (a.image x).eval B₀ η v⟩

theorem Diagram.pair_subst (r : Assignment Γ Δ F) (b : Bool → Term Γ A .crisp .atom) :
    B₀.pair η (fun j => (b j).subst r) =
      (B₀.pre F).pair (Mapped.act r M' B₀.ops η) b := by
  apply ((B₀.fiber (F.obj A)).first.app here).hom_ext
  · exact (B₀.pair_second η _).trans ((NatTrans.congr_app
      (congrArg Subtype.val ((b true).eval_subst r M' B₀.ops η)) here).trans
        ((B₀.pre F).pair_second _ _).symm)
  · exact (B₀.pair_first η _).trans ((NatTrans.congr_app
      (congrArg Subtype.val ((b false).eval_subst r M' B₀.ops η)) here).trans
        ((B₀.pre F).pair_first _ _).symm)

theorem Sub.valid (o : Valid B₀ η v Q) :
    Valid (B₀.pre F) (Mapped.act r M' B₀.ops η) (a.act B₀ η v) P := by
  intro A i x
  have t := (a.image x).typed B₀ η v Q o
  rw [funext (a.typed x), B₀.pair_subst η r (P.point x)] at t
  exact t

theorem Arg.eval_subst (t : Arg Γ I A i) :
    (t.subst a).eval B₀ η v =
      t.eval (B₀.pre F) (Mapped.act r M' B₀.ops η) (a.act B₀ η v) := by
  induction t with
  | var => rfl
  | refl x =>
    simp only [subst, eval, Diagram.point, Term.eval_subst]
    rfl
  | box t ih => rw [subst, eval, ih]; rfl
  | map f t ih => rw [subst, eval, ih]; rfl

end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong
