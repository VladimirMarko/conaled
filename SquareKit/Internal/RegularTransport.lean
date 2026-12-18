import SquareKit.Internal.RegularContexts
import SquareKit.Internal.GeometricMorphism

/-! Inverse images preserve regular formulas and valid sequents.
The existential case combines the adjunction with the projection square. -/
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Internal.Regular
open CategoryTheory Limits SheafContexts SheafPredicate
noncomputable section
universe u v v' v'' w w' w''
variable {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
  {D : Type v'} [SmallCategory D] {K : GrothendieckTopology D}
  {E : Type v''} [SmallCategory E] {L : GrothendieckTopology E}
  {S : Type u} {F P : S → S → Type u}
  (M : Presheaf.Model.{u,v,w} (J := C) F P)
  (hM : ∀ s, Presieve.IsSheaf J (M.carrier s))
  (hR : ∀ {s t} (r : P s t), Presieve.IsSheaf J (M.relation r).toFunctor)
  (g : GeometricMorphism (Sheaf K (Type (max u w'))) (Sheaf J (Type (max u w))))

local notation "H" => g.inverseImage
local notation "N" => model M hM H hR
local notation "hN" => carriers M hM H
local notation "e" => contextIso M hM H hR

/-- Compare in the image of the original context. -/
theorem formula_compare (p : Formula F Γ P) :
    transport H (X := context M hM Γ) _ (formula_isSheaf M hM hR p) =
      (formula N hN p).preimage (e Γ).hom.hom := by
  induction p with
  | @atom Γ s t r a b =>
    refine (transport_preimage H _ (hR r) (pairTerms M hM a b)).trans ?_
    rw [← pairTerms_compare M hM H hR a b]
    rfl
  | eq a b =>
    ext U x
    refine (transport_equation H (term M hM a) (term M hM b) _ (equality_isSheaf M hM a b)
      (fun _ _ => Iff.rfl) U x).trans ?_
    rw [← term_compare M hM H hR a, ← term_compare M hM H hR b]
    rfl
  | @conj Γ p q hp hq =>
    refine (transport_inf H (X := context M hM Γ) _ _ (formula_isSheaf M hM hR p)
      (formula_isSheaf M hM hR q)).trans ?_
    rw [hp, hq]
    rfl
  | @ex s Γ p ih =>
    refine (transport_localImage H g.adjunction _ (formula_isSheaf M hM hR p)
      (projection M hM)).trans ?_
    rw [ih]
    exact (SheafImage.beck_chevalley (formula N hN p)
      (IsPullback.of_horiz_isIso (fst := (e (s :: Γ)).hom) (g := (e Γ).hom)
        (snd := g.inverseImage.map (projection M hM)) (f := projection N hN)
        ⟨compare_projection M hM H Γ s⟩)).symm

theorem formula_image (p : Formula F Γ P) :
    formula N hN p =
      (transport H (X := context M hM Γ) _ (formula_isSheaf M hM hR p)).preimage
        (e Γ).inv.hom := by
  rw [formula_compare M hM hR g, ← Subfunctor.preimage_comp,
    show (e Γ).inv.hom ≫ (e Γ).hom.hom = (𝟙 _ : _ ⟶ context N hN Γ).hom from
      congrArg (fun f => f.hom) (e Γ).inv_hom_id]
  rfl

/-- Validity here is semantic inclusion, with no source derivation required. -/
theorem valid {p q : Formula F Γ P} (h : SheafContexts.Valid M hM p q) : SheafContexts.Valid N hN p q := by
  unfold SheafContexts.Valid
  rw [formula_image M hM hR g p, formula_image M hM hR g q]
  intro U x hx
  exact transport_mono H (X := context M hM Γ) (formula_isSheaf M hM hR p)
    (formula_isSheaf M hM hR q) h U hx

theorem formula_identity (p : Formula F Γ P) :
    formula (model M hM (𝟭 _) hR) (carriers M hM (𝟭 _)) p = formula M hM p := by
  exact (formula_compare M hM hR (GeometricMorphism.identity _) p).symm.trans
    (transport_id (X := context M hM Γ) _ (formula_isSheaf M hM hR p))

variable (k : GeometricMorphism (Sheaf L (Type (max u w''))) (Sheaf K (Type (max u w'))))

theorem context_comp (Γ : List S) :
    (contextIso M hM (k.comp g).inverseImage hR Γ).hom =
      k.inverseImage.map (e Γ).hom ≫
        (contextIso N hN k.inverseImage (relations M hM H hR) Γ).hom := by
  ext j x s i
  exact congrArg (fun f => f.hom.app j x)
    (k.inverseImage.map_comp (e Γ).hom (term N hN (.var i)))

private theorem transport_congr (T : Sheaf K (Type w') ⥤ Sheaf L (Type w'')) {X : Sheaf K (Type w')} {A B : Subfunctor X.obj}
    {ha : Closed A} {hb : Closed B} (h : A = B) :
    transport T A ha = transport T B hb := by subst B; rfl

private theorem cancel_preimage {X Y : Sheaf L (Type w'')} (i : X ≅ Y)
    {A B : Subfunctor Y.obj} (h : A.preimage i.hom.hom = B.preimage i.hom.hom) : A = B := by
  have t := congrArg (fun Q => Q.preimage i.inv.hom) h
  rw [← Subfunctor.preimage_comp, ← Subfunctor.preimage_comp,
    show i.inv.hom ≫ i.hom.hom = (𝟙 Y : Y ⟶ Y).hom from congrArg (fun f => f.hom) i.inv_hom_id] at t
  exact t

theorem formula_comp (p : Formula F Γ P) :
    formula (model M hM (k.comp g).inverseImage hR) (carriers M hM (k.comp g).inverseImage) p =
      formula (model N hN k.inverseImage (relations M hM H hR)) (carriers N hN k.inverseImage) p := by
  apply cancel_preimage (contextIso M hM (k.comp g).inverseImage hR Γ)
  rw [← formula_compare M hM hR (k.comp g), context_comp]
  refine (transport_comp H k.inverseImage (X := context M hM Γ) _
    (formula_isSheaf M hM hR p)).trans ?_
  have hp := formula_compare M hM hR g p
  have hq := formula_compare N hN (relations M hM H hR) k p
  refine (transport_congr k.inverseImage (X := g.inverseImage.obj (context M hM Γ))
    (hb := SheafImage.preimage_isSheaf _ (e Γ).hom
      (formula_isSheaf N hN (relations M hM H hR) p)) hp).trans ?_
  refine (transport_preimage k.inverseImage _ (formula_isSheaf N hN (relations M hM H hR) p) (e Γ).hom).trans ?_
  rw [hq]
  rfl

end
end SquareKit.Internal.Regular
