import SquareKit.Internal.SheafFormula
import SquareKit.SheafPredicateTransport

/-! Finite context comparisons for regular logic. The comparison map evaluates
the images of the variable projections. Its invertibility uses just the empty
context and the binary products for context extension. -/
namespace SquareKit.Internal.Regular
open CategoryTheory Limits SheafContexts SheafPredicate
noncomputable section
universe u v v' w w'
variable {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
  {D : Type v'} [SmallCategory D] {K : GrothendieckTopology D}
  {S : Type u} {F P : S → S → Type u}
  (M : Presheaf.Model.{u,v,w} (J := C) F P)
  (hM : ∀ s, Presieve.IsSheaf J (M.carrier s))

def emptyLimit : IsTerminal (context M hM []) := by
  refine IsTerminal.ofUniqueHom (fun _ => ⟨{
    app _ := ↾fun _ {_} i => nomatch i
    naturality := by intro j k f; ext x t i; cases i }⟩) ?_
  intro Y m
  ext j x t i
  cases i

def consLimit (s : S) (Γ : List S) :
    IsLimit (BinaryFan.mk (term M hM (.var (.zero : Var (s :: Γ) s))) (projection M hM)) := by
  refine BinaryFan.IsLimit.mk _ (fun a b => ⟨{
    app j := ↾fun x => Env.extend (a.hom.app j x) (b.hom.app j x)
    naturality := by
      intro j k f
      ext x; funext t i
      cases i with
      | zero => exact NatTrans.naturality_apply a.hom f x
      | succ i => exact congrArg (fun ρ => ρ i) (NatTrans.naturality_apply b.hom f x) }⟩)
    (by intros; rfl) (by intros; rfl) ?_
  intro T a b m ha hb
  ext j x; funext t i
  cases i with
  | zero => exact congrArg (fun f => f.hom.app j x) ha
  | succ i => exact congrArg (fun f => f.hom.app j x i) hb

private theorem product_iso {A : Type*} [Category A] {X Y Z T U : A}
    {a : T ⟶ X} {b : T ⟶ Y} {c : U ⟶ X} {d : U ⟶ Z}
    (l : IsLimit (BinaryFan.mk a b)) (r : IsLimit (BinaryFan.mk c d))
    (f : T ⟶ U) (e : Y ⟶ Z) [IsIso e] (ha : f ≫ c = a) (hb : f ≫ d = b ≫ e) :
    IsIso f := by
  obtain ⟨g, hc, hd⟩ := BinaryFan.IsLimit.lift' l c (d ≫ inv e)
  change g ≫ a = c at hc
  change g ≫ b = _ at hd
  refine ⟨g, BinaryFan.IsLimit.hom_ext l ?_ ?_, BinaryFan.IsLimit.hom_ext r ?_ ?_⟩
  all_goals simp [hc, hd, ha, hb, reassoc_of% hb, reassoc_of% hd]

variable (H : Sheaf J (Type (max u w)) ⥤ Sheaf K (Type (max u w')))

/-- Build contexts before specifying any relations. -/
abbrev reduct : Presheaf.Model.{u,v',w'} (J := D) F P where
  carrier s := (H.obj (sort M hM s)).obj
  arrow f := (H.map (show sort M hM _ ⟶ sort M hM _ from ⟨M.arrow f⟩)).hom

theorem carriers (s : S) : Presieve.IsSheaf K ((reduct M hM H).carrier s) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp (H.obj (sort M hM s)).property

def compare (Γ : List S) :
    H.obj (context M hM Γ) ⟶ context (reduct M hM H) (carriers M hM H) Γ := ⟨{
  app j := ↾fun x {_} i => (H.map (term M hM (.var i))).hom.app j x
  naturality := by
    intro j k f
    ext x s i
    exact NatTrans.naturality_apply (H.map (term M hM (.var i))).hom f x }⟩

theorem compare_projection (Γ : List S) (s : S) :
    compare M hM H (s :: Γ) ≫ projection _ (carriers M hM H) =
      H.map (projection M hM) ≫ compare M hM H Γ := by
  ext j x t i
  exact congrArg (fun f => f.hom.app j x)
    (H.map_comp (projection M hM (s := s)) (term M hM (.var i)))

variable [PreservesFiniteProducts H]

instance compare_isIso (Γ : List S) : IsIso (compare M hM H Γ) := by
  induction Γ with
  | nil =>
    let l := IsTerminal.isTerminalObj H _ (emptyLimit M hM)
    let r := emptyLimit _ (carriers M hM H)
    rw [r.hom_ext (compare M hM H []) (l.uniqueUpToIso r).hom]
    infer_instance
  | cons s Γ ih =>
    apply product_iso (BinaryFan.isLimitMapConeEquiv (isLimitOfPreserves H (consLimit M hM s Γ)))
      (consLimit _ (carriers M hM H) s Γ) _ (compare M hM H Γ)
    · rfl
    · exact compare_projection M hM H Γ s

/-- The product used by relation symbols, bundled in the sheaf category. -/
def pair (s t : S) : context M hM [s,t] ≅ product M hM s t where
  hom := ⟨(pairIso M s t).hom⟩
  inv := ⟨(pairIso M s t).inv⟩
  hom_inv_id := Sheaf.hom_ext (pairIso M s t).hom_inv_id
  inv_hom_id := rfl

def pairComparison (s t : S) :
    H.obj (product M hM s t) ≅ product _ (carriers M hM H) s t :=
  (H.mapIso (pair M hM s t)).symm ≪≫ asIso (compare M hM H [s,t]) ≪≫
    pair _ (carriers M hM H) s t

variable (hR : ∀ {s t} (r : P s t), Presieve.IsSheaf J (M.relation r).toFunctor)

/-- Interpret operations by functoriality and relations on the actual new products. -/
abbrev model : Presheaf.Model.{u,v',w'} (J := D) F P where
  carrier := (reduct M hM H).carrier
  arrow := (reduct M hM H).arrow
  relation {s t} r := (transport H (X := product M hM s t) _ (hR r)).preimage
    (pairComparison M hM H s t).inv.hom

theorem relations [H.PreservesMonomorphisms] {s t} (r : P s t) :
    Presieve.IsSheaf K ((model M hM H hR).relation r).toFunctor :=
  SheafImage.preimage_isSheaf _ (pairComparison M hM H s t).inv
    (transport_closed H _ (hR r))

def contextIso (Γ : List S) : H.obj (context M hM Γ) ≅
    context (model M hM H hR) (carriers M hM H) Γ :=
  show H.obj (context M hM Γ) ≅ context _ (carriers M hM H) Γ from asIso (compare M hM H Γ)

theorem term_compare (a : Term F Γ s) :
    (contextIso M hM H hR Γ).hom ≫ term (model M hM H hR) (carriers M hM H) a =
      H.map (term M hM a) := by
  induction a with
  | var => rfl
  | @app s t f a ih =>
    let g : sort M hM s ⟶ sort M hM t := ⟨M.arrow f⟩
    change (contextIso M hM H hR Γ).hom ≫ term (model M hM H hR) (carriers M hM H) a ≫ H.map g = H.map (term M hM a ≫ g)
    rw [← Category.assoc, ih, H.map_comp]

theorem substitution_compare (σ : Sub F Γ Δ) :
    (contextIso M hM H hR Δ).hom ≫ substitution (model M hM H hR) (carriers M hM H) σ =
      H.map (substitution M hM σ) ≫ (contextIso M hM H hR Γ).hom := by
  ext j x s i
  exact congrArg (fun f => f.hom.app j x) ((term_compare M hM H hR (σ i)).trans
    (H.map_comp (substitution M hM σ) (term M hM (.var i))))

theorem pairTerms_compare (a : Term F Γ s) (b : Term F Γ t) :
    (contextIso M hM H hR Γ).hom ≫ pairTerms (model M hM H hR) (carriers M hM H) a b ≫
      (pairComparison M hM H s t).inv = H.map (pairTerms M hM a b) := by
  apply (cancel_mono (pairComparison M hM H s t).hom).mp
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change _ = H.map (pairTerms M hM a b) ≫ H.map (pair M hM s t).inv ≫ compare M hM H [s,t] ≫ (pair _ (carriers M hM H) s t).hom
  rw [← Category.assoc, ← H.map_comp]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext j
  apply ConcreteCategory.hom_ext
  intro x
  apply Prod.ext
  · exact congrArg (fun f => f.hom.app j x) ((term_compare M hM H hR a).trans
      (H.map_comp (pairTerms M hM a b ≫ (pair M hM s t).inv)
        (term M hM (.var .zero))))
  · exact congrArg (fun f => f.hom.app j x) ((term_compare M hM H hR b).trans
      (H.map_comp (pairTerms M hM a b ≫ (pair M hM s t).inv)
        (term M hM (.var (.succ .zero)))))

end
end SquareKit.Internal.Regular
