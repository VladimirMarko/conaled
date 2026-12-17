import Applications.Matroid.ExchangeSigns
import Applications.Matroid.RescalingStabilizer

/-! # Normalizing a projective representation along paths of label exchanges -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.ExchangeNormalization
open Coefficients Set
variable {E : Type*} {M : _root_.Matroid E} {r : ℕ} {x y z : E}
  {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]

/-- A path remembers the witnessing bases, so it prescribes the same
sequence of coordinate divisions over every coefficient object. -/
inductive Path (M : _root_.Matroid E) : E → E → Type _ where
  | step {x y : E} (B : Set E) (hb : M.IsBase B) (hx : x ∈ B) (hy : y ∉ B)
      (he : M.IsBase (insert y (B \ {x}))) : Path M x y
  | refl (x : E) : Path M x x
  | symm {x y : E} : Path M x y → Path M y x
  | trans {x y z : E} : Path M x y → Path M y z → Path M x z

theorem exists_path (h : component M x = component M y) : Nonempty (Path M x y) := by
  have he : Relation.EqvGen (ExchangePair M) x y := Quotient.exact h
  clear h
  induction he with
  | rel x y h =>
    obtain ⟨B,hb,hx,hy,he⟩ := h
    exact ⟨.step B hb hx hy he⟩
  | refl x => exact ⟨.refl x⟩
  | symm _ _ _ ih => exact ⟨.symm ih.some⟩
  | trans _ _ _ _ _ h₁ h₂ => exact ⟨.trans h₁.some h₂.some⟩

/-- Choose one destination per component. The paths need not lie in a
common forest. -/
structure Choice (M : _root_.Matroid E) (r : ℕ) where
  listing : BasisListing M r
  root : Component M → E
  path : ∀ x, Path M x (root (component M x))

def defaultChoice (M : _root_.Matroid E) [M.Finite] : Choice M M.eRank.toNat where
  listing := (BasisListing.exists_listing M).some
  root := Quotient.out
  path x := (exists_path (Quotient.out_eq (component M x)).symm).some

variable (L : BasisListing M r) (P : StrongCoefficientMatroid F E r)

/-- The common projective scalar cancels in each quotient. -/
def ratio (B C : Set E) : F :=
  Quotient.lift (fun p ↦ p.val (L.tuple C) / p.val (L.tuple B)) (by
    intro p q h
    obtain ⟨u,hu⟩ := h
    change p.val = q.val.scale u at hu
    rw [hu,PluckerCoordinates.scale_apply,PluckerCoordinates.scale_apply,
      mul_div_mul_left _ _ u.ne_zero]) P

theorem ratio_map (f : Hom F G) (B C : Set E) :
    ratio L (StrongCoefficientMatroid.map f P) B C = f (ratio L P B C) := by
  induction P using Quotient.inductionOn with
  | _ p => exact (map_div₀ f.toMonoidWithZeroHom (p.val _) (p.val _)).symm

variable [Finite E]
theorem ratio_ne_zero (hP : P.native = M) {B C : Set E} (hb : M.IsBase B) (hc : M.IsBase C) :
    ratio L P B C ≠ 0 := by
  induction P using Quotient.inductionOn with
  | _ p =>
    have h (A) (ha : M.IsBase A) : p.val (L.tuple A) ≠ 0 := by
      rw [← p.val.isBase_range,L.image ha]
      rw [← hP] at ha
      exact ha
    exact div_ne_zero (h C hc) (h B hb)

theorem ratio_smul (t : E → Fˣ) {B : Set E} (hb : M.IsBase B) (hx : x ∈ B) (hy : y ∉ B)
    (he : M.IsBase (insert y (B \ {x}))) :
    ratio L (t • P) B (insert y (B \ {x})) =
      (t y / t x : Fˣ).val * ratio L P B (insert y (B \ {x})) := by
  have hh := labelProduct_insert t (x := x) (B := B \ {x}) (by simp)
  rw [insert_sdiff_singleton,insert_eq_of_mem hx] at hh
  induction P using Quotient.inductionOn with
  | _ p =>
    let C := insert y (B \ {x})
    change p.val.rescale t (L.tuple C) / p.val.rescale t (L.tuple B) =
      _ * (p.val (L.tuple C) / p.val (L.tuple B))
    rw [PluckerCoordinates.rescale_apply,PluckerCoordinates.rescale_apply,
      ← labelProduct_range t (L.injective he),← labelProduct_range t (L.injective hb),
      L.image he,L.image hb,hh,labelProduct_insert t (fun h ↦ hy h.1),mul_div_mul_comm,
      ← Units.val_div_eq_div_val,mul_div_mul_right_eq_div]

def Path.weight (hP : P.native = M) : {a b : E} → Path M a b → Fˣ
  | _, _, .step _ hb _ _ he => Units.mk0 _ (ratio_ne_zero L P hP hb he)
  | _, _, .refl _ => 1
  | _, _, .symm p => (weight hP p)⁻¹
  | _, _, .trans p q => weight hP p * weight hP q

theorem Path.weight_smul (hP : P.native = M) (t : E → Fˣ) (p : Path M x y) :
    p.weight L (t • P) (by simpa using hP) = t y / t x * p.weight L P hP := by
  induction p with
  | step B hb hx hy he => exact Units.ext (ratio_smul L P t hb hx hy he)
  | refl => simp [weight]
  | symm _ ih => rw [weight,weight,ih,mul_inv,inv_div]
  | trans _ _ ih ik => rw [weight,weight,ih,ik]; rw [mul_mul_mul_comm,mul_comm (_ / _),div_mul_div_cancel]

theorem Path.weight_map (hP : P.native = M) (f : Hom F G) (p : Path M x y) :
    p.weight L (StrongCoefficientMatroid.map f P) (by rw [StrongCoefficientMatroid.native_map,hP]) =
      Units.map f.toMonoidWithZeroHom.toMonoidHom (p.weight L P hP) := by
  induction p with
  | step B hb hx hy he => exact Units.ext (ratio_map L P f _ _)
  | refl => simp [weight]
  | symm _ ih => rw [weight,weight,ih,map_inv]
  | trans _ _ ih ik => rw [weight,weight,ih,ik,map_mul]

omit [Finite E] in
theorem Path.component_eq (p : Path M x y) : component M x = component M y := by
  induction p with
  | step B hb hx hy he => exact component_eq_of_exchange M ⟨B,hb,hx,hy,he⟩
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

open Classical in
/-- At a root use the empty path, even if supplied with a closed walk. -/
def Path.trim (p : Path M x y) : Path M x y :=
  if h : x = y then h ▸ Path.refl x else p

theorem Path.weight_trim (hP : P.native = M) (p : Path M x y) (h : x = y) :
    p.trim.weight L P hP = 1 := by
  subst y
  simp [trim,weight]

variable (c : Choice M r) (hP : P.native = M)

def weights (hP : P.native = M) : E → Fˣ := fun a ↦ (c.path a).trim.weight c.listing P hP

/-- Rescale to make the product of exchange ratios along each selected
path to a root equal to one. -/
def normalize (hP : P.native = M) : StrongCoefficientMatroid F E r := weights P c hP • P

theorem normalize_native : (normalize P c hP).native = M := by simp [normalize,hP]

theorem normalize_map (f : Hom F G) :
    normalize (StrongCoefficientMatroid.map f P) c (by rw [StrongCoefficientMatroid.native_map,hP]) =
      StrongCoefficientMatroid.map f (normalize P c hP) := by
  rw [normalize,normalize,StrongCoefficientMatroid.map_smul]
  exact congrArg (· • StrongCoefficientMatroid.map f P)
    (funext fun a ↦ (c.path a).trim.weight_map c.listing P hP f)

theorem normalize_smul (t : E → Fˣ) :
    normalize (t • P) c (by simpa using hP) = normalize P c hP := by
  let u := fun a ↦ t (c.root (component M a))
  have hu : u • P = P := by
    rw [StrongCoefficientMatroid.smul_eq_iff,hP]
    exact fun _ _ h ↦ congrArg (t ∘ c.root) (component_eq_of_exchange M h)
  have hw : weights (t • P) c (by simpa using hP) * t = weights P c hP * u := by
    funext a
    simp only [weights,Pi.mul_apply,u]
    rw [(c.path a).trim.weight_smul c.listing P hP t,mul_right_comm,div_mul_cancel,mul_comm]
  rw [normalize,normalize,← mul_smul,hw,mul_smul,hu]

theorem normalize_twice :
    normalize (normalize P c hP) c (normalize_native P c hP) = normalize P c hP :=
  normalize_smul P c hP (weights P c hP)

/-- All chosen path products become one, including on singleton components. -/
theorem weights_normalize (a : E) :
    weights (normalize P c hP) c (normalize_native P c hP) a =
      1 := by
  unfold normalize
  change (c.path a).trim.weight _ _ _ = _
  rw [Path.weight_smul c.listing P hP]
  rw [show (c.path a).trim.weight c.listing P hP = weights P c hP a from rfl,div_mul_cancel]
  apply Path.weight_trim
  exact congrArg c.root (c.path a).component_eq

theorem normalized_iff :
    normalize P c hP = P ↔ ∀ x, weights P c hP x = 1 := by
  constructor
  · intro h x
    have hw := weights_normalize P c hP x
    have eq : (⟨P,hP⟩ : {Q : StrongCoefficientMatroid F E r // Q.native = M}) =
        ⟨normalize P c hP,normalize_native P c hP⟩ := Subtype.ext h.symm
    exact (congrArg (fun q ↦ weights q.val c q.property x) eq).trans hw
  intro h
  rw [normalize,show weights P c hP = 1 from funext h,one_smul]

/-- In particular, a forest edge is normalized to one when the chosen
path at x follows this exchange and then the chosen path at y. -/
theorem normalize_step {B : Set E} (hb : M.IsBase B) (hx : x ∈ B) (hy : y ∉ B)
    (he : M.IsBase (insert y (B \ {x})))
    (h : weights P c hP x =
      (Path.step B hb hx hy he).weight c.listing P hP * weights P c hP y) :
    ratio c.listing (normalize P c hP) B (insert y (B \ {x})) = 1 := by
  rw [normalize,ratio_smul _ _ _ hb hx hy he,h]
  let a := (Path.step B hb hx hy he).weight c.listing P hP
  change ((weights P c hP y / (a * weights P c hP y) : Fˣ).val * a.val) = 1
  rw [← Units.val_mul,div_mul_eq_mul_div,mul_comm]
  simp

end Applications.Matroid.ExchangeNormalization
