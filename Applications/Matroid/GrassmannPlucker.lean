import Applications.Matroid.Coefficients
import Applications.Matroid.Presentations
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Set
import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Algebra.BigOperators.Fin

/-! # Grassmann–Plücker coordinates over tracts

Coordinates are indexed by ordered tuples on a fixed ground. Rank zero has one
empty coordinate and no positive-rank relations. Repeated-label vanishing is
separate from skew symmetry, including in characteristic two.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Applications.Matroid
open Coefficients
open scoped BigOperators

variable (F E : Type*) [CommGroupWithZero F] [NullRelation F] [Tract F]

/-- Nonzero alternating coordinates, before imposing GP relations. -/
structure PluckerCoordinates (r : ℕ) where
  toFun : (Fin r → E) → F
  nonzero : ∃ x, toFun x ≠ 0
  repeated : ∀ x i j, i ≠ j → x i = x j → toFun x = 0
  swap : ∀ x i j, i ≠ j →
    toFun (x ∘ Equiv.swap i j) = Tract.epsilon * toFun x

namespace PluckerCoordinates
variable {F E} {r : ℕ}

instance : CoeFun (PluckerCoordinates F E r) (fun _ => (Fin r → E) → F) := ⟨toFun⟩

@[ext] theorem ext {p q : PluckerCoordinates F E r} (h : ∀ x, p x = q x) : p = q := by
  cases p; cases q
  congr 1
  exact funext h

 theorem injective_of_ne_zero (p : PluckerCoordinates F E r) {x : Fin r → E}
    (hx : p x ≠ 0) : Function.Injective x := by
  intro i j hij
  by_contra hne
  exact hx (p.repeated x i j hne hij)

 theorem rank_le_card [Fintype E] (p : PluckerCoordinates F E r) : r ≤ Fintype.card E := by
  obtain ⟨x,hx⟩ := p.nonzero
  simpa using Fintype.card_le_of_injective x (p.injective_of_ne_zero hx)

/-- Bases are observed from nonzero tuple coordinates, with no chosen native matroid. -/
def IsBase (p : PluckerCoordinates F E r) (B : Set E) : Prop :=
  ∃ x, Set.range x = B ∧ p x ≠ 0

 theorem exists_base (p : PluckerCoordinates F E r) : ∃ B, p.IsBase B := by
  obtain ⟨x,hx⟩ := p.nonzero
  exact ⟨Set.range x, x, rfl, hx⟩

theorem range_delete {n : ℕ} {x : Fin (n+1) → E} (hx : Function.Injective x)
    (i : Fin (n+1)) : Set.range (x ∘ i.succAbove) = Set.range x \ {x i} := by
  ext a
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨⟨i.succAbove j,rfl⟩, fun h => Fin.succAbove_ne i j (hx h)⟩
  · rintro ⟨⟨j,rfl⟩,hj⟩
    have hji : j ≠ i := fun h => hj (congrArg x h)
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hji
    exact ⟨k,congrArg x hk⟩

theorem nonzero_perm (p : PluckerCoordinates F E r) (σ : Equiv.Perm (Fin r))
    (x : Fin r → E) : p (x ∘ σ) ≠ 0 ↔ p x ≠ 0 := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap σ i j hij ih =>
    change p ((x ∘ σ) ∘ Equiv.swap i j) ≠ 0 ↔ p x ≠ 0
    rw [p.swap _ i j hij, mul_ne_zero_iff]
    exact (and_iff_right (Tract.epsilon_ne_zero (F := F))).trans ih

 theorem nonzero_of_range_eq (p : PluckerCoordinates F E r) {x y : Fin r → E}
    (hx : Function.Injective x) (hy : p y ≠ 0) (h : Set.range x = Set.range y) : p x ≠ 0 := by
  let σ : Equiv.Perm (Fin r) :=
    ((Equiv.ofInjective x hx).trans (Set.equivOfEq h)).trans
      (Equiv.ofInjective y (p.injective_of_ne_zero hy)).symm
  have he : y ∘ σ = x := by
    funext i
    exact Equiv.apply_ofInjective_symm (p.injective_of_ne_zero hy) _
  rw [← he]
  exact (p.nonzero_perm σ y).mpr hy

 theorem isBase_range_iff (p : PluckerCoordinates F E r) {x : Fin r → E}
    (hx : Function.Injective x) : p.IsBase (Set.range x) ↔ p x ≠ 0 := by
  constructor
  · rintro ⟨y,hy,hp⟩
    exact p.nonzero_of_range_eq hx hp hy.symm
  · intro hp; exact ⟨x,rfl,hp⟩

 theorem IsBase.ncard {p : PluckerCoordinates F E r} {B : Set E} (hB : p.IsBase B) :
    B.ncard = r := by
  obtain ⟨x,rfl,hx⟩ := hB
  simpa using Set.ncard_range_of_injective (p.injective_of_ne_zero hx)

/-- A tuple whose range is a basis has no repeated labels, by basis cardinality. -/
theorem injective_of_isBase_range (p : PluckerCoordinates F E r) {x : Fin r → E}
    (hx : p.IsBase (Set.range x)) : Function.Injective x := by
  classical
  let := (Set.finite_range x).fintype
  have hc : Fintype.card (Fin r) = Fintype.card (Set.range x) := by
    simpa only [Set.ncard, ← Set.coe_fintypeCard, ENat.toNat_natCast, Fintype.card_fin]
      using hx.ncard.symm
  have hi := ((Fintype.bijective_iff_surjective_and_card (Set.rangeFactorization x)).mpr
    ⟨Set.rangeFactorization_surjective, hc⟩).injective
  exact fun _ _ h => hi (Subtype.ext h)

 theorem isBase_range (p : PluckerCoordinates F E r) (x : Fin r → E) :
    p.IsBase (Set.range x) ↔ p x ≠ 0 := by
  constructor
  · intro hx
    exact (p.isBase_range_iff (p.injective_of_isBase_range hx)).mp hx
  · intro hx; exact ⟨x,rfl,hx⟩

/-- Pointwise coefficient change retains every nonzero coordinate. -/
noncomputable def map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (p : PluckerCoordinates F E r) : PluckerCoordinates G E r where
  toFun x := f (p x)
  nonzero := p.nonzero.imp fun x hx => by simpa using hx
  repeated x i j hij hx := by rw [p.repeated x i j hij hx, f.map_zero]
  swap x i j hij := by rw [p.swap x i j hij, f.map_mul, f.map_epsilon]

@[simp] theorem map_apply {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (p : PluckerCoordinates F E r) (x : Fin r → E) :
    p.map f x = f (p x) := rfl

@[simp] theorem map_id (p : PluckerCoordinates F E r) : p.map (Coefficients.Hom.id F) = p := by
  ext; rfl

 theorem map_comp {G H : Type*} [CommGroupWithZero G] [CommGroupWithZero H]
    [NullRelation G] [NullRelation H] [Tract G] [Tract H]
    (g : Coefficients.Hom G H) (f : Coefficients.Hom F G) (p : PluckerCoordinates F E r) :
    p.map (g.comp f) = (p.map f).map g := by ext; rfl

@[simp] theorem map_isBase {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (p : PluckerCoordinates F E r) (B : Set E) :
    (p.map f).IsBase B ↔ p.IsBase B := by simp [IsBase]

/-- Relabelling acts on the fixed ground without choosing an ambient order. -/
noncomputable def relabel {D : Type*} (e : E ≃ D) (p : PluckerCoordinates F E r) :
    PluckerCoordinates F D r where
  toFun x := p (e.symm ∘ x)
  nonzero := by
    obtain ⟨x,hx⟩ := p.nonzero
    exact ⟨e ∘ x, by simpa [Function.comp_def] using hx⟩
  repeated x i j hij hx := p.repeated _ i j hij (congrArg e.symm hx)
  swap x i j hij := by
    simpa only [Function.comp_def] using p.swap (e.symm ∘ x) i j hij

@[simp] theorem relabel_apply {D : Type*} (e : E ≃ D) (p : PluckerCoordinates F E r)
    (x : Fin r → D) : p.relabel e x = p (e.symm ∘ x) := rfl

@[simp] theorem relabel_refl (p : PluckerCoordinates F E r) : p.relabel (Equiv.refl E) = p := by
  ext; rfl

 theorem relabel_trans {D H : Type*} (e : E ≃ D) (d : D ≃ H)
    (p : PluckerCoordinates F E r) : p.relabel (e.trans d) = (p.relabel e).relabel d := by
  ext; rfl

 theorem map_relabel {G D : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (e : E ≃ D) (p : PluckerCoordinates F E r) :
    (p.relabel e).map f = (p.map f).relabel e := by ext; rfl

/-- Change a rank index along an equality, hiding the tuple cast from clients. -/
def castRank {s : ℕ} (h : r = s) (p : PluckerCoordinates F E r) : PluckerCoordinates F E s :=
  h ▸ p

@[simp] theorem castRank_refl (p : PluckerCoordinates F E r) : p.castRank rfl = p := rfl

 theorem castRank_apply {s : ℕ} (h : r = s) (p : PluckerCoordinates F E r)
    (x : Fin s → E) : p.castRank h x = p (fun i => x (Fin.cast h i)) := by subst s; rfl

/-- The signed summands of a rank `n+1` relation. -/
noncomputable def relationTerms {n : ℕ} (p : PluckerCoordinates F E (n+1))
    (x : Fin (n+2) → E) (y : Fin n → E) (k : Fin (n+2)) : F :=
  Tract.epsilon ^ (k.val+1) * p (x ∘ k.succAbove) * p (Fin.cons (x k) y)

/-- All GP relations; rank zero is the empty set of positive-rank obligations. -/
def Strong : {r : ℕ} → PluckerCoordinates F E r → Prop
  | 0, _ => True
  | _+1, p => ∀ x y, NullFamily (p.relationTerms x y)

/-- Three-term relations retain the exact set-difference indexing convention. -/
def ThreeTerm : {r : ℕ} → PluckerCoordinates F E r → Prop
  | 0, _ => True
  | _+1, p => ∀ x y, (Set.range x \ Set.range y).ncard = 3 →
      NullFamily (p.relationTerms x y)

/-- Weak GP explicitly requires basis exchange for the same coordinate support. -/
def Weak (p : PluckerCoordinates F E r) : Prop :=
  _root_.Matroid.ExchangeProperty p.IsBase ∧ p.ThreeTerm

 theorem strong_threeTerm (p : PluckerCoordinates F E r) (hp : p.Strong) : p.ThreeTerm := by
  cases r with
  | zero => trivial
  | succ n => exact fun x y _ => hp x y

theorem relationTerms_map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) {n : ℕ} (p : PluckerCoordinates F E (n+1))
    (x : Fin (n+2) → E) (y : Fin n → E) (k : Fin (n+2)) :
    (p.map f).relationTerms x y k = f (p.relationTerms x y k) := by
  simp [relationTerms, f.map_epsilon]

theorem relationTerms_relabel {D : Type*} (e : E ≃ D) {n : ℕ}
    (p : PluckerCoordinates F E (n+1)) (x : Fin (n+2) → D) (y : Fin n → D)
    (k : Fin (n+2)) : (p.relabel e).relationTerms x y k =
      p.relationTerms (e.symm ∘ x) (e.symm ∘ y) k := by
  simp only [relationTerms, relabel_apply, Fin.comp_cons, Function.comp_assoc]
  rfl

 theorem Strong.relabel {D : Type*} (e : E ≃ D) {p : PluckerCoordinates F E r}
    (hp : p.Strong) : (p.relabel e).Strong := by
  cases r with
  | zero => trivial
  | succ n =>
    intro x y
    rw [show (p.relabel e).relationTerms x y =
      p.relationTerms (e.symm ∘ x) (e.symm ∘ y) from
      funext (fun k => relationTerms_relabel e p x y k)]
    exact hp (e.symm ∘ x) (e.symm ∘ y)

 theorem Strong.map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    {p : PluckerCoordinates F E r} (hp : p.Strong) (f : Coefficients.Hom F G) :
    (p.map f).Strong := by
  cases r with
  | zero => trivial
  | succ n =>
    intro x y
    have h := f.map_family (hp x y)
    simpa only [Function.comp_def, ← relationTerms_map] using h

 theorem ThreeTerm.map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    {p : PluckerCoordinates F E r} (hp : p.ThreeTerm) (f : Coefficients.Hom F G) :
    (p.map f).ThreeTerm := by
  cases r with
  | zero => trivial
  | succ n =>
    intro x y hxy
    have h := f.map_family (hp x y hxy)
    simpa only [Function.comp_def, ← relationTerms_map] using h

 theorem Weak.map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    {p : PluckerCoordinates F E r} (hp : p.Weak) (f : Coefficients.Hom F G) :
    (p.map f).Weak := by
  refine ⟨?_, hp.2.map f⟩
  simpa only [_root_.Matroid.ExchangeProperty, map_isBase] using hp.1

/-- Exchange one prescribed label using only its single indexed relation. -/
theorem exchange_of_null {n : ℕ} (p : PluckerCoordinates F E (n+1))
    {v w : Fin (n+1) → E} (hv : p v ≠ 0) (hw : p w ≠ 0) (i : Fin (n+1))
    (hb : v i ∉ Set.range w)
    (hnull : NullFamily (p.relationTerms (Fin.cons (v i) w) (v ∘ i.succAbove))) :
    ∃ e ∈ Set.range w \ Set.range v, p.IsBase (insert e (Set.range v \ {v i})) := by
  let y : Fin n → E := v ∘ i.succAbove
  let x : Fin (n+2) → E := Fin.cons (v i) w
  have hvinj := p.injective_of_ne_zero hv
  have hyrange : Set.range y = Set.range v \ {v i} := range_delete hvinj i
  have hyinj : Function.Injective y := hvinj.comp Fin.succAbove_right_injective
  have hvi : v i ∉ Set.range y := by rw [hyrange]; simp
  have hvrange : Set.range (Fin.cons (v i) y) = Set.range v := by
    rw [Fin.range_cons, hyrange, Set.insert_sdiff_singleton]
    exact Set.insert_eq_of_mem ⟨i,rfl⟩
  have hv' : p (Fin.cons (v i) y) ≠ 0 :=
    p.nonzero_of_range_eq (Fin.cons_injective_of_injective hvi hyinj) hv hvrange
  have hzero : p.relationTerms x y 0 ≠ 0 := by
    simpa [relationTerms, x, Function.comp_def] using
      mul_ne_zero (mul_ne_zero (Tract.epsilon_ne_zero (F := F)) hw) hv'
  obtain ⟨k,hk,hterm⟩ := Tract.exists_other_nonzero hnull 0 hzero
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
  have hnew : p (Fin.cons (w j) y) ≠ 0 := by
    exact (mul_ne_zero_iff.mp hterm).2
  have hwjy : w j ∉ Set.range y :=
    (Fin.cons_injective_iff.mp (p.injective_of_ne_zero hnew)).1
  have hwj : w j ∉ Set.range v := by
    intro hjv
    apply hwjy
    rw [hyrange]
    exact ⟨hjv, fun he => hb ⟨j,he⟩⟩
  refine ⟨w j, ⟨⟨j,rfl⟩, hwj⟩, Fin.cons (w j) y, ?_, hnew⟩
  rw [Fin.range_cons, hyrange]

/-- Full GP relations imply basis exchange at tract strength. -/
theorem Strong.exchange {p : PluckerCoordinates F E r} (hp : p.Strong) :
    _root_.Matroid.ExchangeProperty p.IsBase := by
  classical
  cases r with
  | zero =>
    rintro B C ⟨x,rfl,_⟩ _ a ⟨⟨i,_⟩,_⟩
    exact Fin.elim0 i
  | succ n =>
    rintro B C ⟨v,rfl,hv⟩ ⟨w,rfl,hw⟩ b ⟨⟨i,rfl⟩,hb⟩
    exact p.exchange_of_null hv hw i hb (hp _ _)

 theorem Strong.weak {p : PluckerCoordinates F E r} (hp : p.Strong) : p.Weak :=
  ⟨hp.exchange, p.strong_threeTerm hp⟩

/-- Native finite bases, derived from a weak GP witness. -/
noncomputable def basisPresentation [Finite E] (p : PluckerCoordinates F E r) (hp : p.Weak) :
    BasisPresentation E where
  ground := Set.univ
  finite_ground := Set.toFinite _
  IsBase := p.IsBase
  exists_base := p.exists_base
  exchange := hp.1
  subset_ground _ _ := Set.subset_univ _

noncomputable def native [Finite E] (p : PluckerCoordinates F E r) (hp : p.Weak) :
    _root_.Matroid E := (p.basisPresentation hp).matroid

instance native_finite [Finite E] (p : PluckerCoordinates F E r) (hp : p.Weak) :
    (p.native hp).Finite := inferInstanceAs (p.basisPresentation hp).matroid.Finite

@[simp] theorem native_ground [Finite E] (p : PluckerCoordinates F E r) (hp : p.Weak) :
    (p.native hp).E = Set.univ := rfl

@[simp] theorem native_isBase [Finite E] (p : PluckerCoordinates F E r) (hp : p.Weak) (B : Set E) :
    (p.native hp).IsBase B ↔ p.IsBase B := Iff.rfl

 theorem native_indep [Finite E] (p : PluckerCoordinates F E r) (hp : p.Weak) (I : Set E) :
    (p.native hp).Indep I ↔ ∃ B, p.IsBase B ∧ I ⊆ B := (p.native hp).indep_iff

/-- Global scaling is distinct from changing each labelled coordinate separately. -/
noncomputable def scale (u : Fˣ) (p : PluckerCoordinates F E r) : PluckerCoordinates F E r where
  toFun x := (u : F) * p x
  nonzero := p.nonzero.imp fun x hx => mul_ne_zero u.ne_zero hx
  repeated x i j hij hx := by rw [p.repeated x i j hij hx, mul_zero]
  swap x i j hij := by rw [p.swap x i j hij]; ac_rfl

@[simp] theorem scale_apply (u : Fˣ) (p : PluckerCoordinates F E r) (x : Fin r → E) :
    p.scale u x = (u : F) * p x := rfl

@[simp] theorem scale_one (p : PluckerCoordinates F E r) : p.scale 1 = p := by ext; simp

 theorem scale_mul (u v : Fˣ) (p : PluckerCoordinates F E r) :
    p.scale (u*v) = (p.scale v).scale u := by ext; simp [mul_assoc]

@[simp] theorem scale_isBase (u : Fˣ) (p : PluckerCoordinates F E r) (B : Set E) :
    (p.scale u).IsBase B ↔ p.IsBase B := by simp [IsBase, u.ne_zero]

 theorem relationTerms_scale {n : ℕ} (u : Fˣ) (p : PluckerCoordinates F E (n+1))
    (x : Fin (n+2) → E) (y : Fin n → E) (k : Fin (n+2)) :
    (p.scale u).relationTerms x y k = ((u*u : Fˣ) : F) * p.relationTerms x y k := by
  simp only [relationTerms, scale_apply, Units.val_mul]
  ac_rfl

 theorem Strong.scale {p : PluckerCoordinates F E r} (hp : p.Strong) (u : Fˣ) :
    (p.scale u).Strong := by
  cases r with
  | zero => trivial
  | succ n =>
    intro x y
    have h := Tract.scale (u*u) (hp x y)
    simpa only [NullFamily, Multiset.map_map, Function.comp_def, ← relationTerms_scale] using h

 theorem ThreeTerm.scale {p : PluckerCoordinates F E r} (hp : p.ThreeTerm) (u : Fˣ) :
    (p.scale u).ThreeTerm := by
  cases r with
  | zero => trivial
  | succ n =>
    intro x y hxy
    have h := Tract.scale (u*u) (hp x y hxy)
    simpa only [NullFamily, Multiset.map_map, Function.comp_def, ← relationTerms_scale] using h

 theorem Weak.scale {p : PluckerCoordinates F E r} (hp : p.Weak) (u : Fˣ) :
    (p.scale u).Weak := by
  refine ⟨?_, hp.2.scale u⟩
  simpa only [_root_.Matroid.ExchangeProperty, scale_isBase] using hp.1

/-- Independent label rescaling is an action, not projective equality. -/
noncomputable def rescale (t : E → Fˣ) (p : PluckerCoordinates F E r) :
    PluckerCoordinates F E r where
  toFun x := ((∏ i, t (x i) : Fˣ) : F) * p x
  nonzero := p.nonzero.imp fun x hx => mul_ne_zero (Units.ne_zero _) hx
  repeated x i j hij hx := by rw [p.repeated x i j hij hx, mul_zero]
  swap x i j hij := by
    change ((∏ k, t (x (Equiv.swap i j k)) : Fˣ) : F) * p (x ∘ Equiv.swap i j) = _
    have he := Equiv.prod_comp (Equiv.swap i j) (fun k => t (x k))
    rw [he, p.swap x i j hij]
    ac_rfl

@[simp] theorem rescale_apply (t : E → Fˣ) (p : PluckerCoordinates F E r) (x : Fin r → E) :
    p.rescale t x = ((∏ i, t (x i) : Fˣ) : F) * p x := rfl

@[simp] theorem rescale_one (p : PluckerCoordinates F E r) : p.rescale (fun _ => 1) = p := by
  ext; simp

 theorem rescale_mul (s t : E → Fˣ) (p : PluckerCoordinates F E r) :
    p.rescale (fun e => s e * t e) = (p.rescale t).rescale s := by
  ext; simp [Finset.prod_mul_distrib, mul_assoc]

 theorem relationTerms_rescale {n : ℕ} (t : E → Fˣ) (p : PluckerCoordinates F E (n+1))
    (x : Fin (n+2) → E) (y : Fin n → E) (k : Fin (n+2)) :
    (p.rescale t).relationTerms x y k =
      (((∏ i, t (x i)) * (∏ j, t (y j)) : Fˣ) : F) * p.relationTerms x y k := by
  have he : (∏ i : Fin (n+1), t ((Fin.cons (x k) y : Fin (n+1) → E) i)) = t (x k) * ∏ j, t (y j) := by
    rw [Fin.prod_univ_succ]
    rfl
  rw [relationTerms, rescale_apply, rescale_apply,
    Fin.prod_univ_succAbove (fun i => t (x i)) k, he]
  simp only [Function.comp_apply, Units.val_mul, relationTerms]
  ac_rfl

 theorem Strong.rescale {p : PluckerCoordinates F E r} (hp : p.Strong) (t : E → Fˣ) :
    (p.rescale t).Strong := by
  cases r with
  | zero => trivial
  | succ n =>
    intro x y
    have h := Tract.scale ((∏ i, t (x i)) * (∏ j, t (y j))) (hp x y)
    simpa only [NullFamily, Multiset.map_map, Function.comp_def, ← relationTerms_rescale] using h

/-- The unique normalized rank-zero coordinate, also on an empty ground. -/
noncomputable def rankZero : PluckerCoordinates F E 0 where
  toFun _ := 1
  nonzero := ⟨Fin.elim0, one_ne_zero⟩
  repeated _ i := Fin.elim0 i
  swap _ i := Fin.elim0 i

 theorem rankZero_strong : (rankZero (F := F) (E := E)).Strong := True.intro

/-- Rank-one coordinates directly from a nonzero labelled family. -/
noncomputable def rankOne (f : E → F) (hf : ∃ e, f e ≠ 0) : PluckerCoordinates F E 1 where
  toFun x := f (x 0)
  nonzero := by obtain ⟨e,he⟩ := hf; exact ⟨fun _ => e,he⟩
  repeated _ i j hij _ := False.elim (hij (Subsingleton.elim i j))
  swap _ i j hij := False.elim (hij (Subsingleton.elim i j))

 theorem rankOne_strong (f : E → F) (hf : ∃ e, f e ≠ 0) : (rankOne f hf).Strong := by
  intro x y
  have h := Tract.null_pair (f (x 0) * f (x 1))
  rw [Multiset.cons_swap] at h
  simpa [NullFamily, relationTerms, rankOne, Fin.univ_val_map, List.ofFn_succ,
    pow_two, Tract.epsilon_mul_self, mul_assoc, mul_left_comm, mul_comm,
    ← Multiset.cons_coe, Multiset.coe_nil] using h

theorem rankOne_isBase (f : E → F) (hf : ∃ e, f e ≠ 0) (B : Set E) :
    (rankOne f hf).IsBase B ↔ ∃ e, f e ≠ 0 ∧ B = {e} := by
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨x 0,h,?_⟩
    rw [← hx]
    have he : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim i 0)
    rw [he, Set.range_const]
  · rintro ⟨e,he,rfl⟩
    exact ⟨fun _ => e, Set.range_const, he⟩

 theorem rankOne_native_isLoop [Finite E] (f : E → F) (hf : ∃ e, f e ≠ 0) (e : E) :
    ((rankOne f hf).native (rankOne_strong f hf).weak).IsLoop e ↔ f e = 0 := by
  rw [_root_.Matroid.isLoop_iff_forall_notMem_isBase (by simp)]
  simp only [native_isBase, rankOne_isBase]
  constructor
  · intro h
    by_contra he
    exact h {e} ⟨e,he,rfl⟩ (Set.mem_singleton e)
  · intro he B hB
    obtain ⟨b,hb,rfl⟩ := hB
    simpa only [Set.mem_singleton_iff] using (fun h : e = b => hb (h ▸ he))

/-- Equality of projective coordinates means one common unit, not label rescaling. -/
def ScalarEquivalent (p q : PluckerCoordinates F E r) : Prop := ∃ u, p = q.scale u

 theorem scalarEquivalent_refl (p : PluckerCoordinates F E r) : p.ScalarEquivalent p :=
  ⟨1, p.scale_one.symm⟩

 theorem ScalarEquivalent.symm {p q : PluckerCoordinates F E r} (h : p.ScalarEquivalent q) :
    q.ScalarEquivalent p := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨u⁻¹, ?_⟩
  rw [← scale_mul, inv_mul_cancel, scale_one]

 theorem ScalarEquivalent.trans {p q t : PluckerCoordinates F E r}
    (hpq : p.ScalarEquivalent q) (hqt : q.ScalarEquivalent t) : p.ScalarEquivalent t := by
  obtain ⟨u,rfl⟩ := hpq
  obtain ⟨v,rfl⟩ := hqt
  exact ⟨u*v, (scale_mul u v t).symm⟩

 def scalarSetoid : Setoid (PluckerCoordinates F E r) where
  r := ScalarEquivalent
  iseqv := ⟨scalarEquivalent_refl, ScalarEquivalent.symm, ScalarEquivalent.trans⟩

/-- Projectivization can be restricted to independently stated coordinate laws. -/
def restrictedScalarSetoid (P : PluckerCoordinates F E r → Prop) : Setoid {p // P p} :=
  Setoid.comap Subtype.val scalarSetoid

theorem native_eq_of_scalarEquivalent [Finite E] {p q : PluckerCoordinates F E r}
    (hp : p.Weak) (hq : q.Weak) (h : p.ScalarEquivalent q) : p.native hp = q.native hq := by
  apply _root_.Matroid.ext_isBase
  · rfl
  · intro B _
    obtain ⟨u,rfl⟩ := h
    exact scale_isBase u q B

theorem map_scale {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (u : Fˣ) (p : PluckerCoordinates F E r) :
    (p.scale u).map f = (p.map f).scale (Units.map f.toMonoidWithZeroHom.toMonoidHom u) := by
  ext x
  simp

/-- Every rank-zero tuple is the same empty tuple. -/
theorem rank_zero_scalarEquivalent (p q : PluckerCoordinates F E 0) : p.ScalarEquivalent q := by
  let x : Fin 0 → E := Fin.elim0
  have hp : p x ≠ 0 := by
    obtain ⟨y,hy⟩ := p.nonzero
    simpa only [Subsingleton.elim y x] using hy
  have hq : q x ≠ 0 := by
    obtain ⟨y,hy⟩ := q.nonzero
    simpa only [Subsingleton.elim y x] using hy
  refine ⟨Units.mk0 (p x / q x) (div_ne_zero hp hq), ?_⟩
  ext y
  rw [Subsingleton.elim y x]
  simp [scale_apply, div_mul_cancel₀ _ hq]

end PluckerCoordinates

/-- Strong coefficient matroids on one fixed ground and at one rank. -/
def StrongCoefficientMatroid (r : ℕ) :=
  Quotient (PluckerCoordinates.restrictedScalarSetoid (F := F) (E := E)
    (r := r) PluckerCoordinates.Strong)

/-- Weak coefficient matroids retain the distinct weak GP requirements. -/
def WeakCoefficientMatroid (r : ℕ) :=
  Quotient (PluckerCoordinates.restrictedScalarSetoid (F := F) (E := E)
    (r := r) PluckerCoordinates.Weak)

namespace WeakCoefficientMatroid
variable {F E} {r : ℕ}

noncomputable def mk (p : PluckerCoordinates F E r) (hp : p.Weak) :
    WeakCoefficientMatroid F E r := Quotient.mk _ ⟨p,hp⟩

 theorem mk_eq_mk {p q : PluckerCoordinates F E r} {hp : p.Weak} {hq : q.Weak} :
    mk p hp = mk q hq ↔ p.ScalarEquivalent q := Quotient.eq

noncomputable def map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) : WeakCoefficientMatroid F E r → WeakCoefficientMatroid G E r :=
  Quotient.map (fun p => ⟨p.val.map f, p.property.map f⟩) (by
    rintro p q ⟨u,h⟩
    refine ⟨Units.map f.toMonoidWithZeroHom.toMonoidHom u, ?_⟩
    change p.val.map f = (q.val.map f).scale _
    rw [h, PluckerCoordinates.map_scale])

@[simp] theorem map_mk {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (p : PluckerCoordinates F E r) (hp : p.Weak) :
    map f (mk p hp) = mk (p.map f) (hp.map f) := rfl

@[simp] theorem map_id (p : WeakCoefficientMatroid F E r) : map (Coefficients.Hom.id F) p = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    change mk (p.val.map _) _ = mk p.val _
    apply mk_eq_mk.mpr
    rw [PluckerCoordinates.map_id]
    exact PluckerCoordinates.scalarEquivalent_refl _

 theorem map_comp {G H : Type*} [CommGroupWithZero G] [CommGroupWithZero H]
    [NullRelation G] [NullRelation H] [Tract G] [Tract H]
    (g : Coefficients.Hom G H) (f : Coefficients.Hom F G) (p : WeakCoefficientMatroid F E r) :
    map (g.comp f) p = map g (map f p) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply mk_eq_mk.mpr
    rw [PluckerCoordinates.map_comp]
    exact PluckerCoordinates.scalarEquivalent_refl _

noncomputable def native [Finite E] : WeakCoefficientMatroid F E r → _root_.Matroid E :=
  Quotient.lift (fun p => p.val.native p.property)
    (fun p q h => PluckerCoordinates.native_eq_of_scalarEquivalent p.property q.property h)

@[simp] theorem native_mk [Finite E] (p : PluckerCoordinates F E r) (hp : p.Weak) :
    native (mk p hp) = p.native hp := rfl

@[simp] theorem native_ground [Finite E] (p : WeakCoefficientMatroid F E r) :
    (native p).E = Set.univ := by
  induction p using Quotient.inductionOn with
  | _ p => rfl

instance nativeFinite [Finite E] (p : WeakCoefficientMatroid F E r) : (native p).Finite :=
  ⟨by rw [native_ground]; exact Set.toFinite _⟩

 theorem native_map [Finite E] {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (p : WeakCoefficientMatroid F E r) : native (map f p) = native p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply _root_.Matroid.ext_isBase
    · rfl
    · intro B _
      exact p.val.map_isBase f B
end WeakCoefficientMatroid

namespace StrongCoefficientMatroid
variable {F E} {r : ℕ}

noncomputable def mk (p : PluckerCoordinates F E r) (hp : p.Strong) :
    StrongCoefficientMatroid F E r := Quotient.mk _ ⟨p,hp⟩

 theorem mk_eq_mk {p q : PluckerCoordinates F E r} {hp : p.Strong} {hq : q.Strong} :
    mk p hp = mk q hq ↔ p.ScalarEquivalent q := Quotient.eq

noncomputable def map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) : StrongCoefficientMatroid F E r → StrongCoefficientMatroid G E r :=
  Quotient.map (fun p => ⟨p.val.map f, p.property.map f⟩) (by
    rintro p q ⟨u,h⟩
    refine ⟨Units.map f.toMonoidWithZeroHom.toMonoidHom u, ?_⟩
    change p.val.map f = (q.val.map f).scale _
    rw [h, PluckerCoordinates.map_scale])

@[simp] theorem map_mk {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (p : PluckerCoordinates F E r) (hp : p.Strong) :
    map f (mk p hp) = mk (p.map f) (hp.map f) := rfl

@[simp] theorem map_id (p : StrongCoefficientMatroid F E r) : map (Coefficients.Hom.id F) p = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    change mk (p.val.map _) _ = mk p.val _
    apply mk_eq_mk.mpr
    rw [PluckerCoordinates.map_id]
    exact PluckerCoordinates.scalarEquivalent_refl _

 theorem map_comp {G H : Type*} [CommGroupWithZero G] [CommGroupWithZero H]
    [NullRelation G] [NullRelation H] [Tract G] [Tract H]
    (g : Coefficients.Hom G H) (f : Coefficients.Hom F G) (p : StrongCoefficientMatroid F E r) :
    map (g.comp f) p = map g (map f p) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply mk_eq_mk.mpr
    rw [PluckerCoordinates.map_comp]
    exact PluckerCoordinates.scalarEquivalent_refl _

/-- Forget coefficients while retaining the entire native matroid on the fixed ground. -/
noncomputable def native [Finite E] : StrongCoefficientMatroid F E r → _root_.Matroid E :=
  Quotient.lift (fun p => p.val.native p.property.weak)
    (fun p q h => PluckerCoordinates.native_eq_of_scalarEquivalent p.property.weak q.property.weak h)

@[simp] theorem native_mk [Finite E] (p : PluckerCoordinates F E r) (hp : p.Strong) :
    native (mk p hp) = p.native hp.weak := rfl

@[simp] theorem native_ground [Finite E] (p : StrongCoefficientMatroid F E r) :
    (native p).E = Set.univ := by
  induction p using Quotient.inductionOn with
  | _ p => rfl

instance nativeFinite [Finite E] (p : StrongCoefficientMatroid F E r) : (native p).Finite :=
  ⟨by rw [native_ground]; exact Set.toFinite _⟩

 theorem native_map [Finite E] {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (p : StrongCoefficientMatroid F E r) : native (map f p) = native p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply _root_.Matroid.ext_isBase
    · rfl
    · intro B _
      exact p.val.map_isBase f B

instance rankZeroSubsingleton : Subsingleton (StrongCoefficientMatroid F E 0) where
  allEq p q := by
    induction p using Quotient.inductionOn with
    | _ p =>
      induction q using Quotient.inductionOn with
      | _ q => exact Quotient.sound (p.val.rank_zero_scalarEquivalent q.val)
end StrongCoefficientMatroid

namespace PluckerCoordinates
variable {F E} {r : ℕ}

@[simp] theorem relabel_isBase {D : Type*} (e : E ≃ D) (p : PluckerCoordinates F E r)
    (B : Set D) : (p.relabel e).IsBase B ↔ p.IsBase (e.symm '' B) := by
  constructor
  · rintro ⟨x,rfl,hx⟩
    exact ⟨e.symm ∘ x, Set.range_comp _ _, hx⟩
  · rintro ⟨x,hx,hp⟩
    refine ⟨e ∘ x, ?_, ?_⟩
    · rw [Set.range_comp, hx]
      simp
    · simpa [relabel_apply, Function.comp_def] using hp

 theorem ThreeTerm.relabel {D : Type*} (e : E ≃ D) {p : PluckerCoordinates F E r}
    (hp : p.ThreeTerm) : (p.relabel e).ThreeTerm := by
  cases r with
  | zero => trivial
  | succ n =>
    intro x y hxy
    rw [show (p.relabel e).relationTerms x y =
      p.relationTerms (e.symm ∘ x) (e.symm ∘ y) from
      funext (fun k => relationTerms_relabel e p x y k)]
    apply hp
    rw [Set.range_comp, Set.range_comp, ← Set.image_sdiff e.symm.injective,
      Set.ncard_image_of_injective _ e.symm.injective]
    exact hxy

 theorem Weak.relabel [Finite E] {D : Type*} (e : E ≃ D) {p : PluckerCoordinates F E r}
    (hp : p.Weak) : (p.relabel e).Weak := by
  refine ⟨?_, hp.2.relabel e⟩
  have h := (p.native hp).mapEquiv e |>.isBase_exchange
  simpa only [_root_.Matroid.ExchangeProperty, _root_.Matroid.mapEquiv_isBase_iff,
    native_isBase, relabel_isBase] using h

 theorem native_relabel [Finite E] {D : Type*} [Finite D] (e : E ≃ D)
    (p : PluckerCoordinates F E r) (hp : p.Weak) :
    (p.relabel e).native (hp.relabel e) = (p.native hp).mapEquiv e := by
  apply _root_.Matroid.ext_isBase
  · simp
  · intro B _
    simp

 theorem relabel_scale {D : Type*} (e : E ≃ D) (u : Fˣ) (p : PluckerCoordinates F E r) :
    (p.scale u).relabel e = (p.relabel e).scale u := by ext; rfl
end PluckerCoordinates

namespace StrongCoefficientMatroid
variable {F E} {r : ℕ}

noncomputable def relabel {D : Type*} (e : E ≃ D) :
    StrongCoefficientMatroid F E r → StrongCoefficientMatroid F D r :=
  Quotient.map (fun p => ⟨p.val.relabel e,p.property.relabel e⟩) (by
    rintro p q ⟨u,h⟩
    refine ⟨u, ?_⟩
    change p.val.relabel e = (q.val.relabel e).scale u
    rw [h, PluckerCoordinates.relabel_scale])

@[simp] theorem relabel_mk {D : Type*} (e : E ≃ D) (p : PluckerCoordinates F E r)
    (hp : p.Strong) : relabel e (mk p hp) = mk (p.relabel e) (hp.relabel e) := rfl

@[simp] theorem relabel_refl (p : StrongCoefficientMatroid F E r) : relabel (Equiv.refl E) p = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply Quotient.sound
    change (p.val.relabel _).ScalarEquivalent p.val
    rw [PluckerCoordinates.relabel_refl]
    exact PluckerCoordinates.scalarEquivalent_refl _

 theorem relabel_trans {D H : Type*} (e : E ≃ D) (f : D ≃ H)
    (p : StrongCoefficientMatroid F E r) : relabel (e.trans f) p = relabel f (relabel e p) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply Quotient.sound
    change (p.val.relabel _).ScalarEquivalent ((p.val.relabel _).relabel _)
    rw [PluckerCoordinates.relabel_trans]
    exact PluckerCoordinates.scalarEquivalent_refl _

 theorem map_relabel {D G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (e : E ≃ D) (f : Coefficients.Hom F G) (p : StrongCoefficientMatroid F E r) :
    map f (relabel e p) = relabel e (map f p) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply Quotient.sound
    change ((p.val.relabel e).map f).ScalarEquivalent ((p.val.map f).relabel e)
    rw [PluckerCoordinates.map_relabel]
    exact PluckerCoordinates.scalarEquivalent_refl _

 theorem native_relabel [Finite E] {D : Type*} [Finite D] (e : E ≃ D)
    (p : StrongCoefficientMatroid F E r) : native (relabel e p) = (native p).mapEquiv e := by
  induction p using Quotient.inductionOn with
  | _ p => exact p.val.native_relabel e p.property.weak

 def castRank {s : ℕ} (h : r = s) : StrongCoefficientMatroid F E r → StrongCoefficientMatroid F E s :=
  h ▸ id

@[simp] theorem castRank_refl (p : StrongCoefficientMatroid F E r) : castRank rfl p = p := rfl

 theorem native_castRank [Finite E] {s : ℕ} (h : r = s) (p : StrongCoefficientMatroid F E r) :
    native (castRank h p) = native p := by subst s; rfl
end StrongCoefficientMatroid

namespace WeakCoefficientMatroid
variable {F E} {r : ℕ}

noncomputable def relabel [Finite E] {D : Type*} (e : E ≃ D) :
    WeakCoefficientMatroid F E r → WeakCoefficientMatroid F D r :=
  Quotient.map (fun p => ⟨p.val.relabel e,p.property.relabel e⟩) (by
    rintro p q ⟨u,h⟩
    refine ⟨u, ?_⟩
    change p.val.relabel e = (q.val.relabel e).scale u
    rw [h, PluckerCoordinates.relabel_scale])

@[simp] theorem relabel_mk [Finite E] {D : Type*} (e : E ≃ D) (p : PluckerCoordinates F E r)
    (hp : p.Weak) : relabel e (mk p hp) = mk (p.relabel e) (hp.relabel e) := rfl

 theorem native_relabel [Finite E] {D : Type*} [Finite D] (e : E ≃ D)
    (p : WeakCoefficientMatroid F E r) : native (relabel e p) = (native p).mapEquiv e := by
  induction p using Quotient.inductionOn with
  | _ p => exact p.val.native_relabel e p.property

 def castRank {s : ℕ} (h : r = s) : WeakCoefficientMatroid F E r → WeakCoefficientMatroid F E s :=
  h ▸ id

@[simp] theorem castRank_refl (p : WeakCoefficientMatroid F E r) : castRank rfl p = p := rfl

 theorem native_castRank [Finite E] {s : ℕ} (h : r = s) (p : WeakCoefficientMatroid F E r) :
    native (castRank h p) = native p := by subst s; rfl
end WeakCoefficientMatroid

/-- A finite actual ground and rank are retained outside the scalar quotient. -/
structure LabelledStrongMatroid (α : Type*) where
  ground : Set α
  finite_ground : ground.Finite
  rank : ℕ
  coordinates : StrongCoefficientMatroid F ground rank

namespace LabelledStrongMatroid
variable {F} {α : Type*}

instance groundFinite (M : LabelledStrongMatroid F α) : Finite M.ground :=
  M.finite_ground.to_subtype

/-- Embedding the ground into the ambient carrier preserves outside-ground labels. -/
noncomputable def native (M : LabelledStrongMatroid F α) : _root_.Matroid α :=
  (StrongCoefficientMatroid.native M.coordinates).mapEmbedding ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem native_ground (M : LabelledStrongMatroid F α) : M.native.E = M.ground := by
  simp [native]

instance nativeFinite (M : LabelledStrongMatroid F α) : M.native.Finite := ⟨by
  rw [native_ground]
  exact M.finite_ground⟩

noncomputable def toFiniteMatroid (M : LabelledStrongMatroid F α) : FiniteMatroid α :=
  ⟨M.native, inferInstance⟩
/-- Coefficient change retains the actual ground and the rank index. -/
noncomputable def map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (M : LabelledStrongMatroid F α) :
    LabelledStrongMatroid G α where
  ground := M.ground
  finite_ground := M.finite_ground
  rank := M.rank
  coordinates := StrongCoefficientMatroid.map f M.coordinates

@[simp] theorem map_ground {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (M : LabelledStrongMatroid F α) : (M.map f).ground = M.ground := rfl

@[simp] theorem map_rank {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (M : LabelledStrongMatroid F α) : (M.map f).rank = M.rank := rfl

@[simp] theorem map_id (M : LabelledStrongMatroid F α) : M.map (Coefficients.Hom.id F) = M := by
  cases M
  simp [map]

 theorem map_comp {G H : Type*} [CommGroupWithZero G] [CommGroupWithZero H]
    [NullRelation G] [NullRelation H] [Tract G] [Tract H]
    (g : Coefficients.Hom G H) (f : Coefficients.Hom F G) (M : LabelledStrongMatroid F α) :
    M.map (g.comp f) = (M.map f).map g := by
  simp [map, StrongCoefficientMatroid.map_comp]

@[simp] theorem native_map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (M : LabelledStrongMatroid F α) : (M.map f).native = M.native := by
  exact congrArg (fun N : _root_.Matroid M.ground =>
    N.mapEmbedding ⟨Subtype.val, Subtype.val_injective⟩)
    (StrongCoefficientMatroid.native_map f M.coordinates)

end LabelledStrongMatroid

/-- Weak coefficient objects retain the same actual finite ground and rank data. -/
structure LabelledWeakMatroid (α : Type*) where
  ground : Set α
  finite_ground : ground.Finite
  rank : ℕ
  coordinates : WeakCoefficientMatroid F ground rank

namespace LabelledWeakMatroid
variable {F} {α : Type*}

instance groundFinite (M : LabelledWeakMatroid F α) : Finite M.ground :=
  M.finite_ground.to_subtype

noncomputable def native (M : LabelledWeakMatroid F α) : _root_.Matroid α :=
  (WeakCoefficientMatroid.native M.coordinates).mapEmbedding ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem native_ground (M : LabelledWeakMatroid F α) : M.native.E = M.ground := by
  simp [native]

instance nativeFinite (M : LabelledWeakMatroid F α) : M.native.Finite := ⟨by
  rw [native_ground]
  exact M.finite_ground⟩

noncomputable def toFiniteMatroid (M : LabelledWeakMatroid F α) : FiniteMatroid α :=
  ⟨M.native, inferInstance⟩

noncomputable def map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (M : LabelledWeakMatroid F α) :
    LabelledWeakMatroid G α where
  ground := M.ground
  finite_ground := M.finite_ground
  rank := M.rank
  coordinates := WeakCoefficientMatroid.map f M.coordinates

@[simp] theorem map_ground {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (M : LabelledWeakMatroid F α) : (M.map f).ground = M.ground := rfl

@[simp] theorem map_rank {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (M : LabelledWeakMatroid F α) : (M.map f).rank = M.rank := rfl

@[simp] theorem map_id (M : LabelledWeakMatroid F α) : M.map (Coefficients.Hom.id F) = M := by
  cases M
  simp [map]

 theorem map_comp {G H : Type*} [CommGroupWithZero G] [CommGroupWithZero H]
    [NullRelation G] [NullRelation H] [Tract G] [Tract H]
    (g : Coefficients.Hom G H) (f : Coefficients.Hom F G) (M : LabelledWeakMatroid F α) :
    M.map (g.comp f) = (M.map f).map g := by
  simp [map, WeakCoefficientMatroid.map_comp]

@[simp] theorem native_map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (f : Coefficients.Hom F G) (M : LabelledWeakMatroid F α) : (M.map f).native = M.native := by
  exact congrArg (fun N : _root_.Matroid M.ground =>
    N.mapEmbedding ⟨Subtype.val, Subtype.val_injective⟩)
    (WeakCoefficientMatroid.native_map f M.coordinates)
end LabelledWeakMatroid

end Applications.Matroid
