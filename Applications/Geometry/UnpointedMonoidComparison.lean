import Applications.Geometry.PointedMonoidScheme
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

/-! # Unpointed monoids and the restricted zero-adjoining comparison

An existing absorbing element of an unpointed monoid is retained as an ordinary
nonzero element after adjoining a new zero. The map comparison therefore uses
zero-reflecting pointed maps, while the ambient pointed category stays unchanged.
-/

noncomputable section
open CategoryTheory PointedMonoidAlgebra
universe u v w
namespace UnpointedMonoidComparison

/-- The algebraic arrow condition, later imposed on actual stalk maps. -/
def ReflectsZero {A : Type u} {B : Type v} [Zero A] [Zero B] (f : A → B) : Prop :=
  ∀ a, f a = 0 → a = 0

theorem reflectsZero_id {A : Type u} [Zero A] : ReflectsZero (id : A → A) :=
  fun _ h => h

theorem reflectsZero_comp {A : Type u} {B : Type v} {C : Type w}
    [Zero A] [Zero B] [Zero C] {f : A → B} {g : B → C}
    (hf : ReflectsZero f) (hg : ReflectsZero g) : ReflectsZero (g ∘ f) :=
  fun a h => hf a (hg (f a) h)

variable {M : Type u} {N : Type v} [CommMonoid M] [CommMonoid N]

/-- Adjoining zero to an ordinary homomorphism always reflects the new zero. -/
theorem map_reflectsZero (f : M →* N) : ReflectsZero (WithZero.map' f) := by
  intro a
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe a => simp

/-- Restrict a zero-reflecting pointed map to the original ordinary monoids. -/
def removeZero (f : WithZero M →*₀ WithZero N) (hf : ReflectsZero f) : M →* N where
  toFun a := WithZero.unzero (show f (a : WithZero M) ≠ 0 from fun h =>
    WithZero.coe_ne_zero (hf _ h))
  map_one' := by
    apply WithZero.coe_injective
    rw [WithZero.coe_unzero]
    exact map_one f
  map_mul' a b := by apply WithZero.coe_injective; simp

@[simp] theorem coe_removeZero (f : WithZero M →*₀ WithZero N) (hf : ReflectsZero f) (a : M) :
    (removeZero f hf a : WithZero N) = f (a : WithZero M) := WithZero.coe_unzero _

/-- Exactly the zero-reflecting maps come from ordinary monoid maps. -/
def homEquiv : (M →* N) ≃ {f : WithZero M →*₀ WithZero N // ReflectsZero f} where
  toFun f := ⟨WithZero.map' f, map_reflectsZero f⟩
  invFun f := removeZero f.val f.property
  left_inv f := by ext a; apply WithZero.coe_injective; simp
  right_inv f := by
    apply Subtype.ext
    apply MonoidWithZeroHom.ext
    intro a
    induction a using WithZero.recZeroCoe with
    | zero => simp
    | coe a => simp

/-- A multiplicative equivalence of zero-adjoined monoids restricts to their
ordinary monoids, without a group assumption. -/
def removeZeroEquiv (e : WithZero M ≃* WithZero N) : M ≃* N where
  toFun a := WithZero.unzero (show e (a : WithZero M) ≠ 0 from fun h =>
    WithZero.coe_ne_zero (e.injective (h.trans (map_zero e).symm)))
  invFun b := WithZero.unzero (show e.symm (b : WithZero N) ≠ 0 from fun h =>
    WithZero.coe_ne_zero (e.symm.injective (h.trans (map_zero e.symm).symm)))
  left_inv a := by
    apply WithZero.coe_injective
    simp only [WithZero.coe_unzero, e.symm_apply_apply]
  right_inv b := by
    apply WithZero.coe_injective
    simp only [WithZero.coe_unzero, e.apply_symm_apply]
  map_mul' a b := by
    apply WithZero.coe_injective
    simp only [WithZero.coe_unzero, WithZero.coe_mul, map_mul]

@[simp] theorem coe_removeZeroEquiv (e : WithZero M ≃* WithZero N) (a : M) :
    (removeZeroEquiv e a : WithZero N) = e (a : WithZero M) := WithZero.coe_unzero _

/-- A formerly ordinary element is a unit after zero adjoining exactly when it was already a unit. -/
theorem isUnit_coe (a : M) : IsUnit (a : WithZero M) ↔ IsUnit a := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨{
      val := a
      inv := WithZero.unzero (Units.ne_zero (v⁻¹))
      val_inv := ?_
      inv_val := ?_ }, rfl⟩
    · apply WithZero.coe_injective
      rw [WithZero.coe_mul, WithZero.coe_unzero, ← hv]
      exact v.val_inv
    · apply WithZero.coe_injective
      rw [WithZero.coe_mul, WithZero.coe_unzero, ← hv]
      exact v.inv_val
  · intro h
    exact h.map WithZero.coeMonoidHom

instance map_isLocalHom (f : M →* N) [IsLocalHom f] : IsLocalHom (WithZero.map' f) where
  map_nonunit a h := by
    induction a using WithZero.recZeroCoe with
    | zero => exact (not_isUnit_zero h).elim
    | coe a =>
      apply (isUnit_coe a).mpr
      exact ((isUnit_coe (f a)).mp h).of_map f a

/-- View a native pointed categorical isomorphism as a multiplicative equivalence. -/
def isoMulEquiv {A B : PointedCommMonCat.{u}} (e : A ≅ B) : A ≃* B where
  toFun := e.hom
  invFun := e.inv
  left_inv a := congrArg (fun f => f a) e.hom_inv_id
  right_inv b := congrArg (fun f => f b) e.inv_hom_id
  map_mul' := e.hom.map_mul

/-- Zero adjoining uses the native category of ordinary commutative monoids. -/
def adjoinZero : CommMonCat.{u} ⥤ PointedCommMonCat.{u} where
  obj M := .of (WithZero M)
  map f := WithZero.map' f.hom
  map_id M := by apply MonoidWithZeroHom.ext; intro a; induction a using WithZero.recZeroCoe <;> rfl
  map_comp f g := by apply MonoidWithZeroHom.ext; intro a; induction a using WithZero.recZeroCoe <;> rfl

/-- Adjoining a new zero reflects isomorphisms of ordinary monoids. -/
instance : adjoinZero.ReflectsIsomorphisms where
  reflects f hf := by
    have hi := (ConcreteCategory.isIso_iff_bijective (adjoinZero.map f)).mp hf
    apply (ConcreteCategory.isIso_iff_bijective f).mpr
    constructor
    · intro a b h
      apply WithZero.coe_injective
      apply hi.injective
      change WithZero.coeMonoidHom (f a) = WithZero.coeMonoidHom (f b)
      exact congrArg WithZero.coeMonoidHom h
    · intro b
      obtain ⟨a, ha⟩ := hi.surjective (WithZero.coeMonoidHom b)
      induction a using WithZero.recZeroCoe with
      | zero => exact (WithZero.coe_ne_zero ha.symm).elim
      | coe a => exact ⟨a, WithZero.coe_injective ha⟩

/-- The unrestricted zero-adjoining adjunction is used for sheafification.
Its right adjoint forgets the distinguished zero; it does not remove it. -/
def adjoinZeroAdjunction : adjoinZero ⊣ PointedCommMonCat.forgetToCommMon :=
  Adjunction.mkOfHomEquiv {
    homEquiv M A := (WithZero.lift' (α := M) (β := A)).symm.trans
      (ConcreteCategory.homEquiv (C := CommMonCat) (X := M)
        (Y := PointedCommMonCat.forgetToCommMon.obj A)).symm
    homEquiv_naturality_left_symm := by
      intro M N A f g
      apply MonoidWithZeroHom.ext
      intro a
      induction a using WithZero.recZeroCoe <;> rfl
    homEquiv_naturality_right := by
      intro M A B f g
      apply CommMonCat.hom_ext
      rfl }

instance : adjoinZero.IsLeftAdjoint := ⟨_, ⟨adjoinZeroAdjunction⟩⟩

/-- Unpointed primes may be empty and do not distinguish any absorbing element. -/
structure Prime (M : Type u) [CommMonoid M] where
  carrier : Set M
  mul_mem' : ∀ a b, b ∈ carrier → a * b ∈ carrier
  one_not_mem' : 1 ∉ carrier
  prime' : ∀ a b, a * b ∈ carrier → a ∈ carrier ∨ b ∈ carrier

instance : SetLike (Prime M) M where
  coe := Prime.carrier
  coe_injective := by intro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl

@[simp] theorem mem_carrier (p : Prime M) (a : M) : a ∈ p.carrier ↔ a ∈ p := Iff.rfl

/-- The empty ideal is always an ordinary monoid prime. -/
def emptyPrime : Prime M where
  carrier := ∅
  mul_mem' _ _ h := h.elim
  one_not_mem' := by simp
  prime' _ _ h := h.elim

/-- Adjoin the distinguished zero to an ordinary prime ideal. -/
def Prime.adjoin (p : Prime M) : PointedMonoidSpectrum.Prime (WithZero M) where
  carrier := {a | ∀ b : M, a = b → b ∈ p}
  zero_mem' := by simp
  mul_mem' a b hb := by
    induction a using WithZero.recZeroCoe with
    | zero => simp
    | coe a =>
      induction b using WithZero.recZeroCoe with
      | zero => simp
      | coe b =>
        intro c hc
        have hbc : a * b = c := WithZero.coe_injective hc
        subst c
        exact p.mul_mem' a b (hb b rfl)
  one_not_mem' h := p.one_not_mem' (h 1 rfl)
  prime' a b h := by
    induction a using WithZero.recZeroCoe with
    | zero => exact Or.inl (by simp)
    | coe a =>
      induction b using WithZero.recZeroCoe with
      | zero => exact Or.inr (by simp)
      | coe b =>
        rcases p.prime' a b (h (a * b) rfl) with ha | hb
        · exact Or.inl (by intro c hc; exact WithZero.coe_injective hc ▸ ha)
        · exact Or.inr (by intro c hc; exact WithZero.coe_injective hc ▸ hb)

@[simp] theorem mem_adjoin (p : Prime M) (a : M) :
    (a : WithZero M) ∈ p.adjoin ↔ a ∈ p := by
  constructor
  · intro h; exact h a rfl
  · intro h b hb; exact WithZero.coe_injective hb ▸ h

/-- Remove just the distinguished zero from a pointed prime. -/
def removePrime (p : PointedMonoidSpectrum.Prime (WithZero M)) : Prime M where
  carrier := {a | (a : WithZero M) ∈ p}
  mul_mem' a b hb := p.mul_mem' a b hb
  one_not_mem' := p.one_not_mem'
  prime' a b h := p.prime' a b h

/-- The empty ordinary prime corresponds to the pointed zero ideal. -/
def primeEquiv : Prime M ≃ PointedMonoidSpectrum.Prime (WithZero M) where
  toFun := Prime.adjoin
  invFun := removePrime
  left_inv p := by apply SetLike.coe_injective; ext a; exact mem_adjoin p a
  right_inv p := by
    apply SetLike.coe_injective
    ext a
    induction a using WithZero.recZeroCoe with
    | zero => simp
    | coe a => exact mem_adjoin (removePrime p) a

/-- Principal opens in the independent ordinary prime spectrum. -/
def basicOpen (a : M) : Set (Prime M) := {p | a ∉ p}

instance : TopologicalSpace (Prime M) := TopologicalSpace.generateFrom (Set.range basicOpen)

theorem isOpen_basicOpen (a : M) : IsOpen (basicOpen a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

/-- The spectrum comparison preserves the actual principal opens. -/
def spectrumHomeomorph : Prime M ≃ₜ PointedMonoidSpectrum.Prime (WithZero M) where
  toEquiv := primeEquiv
  continuous_toFun := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨a, rfl⟩
    induction a using WithZero.recZeroCoe with
    | zero => simp [PointedMonoidSpectrum.basicOpen]
    | coe a => simpa [PointedMonoidSpectrum.basicOpen, primeEquiv, basicOpen] using isOpen_basicOpen a
  continuous_invFun := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨a, rfl⟩
    exact PointedMonoidSpectrum.isOpen_basicOpen (a : WithZero M)

/-- Pull back an ordinary prime along an ordinary homomorphism. -/
def comap (f : M →* N) (p : Prime N) : Prime M where
  carrier := f ⁻¹' (p : Set N)
  mul_mem' a b hb := by simpa using p.mul_mem' (f a) (f b) hb
  one_not_mem' := by simpa using p.one_not_mem'
  prime' a b h := p.prime' (f a) (f b) (by simpa using h)

@[simp] theorem mem_comap (f : M →* N) (p : Prime N) (a : M) :
    a ∈ comap f p ↔ f a ∈ p := Iff.rfl

theorem adjoin_comap (f : M →* N) (p : Prime N) :
    (comap f p).adjoin = PointedMonoidSpectrum.comap (WithZero.map' f) p.adjoin := by
  apply SetLike.coe_injective
  ext a
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    change (a : WithZero M) ∈ (comap f p).adjoin ↔
      (f a : WithZero N) ∈ p.adjoin
    simp only [mem_adjoin, mem_comap]

/-- Ordinary spectra always contain the empty prime, even for a monoid with an
existing absorbing element. It corresponds exactly to the new zero prime. -/
theorem emptyPrime_adjoin : (emptyPrime : Prime M).adjoin =
    PointedMonoidSpectrum.zeroPrime (A := WithZero M) := by
  apply SetLike.coe_injective
  ext a
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    change ((a : WithZero M) ∈ (emptyPrime : Prime M).adjoin) ↔
      (a : WithZero M) = 0
    rw [mem_adjoin]
    change False ↔ (a : WithZero M) = 0
    simp

/-- An old absorbing element does not become the distinguished new zero. -/
theorem old_zero_ne_new_zero (A : Type u) [CommMonoidWithZero A] :
    ((0 : A) : WithZero A) ≠ 0 := WithZero.coe_ne_zero

section Localization
variable (S : Submonoid M)

/-- Denominators remain old elements, even if M itself has an absorbing element. -/
def adjoinedDenominators : Submonoid (WithZero M) := S.map WithZero.coeMonoidHom

/-- The pointed localization maps to the zero-adjoined ordinary localization. -/
def localizationForward : Localization (adjoinedDenominators S) →*₀ WithZero (Localization S) :=
  PointedMonoidLocalization.lift (adjoinedDenominators S)
    (WithZero.map' (Localization.monoidOf S).toMonoidHom) (by
      rintro ⟨_, a, ha, rfl⟩
      exact ((Localization.monoidOf S).map_units ⟨a, ha⟩).map WithZero.coeMonoidHom)

/-- Ordinary fractions map into the pointed localization by its universal property. -/
def localizationBackwardOrdinary : Localization S →* Localization (adjoinedDenominators S) :=
  (Localization.monoidOf S).lift
    (g := (PointedMonoidLocalization.of (adjoinedDenominators S)).toMonoidHom.comp
      WithZero.coeMonoidHom) (fun a =>
        (Localization.monoidOf (adjoinedDenominators S)).map_units
          ⟨(a.val : WithZero M), ⟨a.val, a.property, rfl⟩⟩)

/-- Extend the ordinary inverse by the distinguished zero. -/
def localizationBackward : WithZero (Localization S) →*₀ Localization (adjoinedDenominators S) :=
  WithZero.lift' (localizationBackwardOrdinary S)

@[simp] theorem localizationForward_of (a : M) :
    localizationForward S (PointedMonoidLocalization.of (adjoinedDenominators S)
      (a : WithZero M)) = ((Localization.monoidOf S a : Localization S) : WithZero (Localization S)) := by
  simp [localizationForward]

@[simp] theorem localizationBackward_of (a : M) :
    localizationBackward S ((Localization.monoidOf S a : Localization S) : WithZero (Localization S)) =
      PointedMonoidLocalization.of (adjoinedDenominators S) (a : WithZero M) :=
  (Localization.monoidOf S).lift_eq _ a

/-- Native localization commutes with adjoining the distinguished zero. -/
def localizationEquiv : Localization (adjoinedDenominators S) ≃* WithZero (Localization S) where
  toFun := localizationForward S
  invFun := localizationBackward S
  left_inv := by
    have h : (localizationBackward S).comp (localizationForward S) = MonoidWithZeroHom.id _ := by
      apply PointedMonoidLocalization.hom_ext
      intro a
      induction a using WithZero.recZeroCoe with
      | zero => simp
      | coe a => simp
    exact fun a => congrArg (fun f => f a) h
  right_inv := by
    have h : (localizationForward S).comp (localizationBackward S) = MonoidWithZeroHom.id _ := by
      apply WithZero.monoidWithZeroHom_ext
      apply (Localization.monoidOf S).epic_of_localizationMap
      ext a
      change localizationForward S (localizationBackward S
        ((Localization.monoidOf S a : Localization S) : WithZero (Localization S))) = _
      simp
      rfl
    exact fun a => congrArg (fun f => f a) h
  map_mul' := (localizationForward S).map_mul

end Localization

/-- Complement denominators for an ordinary prime. -/
def Prime.complement (p : Prime M) : Submonoid M where
  carrier := {a | a ∉ p}
  one_mem' := p.one_not_mem'
  mul_mem' ha hb h := (p.prime' _ _ h).elim ha hb

abbrev Prime.Localization (p : Prime M) := _root_.Localization p.complement

/-- The denominators match under the prime correspondence, including the empty prime. -/
theorem adjoined_complement (p : Prime M) :
    adjoinedDenominators p.complement = p.adjoin.complement := by
  ext a
  induction a using WithZero.recZeroCoe with
  | zero =>
    constructor
    · rintro ⟨b, hb, he⟩
      exact (WithZero.coe_ne_zero he).elim
    · intro h; exact (h (PointedMonoidSpectrum.zero_mem _)).elim
  | coe a =>
    constructor
    · rintro ⟨b, hb, he⟩
      have e : b = a := WithZero.coe_injective he
      subst b
      exact fun h => hb ((mem_adjoin p a).mp h)
    · intro h
      exact ⟨a, fun ha => h ((mem_adjoin p a).mpr ha), rfl⟩

/-- Equality of denominator submonoids induces the canonical localization equivalence. -/
def localizationCongr {A : Type u} [CommMonoid A] {S T : Submonoid A} (h : S = T) :
    _root_.Localization S ≃* _root_.Localization T := h ▸ MulEquiv.refl _

@[simp] theorem localizationCongr_of {A : Type u} [CommMonoid A] {S T : Submonoid A}
    (h : S = T) (a : A) : localizationCongr h (Localization.monoidOf S a) =
      Localization.monoidOf T a := by subst T; rfl

/-- Comparison of the actual prime localizations. -/
def primeLocalizationEquiv (p : Prime M) : p.adjoin.Localization ≃* WithZero p.Localization :=
  (localizationCongr (adjoined_complement p).symm).trans (localizationEquiv p.complement)

@[simp] theorem primeLocalizationEquiv_of (p : Prime M) (a : M) :
    primeLocalizationEquiv p (PointedMonoidLocalization.of p.adjoin.complement (a : WithZero M)) =
      ((Localization.monoidOf p.complement a : p.Localization) : WithZero p.Localization) := by
  change localizationEquiv p.complement (localizationCongr (adjoined_complement p).symm
    (Localization.monoidOf p.adjoin.complement (a : WithZero M))) = _
  rw [localizationCongr_of]
  exact localizationForward_of _ a
/-- The same denominator comparison, indexed by an arbitrary pointed prime. -/
theorem adjoined_complement_remove (p : PointedMonoidSpectrum.Prime (WithZero M)) :
    adjoinedDenominators (removePrime p).complement = p.complement := by
  rw [adjoined_complement]
  exact congrArg PointedMonoidSpectrum.Prime.complement (primeEquiv.apply_symm_apply p)

/-- Prime localization comparison with the pointed prime as its independent index. -/
def pointedPrimeLocalizationEquiv (p : PointedMonoidSpectrum.Prime (WithZero M)) :
    p.Localization ≃* WithZero (removePrime p).Localization :=
  (localizationCongr (adjoined_complement_remove p).symm).trans
    (localizationEquiv (removePrime p).complement)

@[simp] theorem pointedPrimeLocalizationEquiv_of
    (p : PointedMonoidSpectrum.Prime (WithZero M)) (a : M) :
    pointedPrimeLocalizationEquiv p (PointedMonoidLocalization.of p.complement (a : WithZero M)) =
      ((Localization.monoidOf (removePrime p).complement a : (removePrime p).Localization) :
        WithZero (removePrime p).Localization) := by
  change localizationEquiv (removePrime p).complement
    (localizationCongr (adjoined_complement_remove p).symm
      (Localization.monoidOf p.complement (a : WithZero M))) = _
  rw [localizationCongr_of]
  exact localizationForward_of _ a

/-- The inverse comparison retains the ordinary numerator map. -/
@[simp] theorem pointedPrimeLocalizationEquiv_symm_of
    (p : PointedMonoidSpectrum.Prime (WithZero M)) (a : M) :
    (pointedPrimeLocalizationEquiv p).symm
      ((Localization.monoidOf (removePrime p).complement a : (removePrime p).Localization) :
        WithZero (removePrime p).Localization) =
      PointedMonoidLocalization.of p.complement (a : WithZero M) :=
  (pointedPrimeLocalizationEquiv p).symm_apply_eq.mpr (pointedPrimeLocalizationEquiv_of p a).symm

/-- Actual fraction numerators and denominators are preserved by the inverse. -/
theorem pointedPrimeLocalizationEquiv_symm_mk
    (p : PointedMonoidSpectrum.Prime (WithZero M)) (a : M) (b : (removePrime p).complement) :
    (pointedPrimeLocalizationEquiv p).symm
      (((Localization.monoidOf (removePrime p).complement).mk' a b : (removePrime p).Localization) :
        WithZero (removePrime p).Localization) =
      (Localization.monoidOf p.complement).mk' (a : WithZero M) ⟨(b.val : WithZero M), b.property⟩ := by
  apply (Localization.monoidOf p.complement).eq_mk'_iff_mul_eq.mpr
  change (pointedPrimeLocalizationEquiv p).symm _ *
    PointedMonoidLocalization.of p.complement (b.val : WithZero M) = _
  rw [← pointedPrimeLocalizationEquiv_symm_of, ← map_mul, ← WithZero.coe_mul]
  rw [Submonoid.LocalizationMap.mk'_spec]
  exact pointedPrimeLocalizationEquiv_symm_of p a

/-- Inverting a nonzero ordinary element commutes with adjoining the new zero. -/
def principalLocalizationEquiv (a : M) :
    Localization (Submonoid.powers (WithZero.coeMonoidHom a)) ≃*
      WithZero (Localization (Submonoid.powers a)) :=
  (localizationCongr (show Submonoid.powers (WithZero.coeMonoidHom a) =
    adjoinedDenominators (Submonoid.powers a) from (Submonoid.map_powers WithZero.coeMonoidHom a).symm)).trans
      (localizationEquiv (Submonoid.powers a))

/-- No nonzero element becomes zero in a prime localization of a monoid
without zero divisors. -/
theorem primeLocalization_mk_eq_zero_iff {A : Type u} [CommMonoidWithZero A] [NoZeroDivisors A]
    (p : PointedMonoidSpectrum.Prime A) (a : A) (s : p.complement) :
    (Localization.monoidOf p.complement).mk' a s = 0 ↔ a = 0 := by
  rw [Submonoid.LocalizationMap.mk'_eq_zero_iff]
  constructor
  · rintro ⟨b, hb⟩
    rcases mul_eq_zero.mp hb with hb | hb
    · exact (b.property (hb ▸ p.zero_mem')).elim
    · exact hb
  · intro h
    exact ⟨1, by rw [h, mul_zero]⟩

/-- Zero-reflecting coefficient maps induce zero-reflecting prime-local maps. -/
theorem primeMap_reflectsZero {A : Type u} {B : Type v} [CommMonoidWithZero A]
    [CommMonoidWithZero B] [NoZeroDivisors B] (f : A →*₀ B) (hf : ReflectsZero f)
    (q : PointedMonoidSpectrum.Prime B) : ReflectsZero (PointedMonoidSpectrum.primeMap f q) := by
  intro z hz
  obtain ⟨a, b, rfl⟩ := (Localization.monoidOf (PointedMonoidSpectrum.comap f q).complement).mk'_surjective z
  rw [PointedMonoidSpectrum.primeMap_mk, primeLocalization_mk_eq_zero_iff] at hz
  rw [hf a hz, Submonoid.LocalizationMap.mk'_zero]

/-- On zero-adjoined affines, stalkwise zero reflection detects exactly the
ordinary coefficient maps. The zero prime supplies the nonempty test point. -/
theorem primeMap_reflectsZero_iff (f : WithZero M →*₀ WithZero N) :
    (∀ q, ReflectsZero (PointedMonoidSpectrum.primeMap f q)) ↔ ReflectsZero f := by
  constructor
  · intro h a ha
    let q := PointedMonoidSpectrum.zeroPrime (A := WithZero N)
    have hz : (Localization.monoidOf (PointedMonoidSpectrum.comap f q).complement).mk' a 1 = 0 := by
      apply h q
      rw [PointedMonoidSpectrum.primeMap_mk, ha, Submonoid.LocalizationMap.mk'_zero]
    exact (primeLocalization_mk_eq_zero_iff _ a 1).mp hz
  · intro h q
    exact primeMap_reflectsZero f h q

section RemoveZero
variable (A : Type u) [CommMonoidWithZero A] [Nontrivial A] [NoZeroDivisors A]

/-- Nonzero elements form the native monoid of non-zero-divisors under the
explicit no-zero-divisors hypothesis. -/
abbrev Nonzero := nonZeroDivisors A

/-- Removing and then adjoining zero recovers exactly these pointed monoids. -/
def recoverZero : WithZero (Nonzero A) →*₀ A := WithZero.lift' (nonZeroDivisors A).subtype

theorem recoverZero_bijective : Function.Bijective (recoverZero A) := by
  constructor
  · intro a b h
    induction a using WithZero.recZeroCoe with
    | zero =>
      induction b using WithZero.recZeroCoe with
      | zero => rfl
      | coe b => exact (nonZeroDivisors.ne_zero b.property h.symm).elim
    | coe a =>
      induction b using WithZero.recZeroCoe with
      | zero => exact (nonZeroDivisors.ne_zero a.property h).elim
      | coe b => exact congrArg (fun c : Nonzero A => (c : WithZero (Nonzero A))) (Subtype.ext h)
  · intro a
    by_cases h : a = 0
    · exact ⟨0, h.symm⟩
    · exact ⟨(⟨a, mem_nonZeroDivisors_of_ne_zero h⟩ : Nonzero A), rfl⟩

/-- The affine object-image condition is derived from primitive algebraic properties. -/
def recoverZeroEquiv : WithZero (Nonzero A) ≃* A :=
  MulEquiv.ofBijective (recoverZero A) (recoverZero_bijective A)

end RemoveZero

/- Ordinary commutative-monoid colimits needed by the native stalk interface. -/
namespace OrdinaryColimits
open CategoryTheory.Limits
variable {J : Type u} [Category.{v} J] (F : J ⥤ CommMonCat.{u})

/-- Formal expressions in the diagram objects, before imposing the laws. -/
inductive Expr where
  | of (j : J) (x : F.obj j)
  | one
  | mul (x y : Expr)

/-- The monoid laws and diagram equations generating the colimit relation. -/
inductive Rel : Expr F → Expr F → Prop where
  | refl (x) : Rel x x
  | symm {x y} : Rel x y → Rel y x
  | trans {x y z} : Rel x y → Rel y z → Rel x z
  | mul {x x' y y'} : Rel x x' → Rel y y' → Rel (.mul x y) (.mul x' y')
  | map {i j} (f : i ⟶ j) (x : F.obj i) : Rel (.of j (F.map f x)) (.of i x)
  | of_one (j) : Rel (.of j 1) .one
  | of_mul (j) (x y : F.obj j) : Rel (.of j (x * y)) (.mul (.of j x) (.of j y))
  | one_mul (x) : Rel (.mul .one x) x
  | mul_comm (x y) : Rel (.mul x y) (.mul y x)
  | mul_assoc (x y z) : Rel (.mul (.mul x y) z) (.mul x (.mul y z))

instance setoid : Setoid (Expr F) where
  r := Rel F
  iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩

/-- Formal expressions modulo the commutative monoid and diagram laws. -/
def Carrier := Quotient (setoid F)

instance : CommMonoid (Carrier F) where
  one := Quotient.mk _ .one
  mul := Quotient.map₂ Expr.mul (fun _ _ hx _ _ hy => Rel.mul hx hy)
  one_mul := Quotient.ind fun x => Quotient.sound (Rel.one_mul x)
  mul_one := Quotient.ind fun x =>
    Quotient.sound (Rel.trans (Rel.mul_comm x .one) (Rel.one_mul x))
  mul_comm := Quotient.ind₂ fun x y => Quotient.sound (Rel.mul_comm x y)
  mul_assoc := Quotient.ind fun x => Quotient.ind₂ fun y z => Quotient.sound (Rel.mul_assoc x y z)

/-- Canonical maps from the objects of the diagram. -/
def inclusion (j : J) : F.obj j →* Carrier F where
  toFun x := Quotient.mk _ (.of j x)
  map_one' := Quotient.sound (Rel.of_one j)
  map_mul' x y := Quotient.sound (Rel.of_mul j x y)

/-- The expression quotient receives the diagram. -/
def cocone : Cocone F where
  pt := .of (Carrier F)
  ι := {
    app j := CommMonCat.ofHom (inclusion F j)
    naturality := fun i j f => by
      ext x
      exact Quotient.sound (Rel.map f x) }

/-- Evaluate formal expressions in a cocone. -/
def eval (s : Cocone F) : Expr F → s.pt
  | .of j x => s.ι.app j x
  | .one => 1
  | .mul x y => eval s x * eval s y

theorem eval_rel (s : Cocone F) {x y : Expr F} (h : Rel F x y) :
    eval F s x = eval F s y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | mul _ _ ih₁ ih₂ => exact congrArg₂ (· * ·) ih₁ ih₂
  | map f x => exact congrArg (fun g => g x) (s.w f)
  | of_one => exact map_one _
  | of_mul => exact map_mul _ _ _
  | one_mul => exact one_mul _
  | mul_comm => exact mul_comm _ _
  | mul_assoc => exact mul_assoc _ _ _

/-- Evaluation descends to the quotient. -/
def desc (s : Cocone F) : Carrier F →* s.pt where
  toFun := Quotient.lift (eval F s) (fun _ _ => eval_rel F s)
  map_one' := rfl
  map_mul' := Quotient.ind₂ fun _ _ => rfl

/-- The expression quotient is the categorical colimit. -/
def isColimit : IsColimit (cocone F) where
  desc s := CommMonCat.ofHom (desc F s)
  fac s j := by ext x; rfl
  uniq s m h := by
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro x
    induction x using Quotient.ind with
    | _ x =>
      induction x with
      | of j x => exact congrArg (fun g => g x) (h j)
      | one => exact map_one (m.hom)
      | mul x y hx hy => exact (map_mul (m.hom) _ _).trans (congrArg₂ (· * ·) hx hy)

instance hasColimit : HasColimit F := ⟨⟨cocone F, isColimit F⟩⟩
instance hasColimitsOfShape : HasColimitsOfShape J CommMonCat.{u} where
  has_colimit _ := inferInstance
instance hasColimitsOfSize : HasColimitsOfSize.{v, u} CommMonCat.{u} where
  has_colimits_of_shape _ _ := inferInstance

/-- The empty ordinary diagram has the one-element monoid as colimit. -/
theorem empty_carrier_eq_one [IsEmpty J] (a : Carrier F) : a = 1 := by
  induction a using Quotient.ind with
  | _ a =>
    induction a with
    | of j _ => exact (isEmptyElim j : False).elim
    | one => rfl
    | mul a b ha hb =>
      exact (congrArg₂ (fun x y : Carrier F => x * y) ha hb).trans (one_mul 1)

instance [IsEmpty J] : Subsingleton (Carrier F) :=
  ⟨fun a b => (empty_carrier_eq_one F a).trans (empty_carrier_eq_one F b).symm⟩

instance emptyColimitSubsingleton [IsEmpty J] : Subsingleton (colimit F : CommMonCat) := by
  let e := (isColimit F).coconePointUniqueUpToIso (colimit.isColimit F)
  constructor
  intro a b
  have h : e.inv a = e.inv b := (empty_carrier_eq_one F (e.inv a)).trans (empty_carrier_eq_one F (e.inv b)).symm
  have h' := congrArg (fun z => e.hom z) h
  simpa using h'

end OrdinaryColimits

end UnpointedMonoidComparison
