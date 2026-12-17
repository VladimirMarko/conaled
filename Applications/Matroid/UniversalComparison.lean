import Applications.Matroid.WeakUniversal
import Applications.Matroid.Rescaling
import Applications.Matroid.SignatureOrthogonality

/-! # Comparing the weak and strong universal idylls -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients

namespace WeakCoefficientMatroid
variable {E F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F] {r : ℕ}

/-- Membership in the image of the forgetful map on projective classes. -/
def Long (P : WeakCoefficientMatroid F E r) : Prop :=
  ∃ Q : StrongCoefficientMatroid F E r, Q.toWeak = P

theorem long_mk (p : PluckerCoordinates F E r) (hp : p.Weak) :
    (mk p hp).Long ↔ p.Strong := by
  refine ⟨?_,fun h ↦ ⟨StrongCoefficientMatroid.mk p h,rfl⟩⟩
  rintro ⟨Q,hQ⟩
  induction Q using Quotient.inductionOn with
  | _ q =>
    obtain ⟨u,hu⟩ := mk_eq_mk.mp hQ.symm
    rw [hu]
    exact q.property.scale u

theorem long_low (P : WeakCoefficientMatroid F E r) (hr : r ≤ 2) : P.Long := by
  induction P using Quotient.inductionOn with
  | _ p => exact ⟨StrongCoefficientMatroid.mk p.val
      ((p.val.strong_iff_threeTerm_of_rank_le_two hr).mpr p.property.2),rfl⟩

theorem long_smul (P : WeakCoefficientMatroid F E r) (t : E → Fˣ) :
    (t • P).Long ↔ P.Long := by
  have aux (Q : WeakCoefficientMatroid F E r) (s : E → Fˣ) : Q.Long → (s • Q).Long := by
    rintro ⟨R,rfl⟩
    exact ⟨s • R,StrongCoefficientMatroid.toWeak_smul _ _⟩
  exact ⟨fun h ↦ by simpa using aux _ t⁻¹ h,aux _ t⟩

end WeakCoefficientMatroid

namespace Coefficients
/-- Enlarge the null ideal by admitting every sum with four or more
nonzero terms. No short relation changes. -/
def LongNull (F : Type*) := F

namespace LongNull
variable {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Band F]
  [CommGroupWithZero G] [NullRelation G] [Band G]

instance : CommGroupWithZero (LongNull F) := inferInstanceAs (CommGroupWithZero F)

def enlarged (s : Multiset F) : Prop := IsNull s ∨ 3 < nonzeroCount s

instance : NullRelation (LongNull F) := ⟨enlarged (F := F)⟩

section
variable {K : Type*} [CommGroupWithZero K] [NullRelation K] [Tract K]

private theorem pad {s t : Multiset K} (h : IsNull s) (hz : nonzeroCount t = 0) :
    IsNull (s + t) := by
  classical
  induction t using Multiset.induction_on with
  | empty => simpa
  | cons a t ih =>
    have ha := (nonzeroCount_eq_zero _).mp hz a (by simp)
    subst a
    simp only [nonzeroCount_cons,ite_true,add_zero] at hz
    simpa using ih hz

private theorem add {s t : Multiset K} (hs : enlarged s) (ht : enlarged t) : enlarged (s+t) := by
  rw [enlarged,nonzeroCount_add]
  by_cases h : 3 < nonzeroCount s + nonzeroCount t
  · exact .inr h
  have ha := hs.resolve_right (by omega)
  have hb := ht.resolve_right (by omega)
  have := Tract.nonzeroCount_ne_one _ ha
  have := Tract.nonzeroCount_ne_one _ hb
  left
  rcases show nonzeroCount s = 0 ∨ nonzeroCount t = 0 by omega with hz | hz
  · rw [add_comm]; exact pad hb hz
  exact pad ha hz

private theorem scale (a : K) {s : Multiset K} (h : enlarged s) :
    enlarged (s.map (a * ·)) := by
  by_cases ha : a = 0
  · exact Or.inl (by simp [ha])
  rcases h with h|h
  · exact Or.inl (Tract.scale (Units.mk0 _ ha) h)
  exact Or.inr (by rwa [nonzeroCount_map _ (fun x ↦ by simp [ha])])

private theorem partner (a : K) : ∃! b, enlarged (a ::ₘ b ::ₘ 0) := by
  classical
  refine ⟨Tract.epsilon * a,Or.inl (Tract.null_pair _),fun b hb ↦ ?_⟩
  have he := hb.resolve_right (by
    simp only [nonzeroCount_cons,nonzeroCount_zero]
    split_ifs <;> decide)
  have e := (Tract.nullFamily_pair_iff ![a,b] (i := 0) (j := 1)
    (by decide) (by intro k; fin_cases k <;> simp)).mp
  apply e
  simpa [NullFamily,Fin.univ_succ] using he

private theorem zero_cons (s : Multiset K) : enlarged (0 ::ₘ s) ↔ enlarged s := by
  classical
  simp [enlarged,nonzeroCount_cons]

/-- Enlarging a tract already gives an idyll. Keep this explicit so
the usual band instance has only one inference path. -/
theorem bandOfTract : Band (LongNull K) where
  empty := Or.inl (null_empty (F := K))
  zero_cons := zero_cons (K := K)
  add := add (K := K)
  scale := scale (K := K)
  unique_partner := partner (K := K)

end

instance : Band (LongNull F) :=
  let _ := tractOfBand F
  bandOfTract

instance : Tract (LongNull F) := tractOfBand _

def inclusion (F : Type*) [CommGroupWithZero F] [NullRelation F] : Hom F (LongNull F) where
  toMonoidWithZeroHom := MonoidWithZeroHom.id F
  map_null {s} h := Or.inl ((Multiset.map_id s).symm ▸ h)

omit [Band F] [Band G] in
theorem cancel {f g : Hom G F} (h : (inclusion F).comp f = (inclusion F).comp g) : f = g :=
  Hom.ext fun x ↦ congrArg (fun a : Hom G (LongNull F) ↦ a x) h

omit [Band F] in
theorem short_iff (s : Multiset F) (h : nonzeroCount s ≤ 3) :
    enlarged s ↔ IsNull s := or_iff_left (not_lt.mpr h)

omit [Band F] [Band G] in
/-- A multiplicative map to a group with zero carries all null sums
into the enlargement precisely when it preserves the short sums. -/
theorem preserves_iff (f : F →*₀ G) :
    ShortNull.Preserves f ↔ ∀ s : Multiset F, IsNull s → enlarged (s.map f) := by
  have hc := nonzeroCount_map f (fun _ ↦ map_eq_zero f)
  constructor
  · intro h s hs
    by_cases hn : nonzeroCount s ≤ 3
    · exact .inl (h s hs hn)
    exact .inr ((lt_of_not_ge hn).trans_eq (hc s).symm)
  intro h s hs hn
  exact (short_iff _ ((hc s).trans_le hn)).mp (h s hs)

/-- Moving the short restriction from source to target. -/
def transfer : Hom (ShortNull G) F ≃ Hom G (LongNull F) where
  toFun f :=
    { toMonoidWithZeroHom := f.toMonoidWithZeroHom
      map_null := fun h ↦ (preserves_iff _).mp (ShortNull.homEquiv f).property _ h }
  invFun f := ShortNull.homEquiv.symm ⟨f.toMonoidWithZeroHom,
    (preserves_iff _).mpr fun _ h ↦ f.map_null h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem transfer_square (f : Hom (ShortNull G) F) :
    (inclusion F).comp f = (transfer f).comp (ShortNull.forget G) := rfl

omit [Band F] in
theorem strong [Tract (LongNull F)] {E : Type*} [Finite E] {r : ℕ}
    (p : PluckerCoordinates (LongNull F) E r) (hp : p.Weak) : p.Strong := by
  let := Fintype.ofFinite E
  cases r with
  | zero => trivial
  | succ n =>
    intro x y
    by_cases hx : Function.Injective x
    case neg => exact p.null_of_repeated_long hx y
    by_cases h : (p.termSupport x y).ncard ≤ 3
    · exact (p.bounded_iff_termSupport hp 3).mp (p.bounded_three_iff.mpr hp.2) x y h
    have hc := (p.term_count_eq x y hx).symm ▸ Nat.lt_of_not_le h
    exact Or.inr hc

omit [Band F] in
theorem long [Tract (LongNull F)] {E : Type*} [Finite E] {r : ℕ} (P : WeakCoefficientMatroid (LongNull F) E r) :
    P.Long := by
  induction P using Quotient.inductionOn with
  | _ p => exact ⟨StrongCoefficientMatroid.mk p.val (strong p.val p.property),rfl⟩

end LongNull
end Coefficients

namespace PluckerBand.WeakRealization
open Realization
variable {E F : Type*} [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F]
  [Finite E] {M : _root_.Matroid E} {i j : Fin M.eRank.toNat → E}
  (hE : M.E = Set.univ) (hi : i ∈ bases M)

local notation "W" => Universal hE hi
local notation "S" => UniversalIdyll hE hi
local notation "w" => Subtype.val (universal hE hi)
local notation "s" => Subtype.val (Realization.universal hE hi)

/-- Classify the strong universal point with only its weak laws retained. -/
def comparison : Hom W S :=
  (classify hE hi).symm ⟨(s).toWeak,by
    rw [StrongCoefficientMatroid.native_toWeak]
    exact (Realization.universal hE hi).property⟩

theorem comparison_universal :
    WeakCoefficientMatroid.map (comparison hE hi) w = (s).toWeak :=
  congrArg Subtype.val ((classify hE hi).apply_symm_apply _)

theorem comparison_pivot (hj : j ∈ bases M) :
    (Realization.pivot hE hi hj).comp (comparison hE hj) =
      (comparison hE hi).comp (pivot hE hi hj) := by
  apply hom_ext hE hj
  rw [WeakCoefficientMatroid.map_comp,WeakCoefficientMatroid.map_comp,
    comparison_universal,pivot_universal,comparison_universal,
    ← StrongCoefficientMatroid.toWeak_map,Realization.pivot_universal]

theorem comparison_injective {f g : Hom S F}
    (h : f.comp (comparison hE hi) = g.comp (comparison hE hi)) : f = g := by
  have he := congrArg (fun a ↦ WeakCoefficientMatroid.map a w) h
  rw [WeakCoefficientMatroid.map_comp,WeakCoefficientMatroid.map_comp,
    comparison_universal,← StrongCoefficientMatroid.toWeak_map,
    ← StrongCoefficientMatroid.toWeak_map] at he
  apply (Realization.classify hE hi).injective
  exact Subtype.ext (StrongCoefficientMatroid.toWeak_injective he)

/-- Exactly the classes satisfying all long relations factor through the
strong universal idyll. The factor is unique. -/
theorem factor_iff (f : Hom W F) :
    (∃! g : Hom S F, g.comp (comparison hE hi) = f) ↔
      (WeakCoefficientMatroid.map f w).Long := by
  constructor
  · rintro ⟨g,rfl,_⟩
    refine ⟨StrongCoefficientMatroid.map g s,?_⟩
    rw [StrongCoefficientMatroid.toWeak_map,WeakCoefficientMatroid.map_comp,comparison_universal]
  rintro ⟨Q,hQ⟩
  have hn : Q.native = M := by
    rw [← StrongCoefficientMatroid.native_toWeak,hQ,WeakCoefficientMatroid.native_map]
    exact (universal hE hi).property
  obtain ⟨g,hg,_⟩ := Realization.initial hE hi Q hn
  have he : g.comp (comparison hE hi) = f := by
    apply hom_ext hE hi
    rw [WeakCoefficientMatroid.map_comp,comparison_universal,
      ← StrongCoefficientMatroid.toWeak_map,hg,hQ]
  exact ⟨g,he,fun a ha ↦ comparison_injective hE hi (ha.trans he.symm)⟩

def Invertible : Prop :=
  ∃ g : Hom S W, g.comp (comparison hE hi) = Hom.id W ∧
    (comparison hE hi).comp g = Hom.id S

theorem invertible_iff : Invertible hE hi ↔ (w).Long := by
  have h := factor_iff hE hi (Hom.id W)
  rw [WeakCoefficientMatroid.map_id] at h
  rw [← h]
  constructor
  · rintro ⟨g,hg,_⟩
    exact ⟨g,hg,fun a ha ↦ comparison_injective hE hi (ha.trans hg.symm)⟩
  rintro ⟨g,hg,_⟩
  refine ⟨g,hg,comparison_injective hE hi ?_⟩
  rw [Hom.comp_assoc,hg,Hom.comp_id,Hom.id_comp]

theorem invertible_low (hr : M.eRank.toNat ≤ 2) : Invertible hE hi :=
  (invertible_iff hE hi).mpr (WeakCoefficientMatroid.long_low _ hr)

include hE hi in
theorem long_of_invertible (h : Invertible hE hi) {r : ℕ} (hr : M.eRank.toNat = r)
    (P : WeakCoefficientMatroid F E r) (hp : P.native = M) : P.Long := by
  subst r
  obtain ⟨Q,hQ⟩ := (invertible_iff hE hi).mp h
  obtain ⟨f,rfl,_⟩ := initial hE hi P hp
  exact ⟨StrongCoefficientMatroid.map f Q,by rw [StrongCoefficientMatroid.toWeak_map,hQ]⟩

/-- Rescale the classified point, keeping its labelled support. -/
def rescale (f : Hom W F) (t : E → Fˣ) : Hom W F :=
  (classify hE hi).symm ⟨t • (classify hE hi f).val,by
    rw [WeakCoefficientMatroid.native_smul]
    exact (classify hE hi f).property⟩

theorem rescale_map (f : Hom W F) (t : E → Fˣ) :
    WeakCoefficientMatroid.map (rescale hE hi f t) w = t • WeakCoefficientMatroid.map f w :=
  congrArg Subtype.val ((classify hE hi).apply_symm_apply _)

theorem factor_rescale (f : Hom W F) (t : E → Fˣ) :
    (∃! g : Hom S F, g.comp (comparison hE hi) = rescale hE hi f t) ↔
      ∃! g : Hom S F, g.comp (comparison hE hi) = f := by
  rw [factor_iff,factor_iff,rescale_map,WeakCoefficientMatroid.long_smul]

/-- The short map question for the strong presentation has a different
comparison, landing in the short-generated ideal on its carrier. -/
def shortComparison : Hom W (ShortNull S) :=
  let P := ShortNull.weakEquiv.symm (s).toWeak
  (classify hE hi).symm ⟨P,by
    rw [← ShortNull.native_weakEquiv,show ShortNull.weakEquiv P = (s).toWeak from
      Equiv.apply_symm_apply _ _,StrongCoefficientMatroid.native_toWeak]
    exact (Realization.universal hE hi).property⟩

theorem shortComparison_universal :
    WeakCoefficientMatroid.map (shortComparison hE hi) w = ShortNull.weakEquiv.symm (s).toWeak :=
  congrArg Subtype.val ((classify hE hi).apply_symm_apply _)

theorem forget_shortComparison :
    (ShortNull.forget _).comp (shortComparison hE hi) = comparison hE hi := by
  apply hom_ext hE hi
  rw [WeakCoefficientMatroid.map_comp,shortComparison_universal,comparison_universal]
  exact ShortNull.weakEquiv.apply_symm_apply _

/-- For each target, short maps from the strong presentation classify
weak points precisely when precomposition here is bijective. -/
theorem ternary_strong_iff :
    (∀ P : WeakCoefficientMatroid F E M.eRank.toNat, P.native = M →
      ∃! f : {f : S →*₀ F // ShortNull.Preserves f},
        ShortNull.weakMap f.val f.property (s).toWeak = P) ↔
    Function.Bijective (fun g : Hom (ShortNull S) F ↦ g.comp (shortComparison hE hi)) := by
  let e : Hom (ShortNull S) F ≃ {f : S →*₀ F // ShortNull.Preserves f} := ShortNull.homEquiv
  have he (g : Hom (ShortNull S) F) :
      WeakCoefficientMatroid.map (g.comp (shortComparison hE hi)) w =
        ShortNull.weakMap (e g).val (e g).property (s).toWeak := by
    rw [WeakCoefficientMatroid.map_comp,shortComparison_universal]
    rfl
  constructor
  · intro h
    constructor
    · intro a b hab
      have hn := (classify hE hi (b.comp (shortComparison hE hi))).property
      apply e.injective
      exact (h _ hn).unique ((he a).symm.trans (congrArg (fun f ↦ WeakCoefficientMatroid.map f w) hab))
        (he b).symm
    intro f
    obtain ⟨a,ha,_⟩ := h _ (classify hE hi f).property
    obtain ⟨g,rfl⟩ := e.surjective a
    exact ⟨g,hom_ext hE hi ((he g).trans ha)⟩
  intro h P hp
  obtain ⟨f,hf,_⟩ := initial hE hi P hp
  obtain ⟨a,rfl⟩ := h.2 f
  refine ⟨e a,(he a).symm.trans hf,?_⟩
  intro b hb
  obtain ⟨g,rfl⟩ := e.surjective b
  exact congrArg e (h.1 (hom_ext hE hi (((he g).trans hb).trans hf.symm)))

omit [Tract F] in
/-- Move the short-map condition to the target. Every weak point there
is strong, so the strong universal property gives the missing factor. -/
theorem shortComparison_bijective :
    Function.Bijective (fun g : Hom (ShortNull S) F ↦ g.comp (shortComparison hE hi)) := by
  have square (g : Hom (ShortNull S) F) :
      (LongNull.inclusion F).comp (g.comp (shortComparison hE hi)) =
        (LongNull.transfer g).comp (comparison hE hi) := by
    rw [← Hom.comp_assoc,LongNull.transfer_square,Hom.comp_assoc,forget_shortComparison]
  constructor
  · intro a b hab
    apply LongNull.transfer.injective
    apply comparison_injective hE hi
    rw [← square,← square]
    exact congrArg (fun f : Hom W F ↦ (LongNull.inclusion F).comp f) hab
  intro f
  obtain ⟨a,ha,_⟩ := (factor_iff hE hi ((LongNull.inclusion F).comp f)).mpr (LongNull.long _)
  obtain ⟨g,rfl⟩ := LongNull.transfer.surjective a
  exact ⟨g,LongNull.cancel ((square g).trans ha)⟩

/-- With short-preserving maps the strong presentation also represents
weak points. Preservation of long relations does not follow. -/
theorem ternary_initial_strong (P : WeakCoefficientMatroid F E M.eRank.toNat)
    (hP : P.native = M) :
    ∃! f : {f : S →*₀ F // ShortNull.Preserves f},
      ShortNull.weakMap f.val f.property (s).toWeak = P :=
  (ternary_strong_iff hE hi).mpr (shortComparison_bijective hE hi) P hP

theorem short_inverse :
    ∃ g : Hom (ShortNull S) W, g.comp (shortComparison hE hi) = Hom.id W ∧
      (shortComparison hE hi).comp g = Hom.id (ShortNull S) := by
  obtain ⟨g,hg⟩ := (shortComparison_bijective hE hi).2 (Hom.id W)
  refine ⟨g,hg,(shortComparison_bijective hE hi).1 ?_⟩
  change g.comp (shortComparison hE hi) = Hom.id W at hg
  dsimp only
  rw [Hom.comp_assoc,hg,Hom.comp_id,Hom.id_comp]

/-- The two presentations have the same multiplicative elements. The
possible failure of invertibility concerns reflection of long sums. -/
theorem comparison_bijective : Function.Bijective (comparison hE hi) := by
  obtain ⟨g,hg,hg'⟩ := short_inverse hE hi
  rw [← forget_shortComparison]
  exact Function.bijective_iff_has_inverse.mpr ⟨(fun a : S ↦ g a),
    fun x ↦ congrArg (fun f : Hom W W ↦ f x) hg,
    fun y ↦ congrArg (fun f : Hom (ShortNull S) (ShortNull S) ↦ f y) hg'⟩

/-- The strong presentation admits no additional long sums precisely
when comparing full coefficient maps already gives an isomorphism. -/
theorem invertible_iff_generated :
    Invertible hE hi ↔ ∀ t : Multiset S, IsNull t → ShortNull.Generated t := by
  obtain ⟨g,hg,hg'⟩ := short_inverse hE hi
  constructor
  · rintro ⟨a,_,ha⟩ t ht
    let b := (shortComparison hE hi).comp a
    have he : (ShortNull.forget S).comp b = Hom.id S := by
      unfold b
      rw [← Hom.comp_assoc,forget_shortComparison,ha]
    have hb : (fun x ↦ b x) = @id S :=
      funext fun x ↦ congrArg (fun f : Hom S S ↦ f x) he
    have hn : ShortNull.Generated (F := S) (t.map (fun x ↦ b x)) := b.map_null ht
    rwa [hb,Multiset.map_id] at hn
  intro ht
  let a : Hom S (ShortNull S) :=
    { toMonoidWithZeroHom := MonoidWithZeroHom.id S
      map_null := fun {t} h ↦ (Multiset.map_id t).symm ▸ ht t h }
  refine ⟨g.comp a,?_,?_⟩
  · rw [Hom.comp_assoc,show a.comp (comparison hE hi) = shortComparison hE hi from ?_,hg]
    rw [← forget_shortComparison]
    rfl
  rw [← forget_shortComparison,Hom.comp_assoc,← Hom.comp_assoc (shortComparison hE hi),hg',
    Hom.id_comp]
  rfl

end PluckerBand.WeakRealization
end Applications.Matroid
