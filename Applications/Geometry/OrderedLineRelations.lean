import Applications.Geometry.BandLinePullback
import Applications.Matroid.OrderedCharts

/-! # Ordered alternating sections and their tensor-square equations -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open CategoryTheory TopologicalSpace Opposite BandScalarSheaf BandLine
universe u v
namespace Applications.Matroid.PluckerBand
open Coefficients
variable {E : Type v} {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
  {r n : ℕ} (L : Line O)

/-- The sign acts through the scalars of the tensor square. -/
def sectionTerms (s : (Fin (n+1) → E) → L.Sections ⊤) (x : Fin (n+2) → E)
    (y : Fin n → E) (i : Fin (n+2)) : (L.tensor L).Sections ⊤ :=
  (L.tensor L).action.smul ⊤ (Band.negative 1 ^ (i.val+1))
    (L.tensorPair L ⊤ (s (x ∘ i.succAbove)) (s (Fin.cons (x i) y)))

def SectionRelations : {r : ℕ} → ((Fin r → E) → L.Sections ⊤) → Prop
  | 0, _ => True
  | _+1, s => ∀ x y, (L.tensor L).Null (Finset.univ.val.map (sectionTerms L s x y))

structure SectionLaws (s : (Fin r → E) → L.Sections ⊤) : Prop where
  repeated : ∀ x i j, i ≠ j → x i = x j → s x = L.action.zero ⊤
  swap : ∀ x i j, i ≠ j → s (x ∘ Equiv.swap i j) = L.negative (s x)
  strong : SectionRelations L s

variable {L} {Y : TopCat.{u}} {R : TopCat.Sheaf BandCat.{u} Y} (f : ScalarMap O R)

theorem pull_terms (s : (Fin (n+1) → E) → L.Sections ⊤) (x : Fin (n+2) → E) (y : Fin n → E)
    (i : Fin (n+2)) :
    (L.pullbackTensor L f).hom.hom.app (op (f.pre ⊤))
      ((L.tensor L).pullbackSection f ⊤ (sectionTerms L s x y i)) =
    sectionTerms (L.pullback f) (fun j => L.pullbackSection f ⊤ (s j)) x y i := by
  unfold sectionTerms
  rw [Line.pullbackSection,Semilinear.map_smul,Action.Hom.map_smul]
  have he (a : O.1.obj (op ⊤)) (k : ℕ) :
      f.app (le_refl (f.pre ⊤)) (a^k) = f.app (le_refl (f.pre ⊤)) a ^ k :=
    map_pow (f.app _).toMonoidWithZeroHom a k
  rw [he,Hom.map_bandNegative,Hom.map_one]
  exact congrArg _ (L.pullbackTensor_pair L f ⊤ _ _)

theorem SectionLaws.pullback {s : (Fin r → E) → L.Sections ⊤} (h : SectionLaws L s) :
    SectionLaws (L.pullback f) (fun j => L.pullbackSection f ⊤ (s j)) where
  repeated x i j hn he := by
    rw [h.repeated x i j hn he]
    exact (L.pullUnit f).map_zero _
  swap x i j hn := by rw [h.swap x i j hn,Line.pullbackSection_negative]; rfl
  strong := by
    cases r with
    | zero => trivial
    | succ n =>
      intro x y
      have ht := Line.map_null (L.pullbackTensor L f).hom
        ((L.tensor L).pullbackSection_null f (h.strong x y))
      simp only [Multiset.map_map,Function.comp_def,pull_terms] at ht
      exact ht

variable {J : Type u} (U : J → Opens X) (cover : ∀ x : X, ∃ j, x ∈ U j)
  (e : ∀ j, Frame L.action (U j))

def coefficients (s : (Fin r → E) → L.Sections ⊤) (j : J) (i : Fin r → E) :
    O.1.obj (op (U j)) :=
  ((e j).equiv (U j) le_rfl).symm (L.action.restrict le_top (s i))

theorem frame_terms (s : (Fin (n+1) → E) → L.Sections ⊤) (x : Fin (n+2) → E) (y : Fin n → E)
    (j : J) (i : Fin (n+2)) :
    ((L.tensorFrameOnCover L U cover e e j).equiv (U j) le_rfl).symm
      ((L.tensor L).action.restrict le_top (sectionTerms L s x y i)) =
      terms (coefficients U e s j) x y i := by
  let g := O.1.map (homOfLE (show U j ≤ ⊤ from le_top)).op
  have he (a : O.1.obj (op ⊤)) (k : ℕ) : g (a^k) = g a ^ k :=
    map_pow g.toMonoidWithZeroHom a k
  have hr (a : O.1.obj (op ⊤)) (t : (L.tensor L).Sections ⊤) :
      (L.tensor L).action.restrict (show U j ≤ ⊤ from le_top) ((L.tensor L).action.smul ⊤ a t) =
      (L.tensor L).action.smul (U j) (g a) ((L.tensor L).action.restrict le_top t) :=
    (L.tensor L).action.restrict_smul _ _ _
  rw [sectionTerms,hr,he,Hom.map_bandNegative,Hom.map_one,Frame.symm_smul,
    Line.tensorPair_restrict,Line.tensorFrameOnCover_pair,terms,mul_assoc]
  rfl

include cover in
theorem frame_relations_iff (s : (Fin r → E) → L.Sections ⊤) :
    SectionRelations L s ↔ ∀ j, Strong (coefficients U e s j) := by
  cases r with
  | zero => simp [SectionRelations,Strong]
  | succ n =>
    constructor
    · intro hs j x y
      have h := (L.tensor L).null_restrict (show U j ≤ ⊤ from le_top) (hs x y)
      have he := ((L.tensor L).null_iff_frame (L.tensorFrameOnCover L U cover e e j) _).mp h
      simp only [Multiset.map_map,Function.comp_def,frame_terms] at he
      exact he
    intro hs x y
    apply (L.tensor L).null_of_cover U ⊤ (fun _ => le_top) (fun x _ => cover x)
    intro j
    apply ((L.tensor L).null_iff_frame (L.tensorFrameOnCover L U cover e e j) _).mpr
    simp only [Multiset.map_map,Function.comp_def,frame_terms]
    exact hs j x y

include cover in
theorem frame_laws_iff (s : (Fin r → E) → L.Sections ⊤) :
    SectionLaws L s ↔ ∀ j, ∃ p : Point (O.1.obj (op (U j))) E r, p.val = coefficients U e s j := by
  have hz (j) : L.action.restrict (show U j ≤ ⊤ from le_top) (L.action.zero ⊤) =
      L.action.zero (U j) := L.action.restrict_zero _
  constructor
  · intro h j
    refine ⟨⟨coefficients U e s j,?_,?_,(frame_relations_iff U cover e s).mp h.strong j⟩,rfl⟩
    · intro x a b hn he
      rw [coefficients,h.repeated x a b hn he,hz,Frame.symm_zero]
    intro x a b hn
    rw [coefficients,h.swap x a b hn,Line.restrict_negative,Line.frame_negative]
    rfl
  intro h
  choose p hp using h
  have eq (a b : L.Sections ⊤) (hab : ∀ j, L.action.restrict (show U j ≤ ⊤ from le_top) a =
      L.action.restrict le_top b) : a = b :=
    L.action.sheaf.eq_of_locally_eq' U ⊤ (fun _ => homOfLE le_top)
      (fun x _ => Opens.mem_iSup.mpr (cover x)) a b hab
  constructor
  · intro x a b hn he
    apply eq
    intro j
    apply ((e j).equiv (U j) le_rfl).symm.injective
    rw [hz,Frame.symm_zero]
    exact (congrFun (hp j) x).symm.trans ((p j).repeated x a b hn he)
  · intro x a b hn
    apply eq
    intro j
    apply ((e j).equiv (U j) le_rfl).symm.injective
    rw [Line.restrict_negative,Line.frame_negative]
    exact (congrFun (hp j) _).symm.trans (((p j).swap x a b hn).trans
      (congrArg Band.negative (congrFun (hp j) _)))
  apply (frame_relations_iff U cover e s).mpr
  intro j
  rw [← hp j]
  exact (p j).strong

end Applications.Matroid.PluckerBand
