import Applications.Geometry.FoundationSquare

/-! # Strong realizations by pullback from the strong foundation -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.WeakFoundation
open Coefficients ExchangeNormalization PluckerBand Realization WeakRealization
open CategoryTheory Limits BandScheme BandAffineMaps
universe u
variable {E : Type u} [Finite E] {M : _root_.Matroid E}
  {i : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  (c : Choice M M.eRank.toNat)

local notation "P" => presentation hE hi c
local notation "Q" => StrongFoundation.presentation hE hi c

theorem comparison_points {X : BandSpace.Space.{u}} (f : X ⟶ affine (UniversalIdyll hE hi)) :
    let v := (Q).split (X.enrichment.obj ⊤) (bandGlobalPull f)
    (P).split (X.enrichment.obj ⊤) (bandGlobalPull (f ≫ specMap (comparison hE hi))) =
      (v.1.comp (comparisonBase hE hi c),v.2) := by
  rw [comparison_eq hE hi c]
  rw [bandGlobalPull_target]
  exact (P).split_extend Q _ (R := X.enrichment.obj ⊤) (bandGlobalPull f)

def toBase : affineBase (Universal hE hi) ⟶ affineBase (Carrier hE hi c) :=
  specMap (P).base

def changeBase : affineBase (StrongFoundation.Carrier hE hi c) ⟶ affineBase (Carrier hE hi c) :=
  specMap (comparisonBase hE hi c)

def forgetStrong : scheme i (bases M) ⟶ affineBase (Universal hE hi) :=
  specMap (comparison hE hi)

def restrictStrong : scheme i (bases M) ⟶ affineBase (StrongFoundation.Carrier hE hi c) :=
  StrongFoundation.toBase hE hi c

theorem square :
    forgetStrong hE hi ≫ toBase hE hi c = restrictStrong hE hi c ≫ changeBase hE hi c :=
  (specMap_comp (P).base (comparison hE hi)).symm.trans
    ((congrArg specMap (comparison_base hE hi c)).trans (specMap_comp _ _))

def cone : PullbackCone (toBase hE hi c) (changeBase hE hi c) :=
  PullbackCone.mk _ _ (square hE hi c)

theorem lift_unique (s : PullbackCone (toBase hE hi c) (changeBase hE hi c)) :
    ∃! l : s.pt ⟶ scheme i (bases M),
      l ≫ forgetStrong hE hi = s.fst ∧ l ≫ restrictStrong hE hi c = s.snd := by
  unfold forgetStrong
  rw [comparison_eq hE hi c]
  exact (P).lift_unique Q (comparisonBase hE hi c) s.pt.locallyAffine s.fst s.snd s.condition

/-- Pulling back the weak realization scheme along the foundation map
imposes exactly the strong relations. -/
def pullbackLimit : IsLimit (cone hE hi c) :=
  PullbackCone.IsLimit.mk (square hE hi c)
    (fun s ↦ (lift_unique hE hi c s).exists.choose)
    (fun s ↦ (lift_unique hE hi c s).exists.choose_spec.1)
    (fun s ↦ (lift_unique hE hi c s).exists.choose_spec.2)
    (fun s _ hf hg ↦ (lift_unique hE hi c s).unique ⟨hf,hg⟩
      (lift_unique hE hi c s).exists.choose_spec)

end Applications.Matroid.WeakFoundation
