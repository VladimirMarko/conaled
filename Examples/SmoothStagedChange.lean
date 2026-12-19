import SquareKit.Internal.Cubical.SmoothStagedInstance

/-! Classify an open motive at a changed type. Both Family matches
use the parameters that produce the value and the computation line. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothStagedChange
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling SectionSpace Recenter Mixed Decoding Crisp Diagonal
universe u

variable {A X K : Context.{u+1}} {r : X ⟶ A} {x : A ⟶ X} {π : A ⟶ K} {hx : x ≫ r = 𝟙 _}
    {T B : Ordinary.{u+1}} {p : T ⟶ δ A} {j : δ X ⟶ B} {l : B ⟶ T}
    {D : Presentation (delta r) (delta x) (j ≫ l) p}
    {I : Universal j (l ≫ p) (toUnit PatchCode.V.{u})}
    {O : Universal l p (toUnit PatchCode.V.{u})}
    (J : Binding D π hx decoderOps.{u}) (R : Diagonal.Along hx D I O J.before J.familyName)

theorem intermediate (S : J.After I O) :
    S.first.result.value = J.datumMap.mid ≫ R.first.result.value ∧
    enter (J.afterDatum.square.paste_vert J.before.square) ≫ S.first.result.value =
      Diagonal.family π r x hx _ localMap ∧
    J.afterDatum.leaf ≫ J.datumMap.total ≫ J.familyName = Diagonal.family π r x hx _ localMap :=
  J.intermediate R S

theorem enter_first :
    enter (J.afterDatum.square.paste_vert J.before.square) ≫ J.datumMap.mid =
      J.datumMap.input ≫ enter J.before.square :=
  J.datumMap.enter_mid

theorem identity :
    (TwoSteps.Change.identity (Binding.parameter_square (p := p) (π := π) (r := r) (U := PatchCode.V.{u}))
      J.before.square).mid = 𝟙 _ :=
  TwoSteps.Change.mid_id

variable {A' X' K' : Context.{u+1}} {r' : X' ⟶ A'} {x' : A' ⟶ X'} {π' : A' ⟶ K'}
    {s : K' ⟶ K} {m : A' ⟶ A} {n : X' ⟶ X}
    (h : IsPullback m π' π s) (k : IsPullback n r' r m)
    (u₀ : x' ≫ r' = 𝟙 _) (v : x' ≫ n = m ≫ x)
    {M' U' : Ordinary.{u+1}} {d' : M' ⟶ U'} {P : δ X' ⟶ U'} {z : δ A' ⟶ M'}
    (Q : LocalOperations d') (a : SmallFibers.{u+1,u} d') (e : z ≫ d' = delta x' ≫ P)

abbrev changed := (AtType.generic hx J.rule).pre h k u₀ v

abbrev ChangedResult (P : δ X' ⟶ U') (z : δ A' ⟶ M') :=
  Instance J.rule π' r' x' (s ≫ 𝟙 _) (m ≫ 𝟙 _) (n ≫ 𝟙 _) (classifyLocal a Q).map
    (classifyLocal a Q).code P d' z

include h k u₀ v e in
theorem run : Nonempty (ChangedResult J (π' := π') (r' := r') (x' := x') (s := s) (m := m) (n := n) Q a P z) :=
  (changed J h k u₀ v).run Q a e

variable (V : Instance J.rule π' r' x' s m n (classifyLocal a Q).map (classifyLocal a Q).code P d' z)

theorem both :
    ∃ (S : J.After I O) (W : J.Supplied V I O),
      W.first.result.value = (J.argumentMap V).mid ≫ S.first.result.value ∧
      W.first.result.value = (J.datumMap.paste (J.argumentMap V)).mid ≫ R.first.result.value ∧
      J.atPath V ≫ (J.argumentMap V).total ≫ J.datumMap.total ≫ J.familyName =
        P ≫ (classifyLocal a Q).code :=
  J.supply V R

include u₀ in
theorem center :
    ∃ H : Centered (pullback.snd _ (delta V.firstMap)) (delta x' ≫ J.atPath V),
      H.path.post (J.argumentMap V).total =
        J.afterDatum.pulled.center.path.reindex (J.argumentMap V).total ∧
      H.square.post (J.argumentMap V).total =
        J.afterDatum.pulled.center.square.reindex (cylinderMap (delta V.firstMap)) :=
  J.at_center V u₀

theorem transport :
    Realized.Reads J.afterDatum.pulled decoderOps.lawful (datum_over π r x hx _ localMap)
      (J.afterDatum.family_leaf J.computes) J.rule (delta V.firstMap) (delta V.pathMap)
      (V.value ≫ (classifyLocal a Q).map) (V.beta.post (classifyLocal a Q).map) :=
  J.read V

include h k u₀ v e R in
theorem classified :
    ∃ V : ChangedResult J (π' := π') (r' := r') (x' := x') (s := s) (m := m) (n := n) Q a P z,
      Nonempty (J.Supplied V I O) ∧
      Realized.Reads J.afterDatum.pulled decoderOps.lawful (datum_over π r x hx _ localMap)
        (J.afterDatum.family_leaf J.computes) J.rule (delta V.firstMap) (delta V.pathMap)
        (V.value ≫ (classifyLocal a Q).map) (V.beta.post (classifyLocal a Q).map) := by
  obtain ⟨W⟩ := run J h k u₀ v Q a e
  obtain ⟨_, S, _⟩ := J.supply W R
  exact ⟨W, ⟨S⟩, J.read W⟩

end Examples.SmoothStagedChange
