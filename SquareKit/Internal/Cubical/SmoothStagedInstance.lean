import SquareKit.Internal.Cubical.SmoothStagedChange
import SquareKit.Internal.Cubical.SmoothRuleInstance

/-! Supply the arguments of an induction instance to the staged Family.
The parameter maps of the instance determine the new input square. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf SectionSpace Recenter
universe u
namespace Realized
variable {A X : Context.{u}} {r : X ⟶ A} {x : A ⟶ X}
    {U M T : Ordinary.{u}} {i : δ X ⟶ T} {p : T ⟶ δ A}
    {R : Presentation (delta r) (delta x) i p}
    {d : M ⟶ U} {G : Composition d} {hg : G.Lawful}
    {P : δ X ⟶ U} {z : δ A ⟶ M}
    {hz : z ≫ d = delta x ≫ P} {θ : T ⟶ U} {w : i ≫ θ = P}
    {S : Solution x P d z} {Y B : Ordinary.{u}}

def Reads (R : Presentation (delta r) (delta x) i p) (hg : G.Lawful)
    (hz : z ≫ d = delta x ≫ P) (w : i ≫ θ = P)
    (S : Solution x P d z) (b : B ⟶ δ A) (a : Y ⟶ δ X) (v : Y ⟶ M) (L : Line B M) : Prop :=
  let k := IsPullback.of_hasPullback d θ
  let c := k.lift z (delta x ≫ i) (by rw [hz, Category.assoc, w])
  ∃ I : Induction (Composition.pull hg k) (delta x ≫ i) p c,
    I.path = R.center.path ∧
    S.value = i ≫ I.lift.atEnd true ≫ pullback.fst d θ ∧ S.beta = I.beta.post (pullback.fst d θ) ∧
    v = ((I.lift.reindex (a ≫ i)).atEnd true) ≫ pullback.fst d θ ∧
    L = (I.beta.reindex b).post (pullback.fst d θ)

theorem read (H : Realized R hg hz w S)
    {b : B ⟶ δ A} {a : Y ⟶ δ X} {v : Y ⟶ M} {L : Line B M}
    (e : v = a ≫ S.value) (l : L = S.beta.reindex b) :
    Reads R hg hz w S b a v L := by
  obtain ⟨I, q, u, t⟩ := H
  exact ⟨I, q, u, t, e.trans (congrArg (a ≫ ·) u), l.trans (congrArg (Line.reindex · b) t)⟩

end Realized

namespace Binding
variable {A X K : Context.{u}} {r : X ⟶ A} {x : A ⟶ X} {π : A ⟶ K} {hx : x ≫ r = 𝟙 _}
    {U M T B : Ordinary.{u}} {p : T ⟶ δ A} {d : M ⟶ U}
    {j : δ X ⟶ B} {l : B ⟶ T} {Q : LocalOperations d}
    {D : Presentation (delta r) (delta x) (j ≫ l) p}
    {I : Universal j (l ≫ p) (toUnit U)} {O : Universal l p (toUnit U)}
    (J : Binding D π hx Q)

variable {A' X' K' : Context.{u}} {r' : X' ⟶ A'} {x' : A' ⟶ X'} {π' : A' ⟶ K'}
    {s : K' ⟶ K} {m : A' ⟶ A} {n : X' ⟶ X}
    {M' U' : Ordinary.{u}} {d' : M' ⟶ U'} {f : M' ⟶ M} {g : U' ⟶ U}
    {P : δ X' ⟶ U'} {z : δ A' ⟶ M'}
    (V : Instance J.rule π' r' x' s m n f g P d' z)

abbrev finalProjection :=
  pullback.snd (pullback.snd p (delta (forget π r U))) (delta (toFirst π r x hx U d))

abbrev at_first := IsPullback.of_hasPullback (finalProjection (p := p) (π := π) (hx := hx) (d := d))
  (delta V.firstMap)

def atPath :=
  (J.at_first V).lift (delta V.pathMap ≫ J.afterDatum.leaf) (delta r') (by
    rw [Category.assoc, show J.afterDatum.leaf ≫ finalProjection = _ from J.afterDatum.pulled.over]
    exact (constant_square V.pathSquare).w)

theorem atPath_over : J.atPath V ≫ pullback.snd _ _ = delta r' :=
  (J.at_first V).lift_snd _ _ _

theorem atPath_square :
    IsPullback (J.atPath V) (delta V.pathMap) (pullback.fst _ (delta V.firstMap)) J.afterDatum.leaf :=
  IsPullback.of_right (by
    rw [J.atPath_over, show J.afterDatum.leaf ≫ finalProjection = _ from J.afterDatum.pulled.over]
    exact (constant_square V.pathSquare).flip) ((J.at_first V).lift_fst _ _ _) (J.at_first V).flip

abbrev argumentMap := TwoSteps.Change.along
  (datum_square.paste_vert (parameter_square (p := p) (π := π) (r := r) (U := U)))
  (J.afterDatum.square.paste_vert J.before.square) (J.at_first V).flip (J.atPath_square V)

abbrev Supplied (I : Universal j (l ≫ p) (toUnit U)) (O : Universal l p (toUnit U)) :=
  TwoSteps ((J.at_first V).flip.paste_vert (datum_square.paste_vert
    (parameter_square (p := p) (π := π) (r := r) (U := U))))
    ((J.atPath_square V).paste_vert (J.afterDatum.square.paste_vert J.before.square))
    I O (P ≫ g) ((J.argumentMap V).total ≫ J.datumMap.total ≫ J.familyName)

theorem at_center (u : x' ≫ r' = 𝟙 _) :
    ∃ H : Centered (pullback.snd _ (delta V.firstMap)) (delta x' ≫ J.atPath V),
      H.path.post (J.argumentMap V).total =
        J.afterDatum.pulled.center.path.reindex (J.argumentMap V).total ∧
      H.square.post (J.argumentMap V).total =
        J.afterDatum.pulled.center.square.reindex (cylinderMap (delta V.firstMap)) := by
  apply J.afterDatum.pulled.center.pull (J.at_first V)
  · rw [Category.assoc, J.atPath_over]
    exact congrArg delta u
  · rw [Category.assoc, (J.atPath_square V).w, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun m => delta m ≫ J.afterDatum.leaf) V.diagonal

theorem supply (R : Diagonal.Along hx D I O J.before J.familyName) :
    ∃ (S : J.After I O) (W : J.Supplied V I O),
      W.first.result.value = (J.argumentMap V).mid ≫ S.first.result.value ∧
      W.first.result.value = (J.datumMap.paste (J.argumentMap V)).mid ≫ R.first.result.value ∧
      J.atPath V ≫ (J.argumentMap V).total ≫ J.datumMap.total ≫ J.familyName = P ≫ g :=
  J.datumMap.twice (J.argumentMap V) R
    ((Category.assoc _ _ _).trans V.motive_eq)

theorem read :
    Realized.Reads J.afterDatum.pulled Q.lawful (datum_over π r x hx U d)
      (J.afterDatum.family_leaf J.computes) J.rule (delta V.firstMap) (delta V.pathMap)
      (V.value ≫ f) (V.beta.post f) :=
  J.transport.read V.value_eq V.beta_eq

end Binding
end SquareKit.Cubical.SmoothModes.Crisp.Diagonal
