import SquareKit.Internal.Cubical.SmoothLineTransport
import SquareKit.Internal.Cubical.SmoothCodePath
import SquareKit.Internal.Cubical.SmoothPatchConnection

/-! The internal forward map and its computation on local Glue lines. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u

namespace LineTransport
variable {M B W T A : Ordinary.{u}} {p : M ⟶ B}
    {t : T ⟶ W} {a : A ⟶ W} {α : T ⟶ M} {β : A ⟶ M}
    {F : Composition p} (hF : F.Lawful) (c : Bool → (W ⟶ B))
    (s : IsPullback α t p (c false)) (q : IsPullback β a p (c true))

theorem paths (c : Bool → (W ⟶ B)) : Vertical.Along (toUnit B) (toUnit W) c := ⟨fun _ => rfl⟩
abbrev generic := (paths c).line (𝟙 _)
abbrev source := (IsPullback.of_hasPullback t (paths c).display)
abbrev target := (IsPullback.of_hasPullback a (paths c).display)

theorem end_eq (i) : (generic c).atEnd i = (paths c).display ≫ c i := by
  rw [generic, Vertical.Along.line_end, Category.id_comp]

include s in
theorem start : IsPullback ((pullback.fst t (paths c).display) ≫ α)
    (pullback.snd _ _) p ((generic c).atEnd false) := by
  rw [end_eq]
  exact (source c).paste_horiz s

include q in
theorem finish : IsPullback ((pullback.fst a (paths c).display) ≫ β)
    (pullback.snd _ _) p ((generic c).atEnd true) := by
  rw [end_eq]
  exact (target c).paste_horiz q

abbrev action := map (generic c) hF (start c s) (finish c q)

theorem represents :
    ∃ z : (paths c).total ⟶ EquivalenceSpace.total t a,
      EquivalenceSpace.Represents t a (paths c).display z
        (pullback.snd _ _) (pullback.snd _ _) (action hF c s q)
        (pullback.fst _ _) (pullback.fst _ _) :=
  package (source c) (target c) (Classical.choice (inverse hF _ (start c s) (finish c q)))
    (Composition.pull_lawful hF (start c s)) (Composition.pull_lawful hF (finish c q))

/-- Choose the contraction data once over the generic path. -/
def pathToEquiv := (represents hF c s q).choose

theorem pathToEquiv_over :
    pathToEquiv hF c s q ≫ EquivalenceSpace.display t a = (paths c).display :=
  (represents hF c s q).choose_spec.2.1

/-- Precise remaining univalence claim for this forward map. -/
def Univalent : Prop :=
  Nonempty (VerticalInverse (paths c).display (EquivalenceSpace.display t a)
    (pathToEquiv hF c s q))

include s q in
/-- Evaluate the generic map on an arbitrary parameter and endpoint squares. -/
theorem apply {P X Y : Ordinary.{u}} {i : P ⟶ W} {r : X ⟶ P} {b : Y ⟶ P}
    {j : X ⟶ T} {k : Y ⟶ A} (l : IsPullback j r t i) (m : IsPullback k b a i)
    (z : P ⟶ (paths c).total) (w : z ≫ (paths c).display = i)
    (L : Line P B) (d : (generic c).reindex z = L)
    (u : IsPullback (j ≫ α) r p (L.atEnd false)) (v : IsPullback (k ≫ β) b p (L.atEnd true)) :
    EquivalenceSpace.Represents t a i (z ≫ pathToEquiv hF c s q) r b (map L hF u v) j k := by
  subst i L
  let x := pullback.lift j (r ≫ z) (l.w.trans (Category.assoc _ _ _).symm)
  let y := pullback.lift k (b ≫ z) (m.w.trans (Category.assoc _ _ _).symm)
  have lx : IsPullback x r (pullback.snd t (paths c).display) z := by
    apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (source c)
    rw [pullback.lift_fst]; exact l
  have my : IsPullback y b (pullback.snd a (paths c).display) z := by
    apply IsPullback.of_right _ (pullback.lift_snd _ _ _) (target c)
    rw [pullback.lift_fst]; exact m
  have xj : x ≫ pullback.fst _ _ = j := pullback.lift_fst _ _ _
  have yk : y ≫ pullback.fst _ _ = k := pullback.lift_fst _ _ _
  have aux {n n' : X ⟶ M} {e e' : Y ⟶ M} (en : n = n') (ee : e = e')
      (u' : IsPullback n r p (((generic c).reindex z).atEnd false))
      (v' : IsPullback e b p (((generic c).reindex z).atEnd true))
      (u'' : IsPullback n' r p (((generic c).reindex z).atEnd false))
      (v'' : IsPullback e' b p (((generic c).reindex z).atEnd true)) :
      map _ hF u' v' = map _ hF u'' v'' := by subst n' e'; rfl
  have f := (Category.assoc x (pullback.fst _ _) α).symm.trans (congrArg (· ≫ α) xj)
  have g := (Category.assoc y (pullback.fst _ _) β).symm.trans (congrArg (· ≫ β) yk)
  have a' := pre hF (generic c) (start c s) (finish c q) lx my
    (f.symm ▸ u) (g.symm ▸ v)
  rw [aux f g _ _ u v] at a'
  have e := restrict (represents hF c s q).choose_spec lx my (over hF _ u v) a'
  rw [xj, yk] at e
  exact e
end LineTransport

namespace Mixed.Decoding
open PatchCode
variable {W T A : Ordinary.{u+1}} {t : T ⟶ W} {a : A ⟶ W} {e : T ⟶ A}
    {c d : W ⟶ V} {α : T ⟶ E} {β : A ⟶ E}

theorem local_transport (s : IsPullback α t localMap c) (q : IsPullback β a localMap d)
    (v : VerticalInverse t a e) :
    ∃ (L : Line W V) (z : L.atEnd false = c) (o : L.atEnd true = d) (H : Line T A),
      H.Above a (Line.const t) ∧ H.atEnd false = e ∧
      H.atEnd true = LineTransport.map L local_lawful (z.symm ▸ s) (o.symm ▸ q) := by
  obtain ⟨J, j₀, j₁, h⟩ := code_path_transport
    (s.paste_horiz forget_square) (q.paste_horiz forget_square) v
  obtain ⟨L, l, z, o⟩ := lift_line J j₀.symm j₁.symm
  subst c d
  let K := LineTransport.forward L Decoding.localComposition s
  have k : K.Above localMap (L.reindex t) := Composition.followLine_over _ local_lawful _
  refine ⟨L, rfl, rfl, h (K.post dropTotal) _ ?_ ?_ ?_ (LineTransport.over local_lawful L s q)⟩
  · intro X I x r
    exact (Patching.square forget_square.w (K.val x r)).trans
      ((congrArg (atLabel drop) (k x r)).trans (l (atLabel t x) r))
  · exact congrArg (· ≫ dropTotal) (show K.atEnd false = α from
      Composition.followLine_start _ local_lawful _)
  · exact (congrArg (· ≫ dropTotal) (LineTransport.label local_lawful L s q).symm).trans
      (Category.assoc _ _ _)

open LineTransport EquivalenceSpace
variable (ends : Bool → (W ⟶ V)) (s : IsPullback α t localMap (ends false))
    (q : IsPullback β a localMap (ends true))

include s q in
/-- A single inverse candidate on the whole internal object. The path below
compares functions. It does not identify their contraction data. -/
theorem local_ua :
    ∃ (u : EquivalenceSpace.total t a ⟶ (paths ends).total),
      u ≫ (paths ends).display = EquivalenceSpace.display t a ∧
      let i := EquivalenceSpace.display t a
      let r := pullback.snd t i
      let b := pullback.snd a i
      ∃ (g f : pullback t i ⟶ pullback a i) (H : Line (pullback t i) (pullback a i)),
        Represents t a i (𝟙 _) r b g (pullback.fst _ _) (pullback.fst _ _) ∧
        Represents t a i (u ≫ pathToEquiv local_lawful ends s q) r b f
          (pullback.fst _ _) (pullback.fst _ _) ∧
        H.Above b (Line.const r) ∧ H.atEnd false = g ∧ H.atEnd true = f := by
  let i := EquivalenceSpace.display t a
  let l := IsPullback.of_hasPullback t i
  let m := IsPullback.of_hasPullback a i
  obtain ⟨g, hg, ⟨v⟩⟩ := LineTransport.read l m (𝟙 _) (Category.id_comp _)
  obtain ⟨L, z, o, H, hH, h₀, h₁⟩ :=
    local_transport (l.paste_horiz s) (m.paste_horiz q) v
  obtain ⟨u, w, e⟩ := (paths ends).line_exists i L (fun _ _ => rfl)
    (by intro j; cases j; exact z; exact o)
  have d : (LineTransport.generic ends).reindex u = L := by
    rw [LineTransport.generic, ← Vertical.Along.line_pre, Category.comp_id, e]
  refine ⟨u, w, g, _, H, hg, ?_, hH, h₀, h₁⟩
  exact LineTransport.apply local_lawful ends s q l m u w L d
    (z.symm ▸ l.paste_horiz s) (o.symm ▸ m.paste_horiz q)

/-- The remaining comparison over a fixed function. The domain is the whole
equivalence object, so the path has to vary with the input equivalence. -/
def WitnessComparison (t : T ⟶ W) (a : A ⟶ W) : Prop :=
  ∀ y : EquivalenceSpace.total t a ⟶ EquivalenceSpace.total t a,
    y ≫ forget t a = forget t a →
    ∃ H : Line (EquivalenceSpace.total t a) (EquivalenceSpace.total t a),
      H.Above (forget t a) (Line.const (forget t a)) ∧
      H.atEnd false = y ∧ H.atEnd true = 𝟙 _

include s q in
theorem local_beta :
    ∃ (u : EquivalenceSpace.total t a ⟶ (paths ends).total),
      u ≫ (paths ends).display = EquivalenceSpace.display t a ∧
      ∃ H : Line (EquivalenceSpace.total t a) (EquivalenceSpace.total t a),
        H.Above (EquivalenceSpace.display t a) (Line.const (EquivalenceSpace.display t a)) ∧
        H.atEnd false = u ≫ pathToEquiv local_lawful ends s q ∧
        H.atEnd true ≫ forget t a = forget t a := by
  obtain ⟨u, w, g, f, K, hg, hf, h, z, o⟩ := local_ua ends s q
  let i := EquivalenceSpace.display t a
  obtain ⟨L, l, l₀, l₁⟩ := functions_path (IsPullback.of_hasPullback t i)
    (IsPullback.of_hasPullback a i) hf hg K.reverse (fun x r => h x (Chain.reverse r))
    ((K.reverse_atEnd false).trans o) ((K.reverse_atEnd true).trans z)
  let P : LocalOperations localMap.{u} := ⟨_, local_lawful, localPatch⟩
  let X := (P.pull s).pull (IsPullback.of_hasPullback (FunctionGraph.base t a) t).flip
  let Y := (P.pull q).pull (IsPullback.of_hasPullback (FunctionGraph.base t a) a).flip
  let R : LocalOperations (forget t a) := DisplayedFiber.proofOps Y.lawful
    (DisplayedFiber.localOps (FunctionGraph.over t a) X Y)
  let H := R.comp.followLine L _ l₀.symm
  have k : H.Above (forget t a) L := R.comp.followLine_over R.lawful _
  exact ⟨u, w, H, fun x r => (congrArg (atLabel (FunctionGraph.base t a)) (k x r)).trans (l x r),
    R.comp.followLine_start R.lawful _,
    (Line.Above.atEnd k true).trans (l₁.trans (Category.id_comp _))⟩

include s q in
theorem right_inverse_of_comparison (compare : WitnessComparison t a) :
    ∃ (u : EquivalenceSpace.total t a ⟶ (paths ends).total),
      u ≫ (paths ends).display = EquivalenceSpace.display t a ∧
      ∃ H : Line (EquivalenceSpace.total t a) (EquivalenceSpace.total t a),
        H.Above (EquivalenceSpace.display t a) (Line.const (EquivalenceSpace.display t a)) ∧
        H.atEnd false = u ≫ pathToEquiv local_lawful ends s q ∧ H.atEnd true = 𝟙 _ := by
  obtain ⟨u, w, H, h, z, o⟩ := local_beta ends s q
  obtain ⟨K, k, x, y⟩ := compare _ o
  let P : LocalOperations localMap.{u} := ⟨_, local_lawful, localPatch⟩
  let R := EquivalenceSpace.localOps (P.pull s) (P.pull q)
  have v : K.Above (EquivalenceSpace.display t a) (Line.const (EquivalenceSpace.display t a)) :=
    fun b r => congrArg (atLabel (FunctionGraph.base t a)) (k b r)
  obtain ⟨J, j, j₀, j₁⟩ := PathStart.change_end (Composition.homogeneous_lawful R.lawful) h v x.symm
  exact ⟨u, w, J, j, j₀.trans z, j₁.trans y⟩
end Mixed.Decoding

end SquareKit.Cubical.SmoothModes
