import SquareKit.Internal.Cubical.SmoothPathCancellation
import SquareKit.Internal.Cubical.SmoothLocalComposition

/-! A common univalence argument for smooth decoders. Compare complete
equivalences after changing parameters, then cancel on based paths. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Box PathStart
universe u
namespace Witness
open FunctionGraph EquivalenceSpace SectionSpace
variable {W T A P X Y : Ordinary.{u}}
    {t : T ⟶ W} {a : A ⟶ W} {r : X ⟶ P} {b : Y ⟶ P}
    {i : P ⟶ W} {j : X ⟶ T} {k : Y ⟶ A}
    (l : IsPullback j r t i) (m : IsPullback k b a i)

include l m in
theorem maps_joined {g f : X ⟶ Y} {z z' : P ⟶ EquivalenceSpace.total t a}
    (u : Represents t a i z r b g j k) (v : Represents t a i z' r b f j k)
    (h : Joined (EquivalenceSpace.display t a) i z z') :
    Joined b r g f := by
  obtain ⟨H, p, s, o⟩ := h
  let d := (cylinder_square r).flip.paste_horiz l
  have w : (H.traceMap ≫ EquivalenceSpace.forget t a) ≫ base t a =
      parameter (Extent.top P) ≫ i :=
    congrArg Line.traceMap (show H.post (EquivalenceSpace.display t a) = Line.const i from Line.ext p)
  let n := atSquare d.flip (i := t) (q := a) _ w
  have y : n ≫ a = parameter (Extent.top X) ≫ r ≫ i := by
    unfold n
    exact (atSquare_over _ _ _).trans ((Category.assoc _ j t).trans (congrArg (_ ≫ ·) l.w))
  obtain ⟨L, e, q⟩ := Line.pullback m (Line.fromTrace n) (Line.const r) (congrArg Line.fromTrace y)
  have result (c : Bool) {z : P ⟶ EquivalenceSpace.total t a} {g : X ⟶ Y}
      (a₀ : Represents t a i z r b g j k) (h : H.atEnd c = z) : L.atEnd c = g := by
    subst z
    apply m.hom_ext
    · have x := atSquare_pre d.flip l.flip (Vertical.insert P c) (Vertical.insert X c)
        rfl rfl rfl _ w
      refine (congrArg (fun K => Line.atEnd K c) e).trans ?_
      exact x.symm.trans (LineTransport.eval_eq l a₀ _)
    · exact (congrArg (fun K => Line.atEnd K c) q).trans a₀.1.symm
  exact ⟨L, fun x s => congrArg (fun J => Line.val J x s) q, result false u s, result true v o⟩

include l m in
theorem equiv_joined {G : Composition t} {H : Composition a} (U : G.Lawful) (V : H.Lawful)
    {g f : X ⟶ Y} {z z' : P ⟶ EquivalenceSpace.total t a}
    (u : Represents t a i z r b g j k) (v : Represents t a i z' r b f j k)
    (h : Joined b r g f) : Joined (EquivalenceSpace.display t a) i z z' := by
  obtain ⟨H, p, s, o⟩ := h
  exact lift_of_lawful U V (LineTransport.functions_path l m u v H p s o)

open LineTransport
variable {B M : Ordinary.{u}} {p : M ⟶ B} {F : Composition p} (hF : F.Lawful)
    (c : Bool → (W ⟶ B)) {α : T ⟶ M} {β : A ⟶ M}
    (s : IsPullback α t p (c false)) (q : IsPullback β a p (c true))

include l m in
theorem evaluate {x : P ⟶ (paths c).total} (w : x ≫ (paths c).display = i)
    {L : Line P B} (d : (generic c).reindex x = L)
    {δ : X ⟶ M} {ε : Y ⟶ M} (e : j ≫ α = δ) (f : k ≫ β = ε)
    (o : IsPullback δ r p (L.atEnd false)) (v : IsPullback ε b p (L.atEnd true)) :
    Represents t a i (x ≫ pathToEquiv hF c s q) r b (LineTransport.map L hF o v) j k := by
  subst δ ε
  exact LineTransport.apply hF c s q l m x w L d o v

variable {D T' A' : Ordinary.{u}} {σ : W ⟶ D} (e : Bool → (D ⟶ B))
    {t' : T' ⟶ D} {a' : A' ⟶ D} {α' : T' ⟶ M} {β' : A' ⟶ M}
    (s' : IsPullback α' t' p (e false)) (q' : IsPullback β' a' p (e true))

theorem factor {c : W ⟶ B} {e : D ⟶ B}
    (s : IsPullback α t p c) (s' : IsPullback α' t' p e) (d : σ ≫ e = c) :
    ∃ j : T ⟶ T', IsPullback j t t' σ ∧ j ≫ α' = α := by
  have w : α ≫ p = (t ≫ σ) ≫ e := by rw [s.w, Category.assoc, d]
  refine ⟨s'.lift _ _ w, IsPullback.of_right ?_ (s'.lift_snd _ _ _) s', s'.lift_fst _ _ _⟩
  rw [s'.lift_fst, d]
  exact s

include s q s' q' in
/-- Compare the two presentations on common pullbacks. The represented
functions coincide even when their chosen contraction data differ. -/
theorem transfer (d : ∀ n, σ ≫ e n = c n)
    {x z : P ⟶ (paths c).total}
    (hx : x ≫ (paths c).display = i) (hz : z ≫ (paths c).display = i)
    {x' z' : P ⟶ (paths e).total}
    (hx' : x' ≫ (paths e).display = i ≫ σ) (hz' : z' ≫ (paths e).display = i ≫ σ)
    (dx : (generic e).reindex x' = (generic c).reindex x)
    (dz : (generic e).reindex z' = (generic c).reindex z)
    (H : Joined (EquivalenceSpace.display t a) i
      (x ≫ pathToEquiv hF c s q) (z ≫ pathToEquiv hF c s q)) :
    Joined (EquivalenceSpace.display t' a') (i ≫ σ)
      (x' ≫ pathToEquiv hF e s' q') (z' ≫ pathToEquiv hF e s' q') := by
  obtain ⟨j, J, u⟩ := factor s s' (d false)
  obtain ⟨k, K, v⟩ := factor q q' (d true)
  let l := IsPullback.of_hasPullback t i
  let m := IsPullback.of_hasPullback a i
  have pair {x : P ⟶ (paths c).total} {x' : P ⟶ (paths e).total}
      (h : x ≫ (paths c).display = i) (h' : x' ≫ (paths e).display = i ≫ σ)
      (w : (generic e).reindex x' = (generic c).reindex x) :
      ∃ g : pullback t i ⟶ pullback a i,
        Represents t a i (x ≫ pathToEquiv hF c s q) (pullback.snd t i) (pullback.snd a i)
          g (pullback.fst _ _) (pullback.fst _ _) ∧
        Represents t' a' (i ≫ σ) (x' ≫ pathToEquiv hF e s' q') (pullback.snd t i)
          (pullback.snd a i) g (pullback.fst _ _ ≫ j) (pullback.fst _ _ ≫ k) := by
    have ends (n) : ((generic c).reindex x).atEnd n = i ≫ c n := by
      change x ≫ (generic c).atEnd n = _
      rw [end_eq, ← Category.assoc, h]
    refine ⟨_, LineTransport.apply hF c s q l m x h _ rfl
      ((ends false).symm ▸ l.paste_horiz s) ((ends true).symm ▸ m.paste_horiz q), ?_⟩
    exact evaluate (l.paste_horiz J) (m.paste_horiz K) hF e s' q' h' w
      (by rw [Category.assoc, u]) (by rw [Category.assoc, v]) _ _
  obtain ⟨_, g, g'⟩ := pair hx hx' dx
  obtain ⟨_, f, f'⟩ := pair hz hz' dz
  exact equiv_joined (l.paste_horiz J) (m.paste_horiz K)
    (Composition.pull_lawful hF s') (Composition.pull_lawful hF q') g' f' (maps_joined l m g f H)

include s q s' q' in
/-- The moving transport has a map back over its base. Postcompose with
that map to reduce reflection to cancellation on based paths. -/
theorem reflect {G : Composition (toUnit B)} (hG : G.Lawful)
    {ρ : D ⟶ B} {π : D ⟶ W} {y : W ⟶ D}
    (h : IsPullback ρ π (toUnit B) (toUnit W)) (hy : y ≫ π = 𝟙 W)
    (e₀ : e false = ρ) (e₁ : e true = π ≫ y ≫ ρ)
    (d : ∀ n, σ ≫ e n = c n)
    {u : EquivalenceSpace.total t' a' ⟶ (paths e).total}
    (w : u ≫ (paths e).display = EquivalenceSpace.display t' a')
    {x z : P ⟶ (paths c).total}
    (hx : x ≫ (paths c).display = i) (hz : z ≫ (paths c).display = i)
    (H : Joined (EquivalenceSpace.display t a) i
      (x ≫ pathToEquiv hF c s q) (z ≫ pathToEquiv hF c s q)) :
    Joined (paths c).display i x z := by
  have move {x : P ⟶ (paths c).total} (a : x ≫ (paths c).display = i) :
      ∃ x' : P ⟶ (paths e).total, x' ≫ (paths e).display = i ≫ σ ∧
        (generic e).reindex x' = (generic c).reindex x := by
    obtain ⟨x', b, g⟩ := (paths e).line_exists (i ≫ σ) ((generic c).reindex x)
      (fun _ _ => rfl) (by
        intro n
        change x ≫ (generic c).atEnd n = _
        rw [end_eq, ← Category.assoc, a, Category.assoc, d])
    exact ⟨x', b, by rw [generic, ← Vertical.Along.line_pre, Category.comp_id, g]⟩
  obtain ⟨x', a, l⟩ := move hx
  obtain ⟨z', b, r⟩ := move hz
  have J := Joined.post (transfer hF c s q e s' q' d hx hz a b l r H) w
  have v : (pathToEquiv hF e s' q' ≫ u) ≫ (paths e).display = (paths e).display := by
    rw [Category.assoc, w, pathToEquiv_over]
  rw [Category.assoc, Category.assoc z'] at J
  exact cancel c e h hy e₀ e₁ hG hx hz a b
    (by rw [l, generic, ← Vertical.Along.line_pre, Category.comp_id])
    (by rw [r, generic, ← Vertical.Along.line_pre, Category.comp_id]) v J

/-- A right inverse up to vertical homotopy for each pair of endpoint
pullbacks. The moving-source instance supplies the map back for cancellation. -/
def RightInverse {B M : Ordinary.{u}} {p : M ⟶ B} {F : Composition p} (hF : F.Lawful) : Prop :=
  ∀ {W T A : Ordinary.{u}} {t : T ⟶ W} {a : A ⟶ W} {α : T ⟶ M} {β : A ⟶ M}
    (c : Bool → (W ⟶ B)) (s : IsPullback α t p (c false)) (q : IsPullback β a p (c true)),
    ∃ u : EquivalenceSpace.total t a ⟶ (paths c).total,
      u ≫ (paths c).display = EquivalenceSpace.display t a ∧
      Joined (EquivalenceSpace.display t a) (EquivalenceSpace.display t a)
        (u ≫ pathToEquiv hF c s q) (𝟙 _)

include s q in
theorem of_right {G : Composition (toUnit B)} (hG : G.Lawful) (right : RightInverse hF) :
    Univalent hF c s q := by
  obtain ⟨u, w, R, hR, z, o⟩ := right c s q
  let f := pathToEquiv hF c s q
  have hf := pathToEquiv_over hF c s q
  let ρ := pullback.fst (toUnit B) (toUnit W)
  let π := pullback.snd (toUnit B) (toUnit W)
  let y := pullback.lift (c true) (𝟙 W) (show c true ≫ toUnit B = 𝟙 W ≫ toUnit W from rfl)
  let σ := pullback.lift (c false) (𝟙 W) (show c false ≫ toUnit B = 𝟙 W ≫ toUnit W from rfl)
  let e : Bool → (pullback (toUnit B) (toUnit W) ⟶ B) := fun n => if n then π ≫ y ≫ ρ else ρ
  have d (n) : σ ≫ e n = c n := by
    cases n
    · exact pullback.lift_fst _ _ _
    · change σ ≫ π ≫ y ≫ ρ = _
      rw [← Category.assoc, show σ ≫ π = 𝟙 W from pullback.lift_snd _ _ _, Category.id_comp]
      exact pullback.lift_fst _ _ _
  let l := IsPullback.of_hasPullback p (e false)
  let m := IsPullback.of_hasPullback p (e true)
  obtain ⟨v, hv, _⟩ := right e l m
  have J : Joined (EquivalenceSpace.display t a) (paths c).display
      ((f ≫ u) ≫ f) (𝟙 _ ≫ f) := by
    refine ⟨R.reindex f, ?_, ?_, ?_⟩
    · intro X I x r
      exact (hR (atLabel f x) r).trans (congrArg (fun g => atLabel g x) hf)
    · exact (congrArg (f ≫ ·) z).trans (Category.assoc _ _ _).symm
    · exact (congrArg (f ≫ ·) o).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨L, hL, l₀, l₁⟩ := Witness.reflect hF c s q e l m hG
    (IsPullback.of_hasPullback (toUnit B) (toUnit W)) (show y ≫ π = 𝟙 W from pullback.lift_snd _ _ _)
    rfl rfl d hv
    (by rw [Category.assoc, w]; exact hf) (Category.id_comp _) J
  exact ⟨⟨hf, u, w, L, hL, l₀, l₁, R, hR, z, o⟩⟩

end Witness
namespace Mixed.Decoding
open PatchCode LineTransport Witness
variable {W T A : Ordinary.{u+1}} {t : T ⟶ W} {a : A ⟶ W}
    {α : T ⟶ E} {β : A ⟶ E}
    (c : Bool → (W ⟶ V)) (s : IsPullback α t localMap (c false))
    (q : IsPullback β a localMap (c true))

include s q in
/-- Transport along paths in the local code object is an internal equivalence. -/
theorem univalence : Univalent local_lawful c s q := by
  apply Witness.of_right local_lawful c s q localComposition_lawful
  intro W T A t a α β c s q
  let ops : LocalOperations localMap.{u} := ⟨_, local_lawful, localPatch⟩
  exact right_inverse_of_comparison c s q (comparison (ops.pull s) (ops.pull q))

end Mixed.Decoding
end SquareKit.Cubical.SmoothModes
