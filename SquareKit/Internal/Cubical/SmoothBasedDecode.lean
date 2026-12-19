import SquareKit.Internal.Cubical.SmoothBasedComparison
import SquareKit.Internal.Cubical.SmoothSingletonMatch
import SquareKit.Internal.Cubical.SmoothFlatCounit
import SquareKit.Internal.Cubical.SmoothDescendedTriangle

/-! Restrict the reconstructed comparison to the crisp endpoint. Recover reflexivity and counit. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points StageFilling Recenter Mixed Vertical
universe u
variable {K : Presheaf.Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {x : δ K ⟶ A} (hx : x ≫ p = 𝟙 _)
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (h : IsPullback m q p (delta (p.app here)))
    {a : Bool → (δ (A.obj here) ⟶ B)} (ha : ∀ j, a j ≫ q = 𝟙 _)
    (l : a false ≫ m = raw.map p ≫ x) (r : a true ≫ m = Flat.eval A)
    (P : LocalOperations p) (c : Extension (box p) (source q a))
    {f : space (proj q a) ⟶ paths (display q) (introEnds q a)}
    (v : VerticalInverse (source q a) (target q a) f)

structure Decoded (hx : x ≫ p = 𝟙 _) (c : Extension (box p) (source q a)) where
  reflPath : δ K ⟶ paths q a
  over : reflPath ≫ proj q a = raw.map x
  constant : Vertical.eval reflPath = Line.const (raw.map x ≫ a false)
  induction : BasedInduction (raw.map reflPath)
  reflBox : δ K ⟶ (singleton (intro_over p hx)).total
  base : reflBox ≫ (singleton (intro_over p hx)).display = introMap p x
  line : (singleton (intro_over p hx)).line reflBox = Line.const (introMap p x)
  decode : c.space ⟶ (singleton (intro_over p hx)).total
  laws : VerticalInverse c.display (singleton (intro_over p hx)).display decode
  beta : Witness.Joined (singleton (intro_over p hx)).display
    (raw.map reflPath ≫ inner c ≫ c.display) (raw.map reflPath ≫ inner c ≫ decode) reflBox
  transport : Line (singleton (intro_over p hx)).total c.space
  chosen : transport = codeLift (intro_over p hx) (Composition.pull Decoding.local_lawful c.decoded)
    (show (raw.map reflPath ≫ inner c) ≫ c.display = introMap p x from boxed_point c.unit_square over)
  above : transport.Above c.display ((singleton (intro_over p hx)).line (𝟙 _))
  start : transport.atEnd false =
    ((singleton (intro_over p hx)).display ≫ display p) ≫ raw.map reflPath ≫ inner c
  encode : laws.inv = transport.atEnd true
  encode_refl : Witness.Joined c.display (reflBox ≫ (singleton (intro_over p hx)).display)
    (reflBox ≫ laws.inv) (raw.map reflPath ≫ inner c)

include P in
/-- Extend a prescribed box-path branch. The equalities let clients use the
given computation line itself at the resulting decoder. -/
theorem reconstruct_with (s : SmallFibers.{u+1,u} p)
    {z : δ K ⟶ paths q a} (e : z ≫ proj q a = raw.map x)
    (t : Vertical.eval z = Line.const (raw.map x ≫ a false))
    (J : BasedInduction (raw.map z))
    {b : δ K ⟶ (singleton (intro_over p hx)).total}
    (h : b ≫ (singleton (intro_over p hx)).display = introMap p x)
    (r : (singleton (intro_over p hx)).line b = Line.const (introMap p x))
    {branch : raw.obj (paths q a) ⟶ (singleton (intro_over p hx)).total}
    (o : branch ≫ (singleton (intro_over p hx)).display = inner c ≫ c.display)
    (w : Witness.Joined (singleton (intro_over p hx)).display
      (raw.map z ≫ inner c ≫ c.display) (raw.map z ≫ branch) b) :
    ∃ D : Decoded hx c, D.reflPath = z ∧ D.reflBox = b ∧ inner c ≫ D.decode = branch := by
  let U : LocalOperations c.display := ⟨_, c.filled, c.patch⟩
  let V : LocalOperations (display p) := ⟨_, filled P.lawful, patch p⟩
  have u : (raw.map z ≫ inner c) ≫ c.display = introMap p x := boxed_point c.unit_square e
  obtain ⟨g, k, L, B, liftEq, v, a₀, a₁, E⟩ :=
    comparison_with (intro_over p hx) J (inner_lifting c) u U c.small V (small s) h r o w
  rw [← B] at w
  exact ⟨⟨z, e, t, J, b, h, r, g, k, w, L, liftEq, v, a₀, a₁, E⟩, rfl, rfl, B⟩

include h ha l r P v in
theorem reconstruct (s : SmallFibers.{u+1,u} p) : Nonempty (Decoded hx c) := by
  obtain ⟨z, e, t, J⟩ := based_induction hx h ha l r P c v
  have j : BasedInduction (raw.map z) := @J
  let U : LocalOperations c.display := ⟨_, c.filled, c.patch⟩
  let V : LocalOperations (display p) := ⟨_, filled P.lawful, patch p⟩
  have w : (raw.map z ≫ inner c) ≫ c.display = introMap p x := boxed_point c.unit_square e
  obtain ⟨b, branch, g, k, L, u, y, B, d, liftEq, o, a₀, a₁, E⟩ :=
    comparison (intro_over p hx) j (inner_lifting c) w U c.small V (small s)
  rw [← B] at d
  exact ⟨⟨z, e, t, j, b, u, y, g, k, d, L, liftEq, o, a₀, a₁, E⟩⟩

end SquareKit.Cubical.SmoothModes.Flat

namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Points StageFilling Recenter Mixed Vertical
universe u

theorem Witness.Joined.pull {X Y A B W : Ordinary.{u}} {i : A ⟶ B} {p : X ⟶ A} {q : Y ⟶ B}
    {m : X ⟶ Y} {a : W ⟶ A} {x y : W ⟶ X}
    (s : IsPullback m p q i) (l : x ≫ p = a) (r : y ≫ p = a)
    (j : Witness.Joined q (a ≫ i) (x ≫ m) (y ≫ m)) :
    Witness.Joined p a x y := by
  obtain ⟨H, v, u, w⟩ := j
  obtain ⟨L, b, c⟩ := Line.pullback s H (Line.const a) (Line.ext v)
  have n (k) : L.atEnd k ≫ m = H.atEnd k := congrArg (fun R => Line.atEnd R k) b
  have t (k) : L.atEnd k ≫ p = a := congrArg (fun R => Line.atEnd R k) c
  exact ⟨L, fun z k => congrArg (fun R => Line.val R z k) c,
    s.hom_ext ((n false).trans u) ((t false).trans l.symm),
    s.hom_ext ((n true).trans w) ((t true).trans r.symm)⟩

namespace Flat
variable {K : Presheaf.Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {x : δ K ⟶ A} {hx : x ≫ p = 𝟙 _}
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (h : IsPullback m q p (delta (p.app here)))
    {a : Bool → (δ (A.obj here) ⟶ B)} (ha : ∀ j, a j ≫ q = 𝟙 _)
    (l : a false ≫ m = raw.map p ≫ x) (r : a true ≫ m = Flat.eval A)
    {c : Extension (box p) (source q a)} (D : Decoded hx c)

include h ha l r in
theorem Decoded.restrict :
    ∃ (n : paths (display q) (introEnds q a) ⟶ (singleton (intro_over p hx)).total)
      (g : space (proj q a) ⟶ paths (display q) (introEnds q a))
      (w : VerticalInverse (source q a) (target q a) g),
      IsPullback n (target q a) (singleton (intro_over p hx)).display (box p) ∧
      (singleton (intro_over p hx)).line n = (Vertical.eval (𝟙 _)).post (change h) ∧
      D.laws.Restricts w c.unit n := by
  obtain ⟨n, t, y⟩ := match_target hx h ha l r
  obtain ⟨g, w, o⟩ := VerticalInverse.restrict_exists c.unit_square t D.laws
  exact ⟨n, g, w, t, y, o⟩

variable {n : paths (display q) (introEnds q a) ⟶ (singleton (intro_over p hx)).total}
    {g : space (proj q a) ⟶ paths (display q) (introEnds q a)}
    {w : VerticalInverse (source q a) (target q a) g}
    (t : IsPullback n (target q a) (singleton (intro_over p hx)).display (box p))
    (u : (singleton (intro_over p hx)).line n = (Vertical.eval (𝟙 _)).post (change h))
    (o : D.laws.Restricts w c.unit n)

include t u ha in
theorem Decoded.refl_at :
    ∃ b : δ K ⟶ paths (display q) (introEnds q a), b ≫ target q a = raw.map x ∧
      Vertical.eval b = Line.const (raw.map x ≫ introEnds q a false) ∧ b ≫ n = D.reflBox := by
  let b := t.lift D.reflBox (delta (x.app here)) D.base
  have v : b ≫ n = D.reflBox := t.lift_fst _ _ _
  have e : b ≫ target q a = raw.map x := t.lift_snd _ _ _
  have k : (Vertical.eval b).post (change h) = Line.const (introMap p x) := by
    have j := congrArg (singleton (intro_over p hx)).line v
    rw [Along.line_pre, u, D.line] at j
    exact j
  have y : raw.map x ≫ introEnds q a false ≫ change h = introMap p x := by
    have w : (Vertical.eval b).atEnd false = raw.map x ≫ introEnds q a false :=
      (eval_end b false).trans (congrArg (· ≫ introEnds q a false) e)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ change h) w.symm).trans
      (congrArg (fun L => Line.atEnd L false) k))
  refine ⟨b, e, ?_, v⟩
  · apply Line.ext
    intro Z I z j
    apply Types.ext_of_isPullback (((square h).app Z).app I)
    · exact (congrArg (fun L => Line.val L z j) k).trans (congrArg (fun m => atLabel m z) y.symm)
    · have f : (raw.map x ≫ introEnds q a false) ≫ display q = raw.map x := by
        erw [Category.assoc, introEnds, intro_over q (ha false), Category.comp_id]
      exact (eval_above b z j).trans (congrArg (fun m => atLabel m z) (e.trans f.symm))

include t u o ha in
theorem Decoded.refl :
    ∃ b : δ K ⟶ paths (display q) (introEnds q a), b ≫ target q a = raw.map x ∧
      Vertical.eval b = Line.const (raw.map x ≫ introEnds q a false) ∧
      Witness.Joined (target q a) (delta (x.app here)) (introMap (proj q a) D.reflPath ≫ g) b := by
  obtain ⟨b, e, k, v⟩ := D.refl_at h ha t u
  refine ⟨b, e, k, Witness.Joined.pull t ?_ e ?_⟩
  · erw [Category.assoc, w.over, introMap, source, display, box, Category.assoc, leaf_over,
      ← raw.map_comp, D.over]
    rfl
  · erw [Category.assoc, o.forward, v]
    have m : raw.map D.reflPath ≫ inner c ≫ c.display = raw.map x ≫ box p :=
      (Category.assoc _ _ _).symm.trans (boxed_point c.unit_square D.over)
    have a := D.beta
    rw [m] at a
    exact a

section
variable {J : Presheaf.Context.{u+1}} {q : B ⟶ δ J}
    {a : Bool → (δ J ⟶ B)} (ha : ∀ j, a j ≫ q = 𝟙 _) (Q : LocalOperations q)

abbrev counitPath (a : Bool → (δ J ⟶ B)) := Flat.ap Q.patch Q.lawful a

theorem counitPath_over (a : Bool → (δ J ⟶ B)) :
    counitPath Q a ≫ proj q a = target q a :=
  (pathMap_over (a := introEnds q a) (b := a) ((counit_over Q.patch Q.lawful).trans
    (Category.comp_id _).symm) (fun j => (beta Q.patch Q.lawful (a j)).trans (Category.id_comp _).symm)).trans
      (Category.comp_id _)

def pathOps : LocalOperations (proj q a) :=
  ⟨_, compose_lawful ha Q.lawful, patching Q.patch ha (Composition.homogeneous_lawful Q.lawful)⟩

end

variable (Q : LocalOperations q)

include t u o ha in
theorem Decoded.counit (s : SmallFibers.{u+1,u} q) :
    Witness.Joined (proj q a) (source q a) (g ≫ counitPath Q a) (exit (pathOps ha Q)) := by
  obtain ⟨b, e, k, j⟩ := D.refl h ha t u o
  have r : b ≫ counitPath Q a = D.reflPath := by
    apply paths_ext
    · erw [Category.assoc, counitPath_over, e, D.over]
    · erw [counitPath, Flat.ap, pathMap_eval, k, D.constant]
      exact congrArg Line.const ((Category.assoc _ _ _).trans
        (congrArg (raw.map x ≫ ·) (Flat.beta Q.patch Q.lawful (a false))))
  let z := introMap (proj q a) D.reflPath
  have v : z ≫ source q a = delta (x.app here) := by
    unfold z
    erw [introMap, source, display, box, Category.assoc, leaf_over,
      ← raw.map_comp, D.over]
    rfl
  have b' : z ≫ exit (pathOps ha Q) = D.reflPath :=
    Flat.beta (pathOps ha Q).patch (pathOps ha Q).lawful _
  refine BasedInduction.compare (BasedInduction.extend D.induction (LocalLifting.leaf (raw.map (proj q a))))
    (pathOps ha Q) (Vertical.small_fibers s) ?_ (exit_over _) ?_
  · erw [Category.assoc, counitPath_over, w.over]
  · change Witness.Joined _ (z ≫ source q a) (z ≫ g ≫ counitPath Q a) (z ≫ exit (pathOps ha Q))
    rw [v, b', ← Category.assoc, ← r]
    exact j.post (counitPath_over Q a)

end Flat
end SquareKit.Cubical.SmoothModes
