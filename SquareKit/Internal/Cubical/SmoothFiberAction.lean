import SquareKit.Internal.Cubical.SmoothFiberComparison
import SquareKit.Internal.Cubical.SmoothFixedAction
import SquareKit.Internal.Cubical.SmoothNaturalChange

/-! Apply the named decoder at the actual paths of an inverse.
The two resulting lines retain their readings on boxed inputs. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter Decoding
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K : Presheaf.Context.{u+1}} {A : Ordinary.{u+1}} {p : A ⟶ δ K}
    {s : K ⟶ F.codes} {f : A ⟶ F.total} {h : IsPullback f p F.family (delta s)}
    (X : Fiber Z h)

variable {T : Ordinary.{u+1}} {t : T ⟶ δ K}

variable {L₀ : Presheaf.Context.{u+1}}

def boxed (z : δ (L₀) ⟶ paths X.t X.ends) :=
  (Vertical.eval (introMap (proj X.t X.ends) z ≫ X.U.decode)).post (Flat.change X.M.square)

theorem boxed_change (z : δ (L₀) ⟶ paths X.t X.ends) :
    (X.boxed z).post (Flat.change X.left) =
      (Vertical.eval (introMap (proj N.t N.ends) (z ≫ pathMap X.right.w X.atEnd) ≫ Z.U.decode)).post
        (Flat.change N.marked.square) := by
  have c : Flat.change X.M.square ≫ Flat.change X.left =
      Flat.change X.right ≫ Flat.change N.marked.square :=
    onMap_commute X.M.square.w N.marked.square.w X.right.w X.left.w
      (NatTrans.congr_app X.left.w here).symm X.second.symm
  let y := introMap (proj X.t X.ends) z ≫ X.U.decode
  have e : y ≫ onTarget X.right X.atEnd =
      introMap (proj N.t N.ends) (z ≫ pathMap X.right.w X.atEnd) ≫ Z.U.decode := by
    have t : introMap (proj X.t X.ends) z ≫ onSource X.right X.atEnd X.M.over N.marked.over =
        introMap (proj N.t N.ends) (z ≫ pathMap X.right.w X.atEnd) :=
      onMap_intro (pathMap_square X.right X.atEnd X.M.over N.marked.over).w z
    erw [Category.assoc, X.laws.forward, ← Category.assoc, t]
  exact (congrArg (Vertical.eval y).post c).trans
    (congrArg (Line.post · (Flat.change N.marked.square))
      ((pathMap_eval (Flat.square X.right).w (change_ends X.right X.atEnd) y).symm.trans
        (congrArg Vertical.eval e)))

variable {m n : T ⟶ A} (hm : m ≫ p = t) (hn : n ≫ p = t)

theorem boxed_laws (U : Line (δ (T.obj here)) X.B) (z : δ (T.obj here) ⟶ paths X.t X.ends)
    (w : U.Above X.q (Line.const (raw.map m))) (l : U.atEnd false = raw.map m ≫ X.x)
    (e : z ≫ proj X.t X.ends = raw.map (U.atEnd true)) :
    (X.boxed z).Above (Flat.display X.q) (Line.const (delta (m.app here))) ∧
      ∀ j, (X.boxed z).atEnd j = introMap X.q (U.atEnd j) := by
  let a := introMap (proj X.t X.ends) z ≫ X.U.decode
  have t : a ≫ Flat.target X.t X.ends = raw.map (U.atEnd true) := by
    erw [Category.assoc, X.U.laws.over, introMap, source, Flat.box, Flat.display, Category.assoc,
      leaf_over, ← raw.map_comp, e]
    rfl
  have k : raw.map (U.atEnd true) ≫ delta (X.q.app here) = delta (m.app here) :=
    (raw.map_comp _ _).symm.trans (congrArg raw.map (Line.Above.atEnd w true))
  constructor
  · intro P I x j
    have b : (Vertical.eval a).Above (Flat.display X.t) (Line.const (a ≫ Flat.target X.t X.ends)) :=
      eval_above a
    rw [t] at b
    exact (congrArg (fun u => atLabel u ((Vertical.eval a).val x j)) (Flat.square X.M.square).w).trans
      ((congrArg (atLabel (delta (X.q.app here))) (b x j)).trans (congrArg (fun u => atLabel u x) k))
  intro j
  have i : (Vertical.eval a).atEnd j = raw.map (U.atEnd true) ≫ introEnds X.t X.ends j :=
    (eval_end a j).trans (congrArg (· ≫ introEnds X.t X.ends j) t)
  change (Vertical.eval a).atEnd j ≫ onMap X.M.square.w = _
  erw [i, Category.assoc, introEnds, onMap_intro]
  have h : raw.map (U.atEnd true) ≫ X.ends j ≫ X.j = U.atEnd j := by
    cases j
    · erw [X.M.left, ← Category.assoc, k, l]
      rfl
    · erw [X.M.right]
      exact raw_eval (U.atEnd true)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Flat.box X.q) (congrArg raw.map h))

def ActsAt (t : T ⟶ δ K) (m : T ⟶ A) (L : Line T A) (H : Line (Flat.space t) (Flat.space p)) : Prop :=
  ∃ (U : Line (δ (T.obj here)) X.B) (z : δ (T.obj here) ⟶ paths X.t X.ends),
    U.post X.l = L.reindex (Flat.eval T) ∧ U.Above X.q (Line.const (raw.map m)) ∧
    U.atEnd false = raw.map m ≫ X.x ∧ z ≫ proj X.t X.ends = raw.map (U.atEnd true) ∧
    (Vertical.eval z).post X.j = U ∧ H.reindex (Flat.box t) = (X.boxed z).post (Flat.change X.first)

abbrev Acts (m : A ⟶ A) (L : Line A A) (H : Line (Flat.space p) (Flat.space p)) : Prop :=
  X.ActsAt p m L H

theorem lift_line (L : Line T A) (o : L.Above p (Line.const t))
    (l : L.atEnd false = m) (r : L.atEnd true = n) :
    ∃ H : Line (Flat.space t) (Flat.space p), H.Above (Flat.display p) (Line.const (Flat.display t)) ∧
      H.atEnd false = mapped hm ∧ H.atEnd true = mapped hn ∧ X.ActsAt t m L H := by
  obtain ⟨H, U, z, a, b, c, d⟩ := homotopy_by X.first X.center X.M (F.operations.pull h) hm hn L o l r
    X.boxed X.boxed_laws
  exact ⟨H, a, b, c, U, z, d⟩

variable {B : Ordinary.{u+1}} {q : B ⟶ δ K} {g : B ⟶ F.total} {v : K ⟶ F.codes}
    {k : IsPullback g q F.family (delta v)} (Y : Fiber Z k) {a : A ⟶ B}

theorem preserve (V : VerticalInverse p q a) :
    ∃ W : VerticalInverse (Flat.display p) (Flat.display q) (mapped V.over),
      W.inv = mapped V.inv_over ∧ X.Acts (a ≫ V.inv) V.left W.left ∧ Y.Acts (V.inv ≫ a) V.right W.right := by
  refine Action.preserve_by V (P := X.Acts (a ≫ V.inv) V.left) (T := Y.Acts (V.inv ≫ a) V.right) ?_ ?_
  · exact X.lift_line (m := a ≫ V.inv) (n := 𝟙 A) (by rw [Category.assoc, V.inv_over, V.over])
      (Category.id_comp _) V.left V.left_over V.left_start V.left_finish
  · exact Y.lift_line (m := V.inv ≫ a) (n := 𝟙 B) (by rw [Category.assoc, V.over, V.inv_over])
      (Category.id_comp _) V.right V.right_over V.right_start V.right_finish

theorem internal {z : δ K ⟶ EquivalenceSpace.total p q} (e : z ≫ EquivalenceSpace.display p q = 𝟙 _) :
    ∃ (a : A ⟶ B) (V : VerticalInverse p q a)
      (W : VerticalInverse (Flat.display p) (Flat.display q) (mapped V.over))
      (w : δ K ⟶ EquivalenceSpace.total (Flat.display p) (Flat.display q)),
      EquivalenceSpace.Represents p q (𝟙 _) z p q a (𝟙 _) (𝟙 _) ∧
      EquivalenceSpace.Represents (Flat.display p) (Flat.display q) (𝟙 _) w
        (Flat.display p) (Flat.display q) (mapped V.over) (𝟙 _) (𝟙 _) ∧
      W.inv = mapped V.inv_over ∧ X.Acts (a ≫ V.inv) V.left W.left ∧ Y.Acts (V.inv ≫ a) V.right W.right := by
  have l : IsPullback (𝟙 A) p p (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have r : IsPullback (𝟙 B) q q (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨a, u, ⟨V⟩⟩ := LineTransport.read l r z e
  obtain ⟨W, t⟩ := X.preserve Y V
  obtain ⟨w, b⟩ := EquivalenceSpace.represents W (Flat.filled (F.operations.pull k).lawful)
    (Flat.filled (F.operations.pull h).lawful)
  exact ⟨a, V, W, w, u, b, t⟩

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber
