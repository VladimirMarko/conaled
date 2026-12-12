import SquareKit.Internal.Cubical.SmoothPatchObservation

/-! Compare the selected endpoints by reindexing entire boxes. Deleting
a final zero weight changes the smooth stage of the observation. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes.PatchInput
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Chain
universe u
variable {I J K : Cubeᵒᵖ} {X Y Z U V : Siteᵒᵖ}
variable {M W A P : Ordinary.{u}} {p : M ⟶ W} {q : A ⟶ M}

open StageBox
namespace Observation
variable {L : Line P (all p)} (t : Observation L X Y Z I)
variable {φ : Extent P} (b : Box (induced p q) L φ)

def finish (F : Composition q) : Value A Z I :=
  atLabel (F.comp _ _ (t.box b)) (origin Z I)

variable {D : Ordinary.{u}} {X' Y' Z' : Siteᵒᵖ} (σ : D ⟶ P)
  (v : Observation (L.reindex σ) X' Y' Z' J) (a : X ⟶ X') (h : Z ⟶ Z') (k : I ⟶ J)

def pre (h : Z ⟶ Z') (k : I ⟶ J) : probe.{u} Z' J ⟶ probe Z I :=
  observe (X := Z') (I := J) (M := probe Z I) (h, ⟨k.unop⟩)

/-- All entries agree under the proposed change, for any coefficients. -/
def ReadsAgree : Prop :=
  ∀ {U : Siteᵒᵖ} {K : Cubeᵒᵖ} (z : Value (probe.{u} Z' J) U K)
    {N : Ordinary.{u}} {d : N ⟶ W} (x : PatchInput d X K) (y : PatchInput d X' K),
    move (W := all d) x a (𝟙 K) = y → ∀ hx hy,
    read x t.f hx _ (valid_subst (atLabel (pre h k) z).2.down.op t.hc) (atLabel (pre h k) z).1 =
      read y v.f hy _ (valid_subst z.2.down.op v.hc) z.1

theorem changeCube_pre (e : move t.x a k = atLabel σ v.x) (z : Value (probe.{u} Z' J) U K) :
    move (changeCube t.x (atLabel (pre h k) z)) a (𝟙 K) = atLabel σ (changeCube v.x z) := by
  unfold changeCube
  rw [move_move, Category.id_comp, Category.comp_id, label_move, ← e, move_move, Category.comp_id]
  change move t.x a (move (W := probe.{u} Z I) (X := Z') (I := J) (h, ⟨k.unop⟩) z.1 z.2.down.op).2.down.op = _
  rw [move_probe.{u} (X := Z) (Y := Z') (I := I) (J := J) (h, ⟨k.unop⟩) z.1 z.2.down.op]
  rfl

theorem finish_move {F : Composition q} (hF : F.Lawful) (e : move t.x a k = atLabel σ v.x)
    (w : t.ReadsAgree σ v a h k) :
    move (t.finish b F) h k = v.finish (b.reindex σ) F := by
  have m {U : Siteᵒᵖ} {K : Cubeᵒᵖ} (z : Value (probe.{u} Z' J) U K) := t.changeCube_pre σ v a h k e z
  let s : Value (probe.{u} Z I) Z' J := (h, ⟨k.unop⟩)
  have eq : move (origin.{u} Z I) h k = s := move_origin h k
  unfold finish
  rw [← label_move, eq, ← observe_origin s]
  change atLabel (pre h k ≫ _) (origin Z' J) = _
  rw [hF.uniform]
  apply congrArg (fun a => atLabel a (origin Z' J))
  apply Composition.comp_congr
  · unfold Line.reindex
    congr 1
    funext U K z r
    refine w z _ _ ?_ _ _
    rw [L.natural, m]
    exact congrArg (L.val _) (@Category.id_comp Cube _ K.unop ⟨1⟩ r)
  · unfold Extent.reindex
    congr 1
    funext U K z
    have eq := φ.natural (changeCube t.x (atLabel (pre h k) z)) a (𝟙 K)
    rw [m] at eq
    have base := φ.natural (changeCube t.x (atLabel (pre h k) z)) (𝟙 X) (𝟙 K)
    rw [move_id] at base
    exact base.symm.trans eq
  · apply NatTrans.ext
    funext U
    apply NatTrans.ext
    funext K
    apply ConcreteCategory.hom_ext
    intro z
    refine w z _ _ ?_ _ _
    exact (label_move b.cap _ _ _).symm.trans (congrArg (atLabel b.cap) (m z))
  · intro U K z hx hy r
    refine w z _ _ ?_ _ _
    change Face.Full (φ.val (atLabel σ (changeCube v.x z))) at hy
    change move _ a (𝟙 K) = b.tube (atLabel σ (changeCube v.x z)) hy r
    revert hy
    rw [← m]
    intro hy
    exact (b.natural _ _ _ _ _ _).trans
      (congrArg (b.tube _ hy) (@Category.id_comp Cube _ K.unop ⟨1⟩ r))

theorem pre_fst (z : Value (probe.{u} Z' J) U K) :
    (atLabel (pre h k) z).1 = h ≫ z.1 :=
  congrArg Prod.fst (move_probe.{u} (X := Z) (I := I) (Y := Z') (J := J)
    (h, ⟨k.unop⟩) z.1 z.2.down.op)

theorem pre_snd (z : Value (probe.{u} Z' J) U K) :
    (atLabel (pre h k) z).2.down.op = k ≫ z.2.down.op :=
  congrArg (fun s : Value (probe.{u} Z I) U K => s.2.down.op)
    (move_probe.{u} (X := Z) (I := I) (Y := Z') (J := J) (h, ⟨k.unop⟩) z.1 z.2.down.op)

theorem reads_move (v : Observation (L.reindex σ) X' Y Z J) (ef : t.f = a ≫ v.f)
    (ec : v.c = t.c.subst k) : t.ReadsAgree σ v a (𝟙 Z) k := by
  intro U K z N d x y e hx hy
  have eq := e.symm.trans (move_eq x a (𝟙 K))
  have hy' : (x.act a (𝟙 K)).sieve v.f.unop := eq ▸ hy
  refine Eq.trans ?_ (read_eq _ _ eq.symm _ hy' hy _ _ _)
  change _ = (N.map z.1).app K
    (x.data.get (𝟙 K ≫ 𝟙 K) (a ≫ v.f) hy' (v.c.subst z.2.down.op) _)
  simp only [read, pre_fst, pre_snd, Category.id_comp, ec, ef, Chain.subst_comp]

theorem reads_omit (v : Observation (L.reindex σ) X Y' Z' I) (g : Y' ⟶ Y)
    (ef : t.f = v.f ≫ g) (eo : Omit v.c t.c g h) :
    t.ReadsAgree σ v (𝟙 X) h (𝟙 I) := by
  intro U K z N d x y e hx hy
  have eq := e.symm.trans (move_id (W := all d) x)
  have hy' : x.sieve v.f.unop := eq ▸ hy
  refine Eq.trans ?_ (read_eq _ _ eq.symm _ hy' hy _ _ _)
  have t' := read_omit x v.f hy' (valid_subst z.2.down.op v.hc)
    (valid_subst z.2.down.op t.hc) (eo.subst z.2.down.op) z.1
  simp only [read, ef, pre_fst, pre_snd, Category.id_comp]
  exact t'.symm

theorem origin_eq (x : Value P X I) (Z : Siteᵒᵖ) :
    changeCube x (origin Z I) = x := move_id x

theorem read_origin {N : Ordinary.{u}} {d : N ⟶ W} (x : PatchInput d X I) (hf : x.sieve t.f.unop) :
    read x _ hf _ (valid_subst (origin.{u} Z I).2.down.op t.hc) (origin.{u} Z I).1 =
      x.data.get (𝟙 I) t.f hf t.c t.hc := by
  change (N.map (𝟙 Z)).app I (x.data.get (𝟙 I) t.f hf (t.c.subst (𝟙 I)) _) = _
  simp [Chain.subst_id]

theorem finish_over {F : Composition q} (hF : F.Lawful) (hf) :
    atLabel q (t.finish b F) =
      (L.val t.x (Cube.endpoint _ true)).data.get (𝟙 I) t.f hf t.c t.hc := by
  have e := congrArg (fun d => atLabel d (origin Z I)) (hF.over _ _ (t.box b))
  refine e.trans ?_
  refine Eq.trans ?_ (t.read_origin _ hf)
  exact read_eq _ _ (congrArg (fun y => L.val y _) (origin_eq _ _)) _ _ _ _ _ _

theorem finish_full {F : Composition q} (hF : F.Lawful) (hx : Face.Full (φ.val t.x)) (hf) :
    t.finish b F = (b.tube t.x hx (Cube.endpoint _ true)).data.get (𝟙 I) t.f hf t.c t.hc := by
  have h : Face.Full ((t.side φ).val (origin Z I)) := by
    change Face.Full (φ.val (changeCube t.x (origin Z I)))
    rw [origin_eq]
    exact hx
  refine (hF.full _ _ (t.box b) (origin Z I) h).trans ?_
  refine Eq.trans ?_ (t.read_origin _ hf)
  refine read_eq _ _ ?_ _ _ _ _ _ _
  change Face.Full (φ.val (changeCube t.x (origin Z I))) at h
  revert h
  rw [origin_eq]
  intro h
  rfl

end Observation
end SquareKit.Cubical.SmoothModes.PatchInput
