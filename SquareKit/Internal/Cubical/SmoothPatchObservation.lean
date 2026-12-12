import SquareKit.Internal.Cubical.SmoothPatchInput
import SquareKit.Internal.Cubical.SmoothDescentFilling
import SquareKit.Internal.Cubical.SmoothTubeComposition

/-! Read a box of descent data along a weighted chain. The observation
extends to a box on the representable probe at the final stage. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes.PatchInput
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Chain
universe u
variable {I J K : Cubeᵒᵖ} {X Y Z U V : Siteᵒᵖ}
variable {M W A P : Ordinary.{u}} {p : M ⟶ W} {q : A ⟶ M}

theorem sieve_move (x : PatchInput p X I) (f : X ⟶ Y) (k : I ⟶ J) :
    (move (W := all p) x f k).sieve = x.sieve.pullback f.unop :=
  congrArg PatchInput.sieve (move_eq x f k)

theorem sieve_line (L : Line P (all p)) (x : Value P X I) (r s : Weight I) :
    (L.val x r).sieve = (L.val x s).sieve := by
  let y := move x (𝟙 X) (Quiver.Hom.op (Cube.drop I.unop))
  have e (t : Weight I) : (L.val x t).sieve = (L.val y (Cube.fresh I.unop)).sieve := by
    let k : op (Cube.extend I.unop) ⟶ I := Quiver.Hom.op (Cube.pair (Cube.identity I.unop) t)
    have h := sieve_move (L.val y (Cube.fresh I.unop)) (𝟙 X) k
    have a : move y (𝟙 X) k = x := by
      unfold y
      rw [move_move, Category.id_comp]
      have a : Quiver.Hom.op (Cube.drop I.unop) ≫ k = 𝟙 I :=
        Quiver.Hom.unop_inj (Cube.pair_drop (Cube.identity I.unop) t)
      rw [a, move_id]
    rw [L.natural, a, show Cube.comp k.unop (Cube.fresh I.unop) = t from
      Cube.pair_fresh (Cube.identity I.unop) t] at h
    simpa using h
  exact (e r).trans (e s).symm

/-- Evaluate one observation after changing the final smooth stage. -/
def read (x : PatchInput p X I) (f : X ⟶ Y) (hf : x.sieve f.unop) (c : Chain I Y Z)
    (hc : c.Valid) (h : Z ⟶ U) : Value M U I :=
  (M.map h).app I (x.data.get (𝟙 I) f hf c hc)

theorem read_eq (x y : PatchInput p X I) (e : x = y) (f : X ⟶ Y) (hf hg)
    (c : Chain I Y Z) (hc) (h : Z ⟶ U) : read x f hf c hc h = read y f hg c hc h := by
  subst y
  rfl

theorem read_move (x : PatchInput p X I) (f : X ⟶ Y) (hf : x.sieve f.unop)
    (c : Chain I Y Z) (hc : c.Valid) (h : Z ⟶ U) (g : U ⟶ V) (k : I ⟶ J)
    (hg : (move (W := all p) x (𝟙 X) k).sieve f.unop) :
    move (read x f hf c hc h) g k =
      read (move (W := all p) x (𝟙 X) k) f hg (c.subst k) (valid_subst k hc) (h ≫ g) := by
  have ht : (x.act (𝟙 X) k).sieve f.unop := by simpa [act] using hf
  refine Eq.trans ?_ (read_eq _ _ (move_eq x (𝟙 X) k).symm f ht hg _ _ _)
  change move _ g k = (M.map (h ≫ g)).app J
    (x.data.get (k ≫ 𝟙 J) (𝟙 X ≫ f) ht (c.subst k) _)
  simp only [read, move, M.map_comp, NatTrans.comp_app, types_comp_apply, ← NatTrans.naturality_apply,
    x.data.natural, Category.id_comp, Category.comp_id]

theorem read_omit (x : PatchInput p X I) (f : X ⟶ Y) (hf : x.sieve f.unop)
    {c : Chain I Y Z} {d : Chain I U V} (hc : c.Valid) (hd : d.Valid)
    {g : Y ⟶ U} {h : V ⟶ Z} (e : Omit c d g h)
    {T : Siteᵒᵖ} (l : Z ⟶ T) :
    read x f hf c hc l = read x (f ≫ g) (x.sieve.downward_closed hf g.unop) d hd (h ≫ l) := by
  simp only [read, x.data.omit_zero _ _ hf hc hd e, M.map_comp, NatTrans.comp_app, types_comp_apply]

theorem read_post (x : PatchInput (q ≫ p) X I) (f : X ⟶ Y) (hf : x.sieve f.unop)
    (c : Chain I Y Z) (hc : c.Valid) (h : Z ⟶ U) :
    atLabel q (read x f hf c hc h) = read (post (q := p) (α := q) rfl x) f hf c hc h :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (q.naturality h) I) _

open StageBox
abbrev changeCube (x : Value P X I) (z : Value (probe.{u} Z I) U J) : Value P X J :=
  move x (𝟙 X) z.2.down.op

theorem changeCube_move (x : Value P X I) (z : Value (probe.{u} Z I) U J) (g : U ⟶ V) (k : J ⟶ K) :
    changeCube x (move z g k) = move (changeCube x z) (𝟙 X) k := by
  unfold changeCube
  rw [move_move, Category.id_comp, move_probe]
  rfl

abbrev induced (p : M ⟶ W) (q : A ⟶ M) : all (q ≫ p) ⟶ all p :=
  postMap (α := q) rfl

/-- A parameter and a covered arrow followed by a valid weighted chain. -/
structure Observation (L : Line P (all p)) (X Y Z : Siteᵒᵖ) (I : Cubeᵒᵖ) where
  x : Value P X I
  f : X ⟶ Y
  hf : (L.val x (Cube.endpoint _ false)).sieve f.unop
  c : Chain I Y Z
  hc : c.Valid

namespace Observation
variable {L : Line P (all p)} (t : Observation L X Y Z I)

theorem mem (z : Value (probe.{u} Z I) U J) (s : Weight J) :
    (L.val (changeCube t.x z) s).sieve t.f.unop := by
  rw [sieve_line _ _ s (Cube.comp z.2.down.op.unop (Cube.endpoint _ false))]
  have e := L.natural t.x (Cube.endpoint _ false) (𝟙 X) z.2.down.op
  unfold changeCube
  rw [← e, sieve_move (p := p) (L.val t.x _) (𝟙 X) z.2.down.op]
  simpa using t.hf

theorem read_step {N : Ordinary.{u}} {a : N ⟶ W}
    (z : Value (probe.{u} Z I) U J) (g : U ⟶ V) (k : J ⟶ K)
    {v : PatchInput a X J} {w : PatchInput a X K}
    (e : move (W := all a) v (𝟙 X) k = w) (hv : v.sieve t.f.unop) (hw : w.sieve t.f.unop) :
    move (read v _ hv _ (valid_subst z.2.down.op t.hc) z.1) g k =
    read w _ hw _ (valid_subst (move z g k).2.down.op t.hc) (move z g k).1 := by
  have ht : (move (W := all a) v (𝟙 X) k).sieve t.f.unop := e.symm ▸ hw
  refine (read_move _ _ _ _ _ _ _ _ ht).trans ?_
  refine (read_eq _ _ e _ ht hw _ _ _).trans ?_
  simp only [Chain.subst_comp, move_probe]
  rfl

def line : Line (probe Z I) M where
  val z s := read _ t.f (t.mem z s) _ (valid_subst z.2.down.op t.hc) z.1
  natural {_ _ J K} z s g k := by
    have e : move (L.val (changeCube t.x z) s) (𝟙 X) k =
        L.val (changeCube t.x (move z g k)) (Cube.comp k.unop s) := by
      rw [L.natural, changeCube_move]
    have h := t.mem (move z g k) (Cube.comp k.unop s)
    exact t.read_step z g k e _ h

def side (φ : Extent P) : Extent (probe Z I) where
  val z := φ.val (changeCube t.x z)
  natural z g k := by rw [φ.natural, changeCube_move]

variable {φ : Extent P} (b : Box (induced p q) L φ)

theorem cap_eq (x : Value P X I) :
    atLabel (induced p q) (atLabel b.cap x) = L.val x (Cube.endpoint _ false) :=
  congrArg (fun a => atLabel a x) b.start

theorem cap_mem (z : Value (probe.{u} Z I) U J) :
    (atLabel b.cap (changeCube t.x z)).sieve t.f.unop := by
  change (atLabel (induced p q) _).sieve t.f.unop
  rw [cap_eq]
  exact t.mem _ _

theorem tube_mem (z : Value (probe.{u} Z I) U J) (hz : Face.Full ((t.side φ).val z)) (s : Weight J) :
    (b.tube (changeCube t.x z) hz s).sieve t.f.unop := by
  change (atLabel (induced p q) _).sieve t.f.unop
  rw [b.over (changeCube t.x z) hz s]
  exact t.mem _ _

def cap : probe Z I ⟶ A :=
  transformation (P := probe Z I) (W := A)
    (fun z => read _ _ (t.cap_mem b z) _ (valid_subst z.2.down.op t.hc) z.1)
    (fun z g k => t.read_step z g k
      ((label_move b.cap _ _ _).symm.trans (congrArg (atLabel b.cap) (changeCube_move t.x z g k).symm))
      _ _)

def box : Box q t.line (t.side φ) where
  cap := t.cap b
  start := by
    apply NatTrans.ext
    funext U
    apply NatTrans.ext
    funext J
    apply ConcreteCategory.hom_ext
    intro z
    exact (read_post (p := p) (q := q) _ _ (t.cap_mem b z) _ _ _).trans
      (read_eq _ _ (cap_eq b (changeCube t.x z)) _ _ _ _ _ _)
  tube z hz s := read _ _ (t.tube_mem b z hz s) _ (valid_subst z.2.down.op t.hc) z.1
  over z hz s := (read_post (p := p) (q := q) _ _ (t.tube_mem b z hz s) _ _ _).trans
      (read_eq _ _ (b.over (changeCube t.x z) hz s) _ _ _ _ _ _)
  bottom z hz := read_eq _ _ (b.bottom (changeCube t.x z) hz) _ _ _ _ _ _
  natural z hz s g k h := by
    refine t.read_step z g k ?_ _ _
    change Face.Full (φ.val (changeCube t.x (move z g k))) at h
    revert h
    rw [changeCube_move]
    intro h
    exact b.natural _ _ _ _ _ _

end Observation
end SquareKit.Cubical.SmoothModes.PatchInput
