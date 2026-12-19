import SquareKit.Internal.Cubical.SmoothNamedExtension

/-! Nested Flat elimination into the local universe. The first leaf
still has an ordinary second argument. Only the second leaf returns the
original branch. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Decoding
universe u
variable {K : Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K}
    (P : LocalOperations p) {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (h : IsPullback m q p (delta (p.app here)))
    {t : C ⟶ δ (B.obj here)} {a : Bool → (δ (B.obj here) ⟶ C)}
    {T : LocalOperations (source t a)}
    (N : LocalCode T decoderOps.{u})

structure NamedCode where
  innerCode : Extension (box q) (source t a)
  inner_leaf : innerCode.Returns N
  first : space q ⟶ pullback (display p) (display p)
  square : IsPullback first (display q) (pairBase p) (box p)
  second : first ≫ pullback.snd _ _ = change h
  outerCode : Extension first innerCode.display
  outer_leaf : outerCode.Returns innerCode.name

include P in
theorem named_code : Nonempty (NamedCode h N) := by
  obtain ⟨c, u⟩ := Extension.named N (LocalLifting.leaf _)
  obtain ⟨i, e, w⟩ := first_square h
  have f := Composition.pull_lawful (filled P.lawful)
    (IsPullback.of_hasPullback (display p) (display p)).flip
  have g : LocalLifting i := LocalLifting.base_change (LocalLifting.leaf _) e f
  obtain ⟨b, v⟩ := Extension.named c.name g
  exact ⟨⟨c, u, i, e, w, b, v⟩⟩

namespace NamedCode
variable {h N} (D : NamedCode h N)

theorem left : (box q ≫ D.first) ≫ pairBase p = raw.map q ≫ box p := by
  erw [Category.assoc, D.square.w, ← Category.assoc, box, display, leaf_over]

theorem right : (box q ≫ D.first) ≫ pullback.snd _ _ = raw.map m ≫ box p := by
  rw [Category.assoc, D.second]
  exact onMap_box h.w

theorem restrict :
    D.outerCode.name.Restricts N (box q ≫ D.first) (D.innerCode.unit ≫ D.outerCode.unit) :=
  D.outer_leaf.trans D.inner_leaf

theorem branch : (box q ≫ D.first) ≫ D.outerCode.code = N.code :=
  D.restrict.code

variable {J : Context.{u+1}} {k : J ⟶ K} {x y : δ J ⟶ A}
    (u : x ≫ p = delta k) (v : y ≫ p = delta k)

include u v in
theorem at_boxes :
    ∃ z : δ J ⟶ B, z ≫ q = raw.map x ∧ z ≫ m = y ∧
      let r := raw.map z ≫ box q ≫ D.first
      r ≫ pairBase p = introMap p x ∧
      r ≫ pullback.snd _ _ = introMap p y ∧ r ≫ D.outerCode.code = raw.map z ≫ N.code := by
  have w : y ≫ p = raw.map x ≫ delta (p.app here) :=
    v.trans ((raw.map_comp x p).symm.trans (congrArg raw.map u)).symm
  let z := h.lift _ _ w
  have a : z ≫ m = y := h.lift_fst _ _ _
  have b : z ≫ q = raw.map x := h.lift_snd _ _ _
  refine ⟨z, b, a, ?_, ?_, ?_⟩
  · erw [Category.assoc, D.left, ← Category.assoc, ← raw.map_comp, b]
    rfl
  · erw [Category.assoc, D.right, ← Category.assoc, ← raw.map_comp, a]
  · erw [Category.assoc, D.branch]

include u in
theorem first_box {T : Ordinary.{u+1}} {m₀ : T ⟶ δ J}
    (v : T ⟶ space p) (e : v ≫ display p = m₀ ≫ delta k) :
    ∃ w : T ⟶ space q, w ≫ display q = m₀ ≫ raw.map x ∧
      w ≫ change h = v ∧
      let r := w ≫ D.first
      r ≫ pairBase p = m₀ ≫ introMap p x ∧
      r ≫ pullback.snd _ _ = v ∧ r ≫ D.outerCode.code = w ≫ D.innerCode.code := by
  have t : v ≫ display p = (m₀ ≫ raw.map x) ≫ delta (p.app here) := by
    erw [e, Category.assoc, ← raw.map_comp, u]
    rfl
  let w := (Flat.square h).lift _ _ t
  have a : w ≫ display q = m₀ ≫ raw.map x := (Flat.square h).lift_snd _ _ _
  have b : w ≫ change h = v := (Flat.square h).lift_fst _ _ _
  refine ⟨w, a, b, ?_, ?_, ?_⟩
  · erw [Category.assoc, D.square.w, ← Category.assoc, a, Category.assoc]
  · erw [Category.assoc, D.second, b]
  · exact (Category.assoc _ _ _).trans (congrArg (w ≫ ·) D.outer_leaf.code)
end NamedCode
end SquareKit.Cubical.SmoothModes.Flat

namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Decoding Flat
universe u
variable {K : Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K}
    (P : LocalOperations p) (s : SmallFibers.{u+1, u} p)
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A} {x : δ (A.obj here) ⟶ B}
    (h : IsPullback m q p (delta (p.app here)))
    {t : C ⟶ δ (B.obj here)} {j : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x t j a)

def codeBranch : LocalCode (sourceOps M.over ((P.pull h).pull M.square).lawful) decoderOps :=
  classifyLocal (Flat.small (Vertical.small_fibers (SmallFibers.pull (SmallFibers.pull s h) M.square))) _

theorem path_code :
    ∃ D : NamedCode h (codeBranch P s h M),
      (Flat.box q ≫ D.first) ≫ D.outerCode.code = (codeBranch P s h M).code ∧
      (D.innerCode.unit ≫ D.outerCode.unit) ≫ D.outerCode.front = (codeBranch P s h M).map ∧
      Composition.pull D.innerCode.filled D.innerCode.unit_square =
        (sourceOps M.over ((P.pull h).pull M.square).lawful).comp ∧
      D.innerCode.patch.pull D.innerCode.unit_square = (sourceOps M.over ((P.pull h).pull M.square).lawful).patch ∧
      Composition.pull D.outerCode.filled D.outerCode.unit_square =
        Composition.pull local_lawful D.innerCode.decoded ∧
      D.outerCode.patch.pull D.outerCode.unit_square = D.innerCode.patch := by
  obtain ⟨D⟩ := named_code P h (codeBranch P s h M)
  exact ⟨D, D.restrict.code, D.restrict.map, D.inner_leaf.recover.1,
    D.inner_leaf.recover.2, D.outer_leaf.recover⟩
end SquareKit.Cubical.SmoothModes.Crisp
