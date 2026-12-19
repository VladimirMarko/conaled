import SquareKit.Internal.Cubical.SmoothRecenter
import SquareKit.Internal.Cubical.SmoothLocalOperations

/-! Apply the based rule to path motives. A computation path on the
branch suffices to obtain recovery at every argument. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u

def BasedInduction {W X : Ordinary.{u+1}} (x : W ⟶ X) : Prop :=
  ∀ {M : Ordinary.{u+1}} {d : M ⟶ X}, LocalOperations d →
    SmallFibers.{u+1,u} d → ∀ z : W ⟶ M, z ≫ d = x →
    ∃ j : X ⟶ M, j ≫ d = 𝟙 _ ∧ Witness.Joined d x (x ≫ j) z

namespace BasedInduction
variable {W X Y T B : Ordinary.{u+1}} {x : W ⟶ X} {i : X ⟶ Y} (J : BasedInduction x)

include J in
theorem extend (h : LocalLifting i) : BasedInduction (x ≫ i) := by
  intro M d D s z e
  let t := IsPullback.of_hasPullback d i
  let a := t.lift z x e
  obtain ⟨j, b, L, v, l, r⟩ := J (D.pull t) (SmallFibers.pull s t) a (t.lift_snd _ _ _)
  have g : (j ≫ pullback.fst d i) ≫ d = i := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, b, Category.id_comp]
  obtain ⟨m, k, u⟩ := h D.patch D.lawful _ g
  refine ⟨m, u, L.post (pullback.fst d i), ?_, ?_, ?_⟩
  · intro Z I y a
    exact (congrArg (fun f => atLabel f (L.val y a)) t.w).trans (congrArg (atLabel i) (v y a))
  · change L.atEnd false ≫ pullback.fst d i = _
    rw [l, Category.assoc, Category.assoc, k]
  · exact (congrArg (· ≫ pullback.fst d i) r).trans (t.lift_fst _ _ _)

include J in
theorem compare {q : T ⟶ B} {w : X ⟶ B} {f g : X ⟶ T}
    (Q : LocalOperations q) (s : SmallFibers.{u+1,u} q)
    (hf : f ≫ q = w) (hg : g ≫ q = w)
    (j : Witness.Joined q (x ≫ w) (x ≫ f) (x ≫ g)) :
    Witness.Joined q w f g := by
  let a : Bool → (X ⟶ T) := Bool.rec f g
  have e : Vertical.Along q w a := ⟨by intro k; cases k; exact hf; exact hg⟩
  obtain ⟨H, v, l, r⟩ := j
  obtain ⟨z, u, _⟩ := e.line_exists x H v (by intro k; cases k; exact l; exact r)
  have t : SmallFibers.{u+1,u} e.display :=
    Vertical.small_fibers (SmallFibers.pull s (IsPullback.of_hasPullback q w))
  obtain ⟨m, b, _⟩ := J (Q.paths e) t z u
  have c : (e.line m).Above q (Line.const (m ≫ e.display ≫ w)) := e.line_above m
  rw [← Category.assoc, b, Category.id_comp] at c
  have y (k) : (e.line m).atEnd k = a k := by rw [e.line_end, b, Category.id_comp]
  exact ⟨e.line m, c, y false, y true⟩

include J in
theorem map {q : T ⟶ B} (Q : LocalOperations q) (s : SmallFibers.{u+1,u} q)
    (w : X ⟶ B) {z : W ⟶ T} (e : z ≫ q = x ≫ w) :
    ∃ f : X ⟶ T, f ≫ q = w ∧ Witness.Joined q (x ≫ w) (x ≫ f) z := by
  let t := IsPullback.of_hasPullback q w
  obtain ⟨m, b, L, v, l, r⟩ := J (Q.pull t) (SmallFibers.pull s t)
    (t.lift z x e) (t.lift_snd _ _ _)
  refine ⟨m ≫ pullback.fst q w, ?_, L.post (pullback.fst q w), ?_, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, b, Category.id_comp]
  · intro Z I y a
    exact (congrArg (fun f => atLabel f (L.val y a)) t.w).trans (congrArg (atLabel w) (v y a))
  · exact (congrArg (· ≫ pullback.fst q w) l).trans (Category.assoc _ _ _)
  · exact (congrArg (· ≫ pullback.fst q w) r).trans (t.lift_fst _ _ _)

variable {p : X ⟶ B} {q : Y ⟶ B} {f : X ⟶ Y} {g : Y ⟶ X} {y : W ⟶ Y}

include J in
theorem recover (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    (hf : f ≫ q = p) (hg : g ≫ p = q)
    (a : Witness.Joined q (x ≫ p) (x ≫ f) y)
    (b : Witness.Joined p (x ≫ p) (y ≫ g) x) :
    Witness.Joined p p (f ≫ g) (𝟙 _) := by
  obtain ⟨L, v, l, r⟩ := a.post hg
  obtain ⟨M, u, m, n⟩ := b
  have k : M.reverse.Above p (Line.const (x ≫ p)) := fun z i => u z (Chain.reverse i)
  obtain ⟨H, h, t, w⟩ := compare_lifts P.lawful v k
    (r.trans ((M.reverse_atEnd true).trans m).symm)
  exact J.compare P s (by rw [Category.assoc, hg, hf]) (Category.id_comp _)
    ⟨H, h, t.trans (l.trans (Category.assoc _ _ _)),
      w.trans (((M.reverse_atEnd false).trans n).trans (Category.comp_id _).symm)⟩

include J in
theorem inverse (K : BasedInduction y)
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    (Q : LocalOperations q) (t : SmallFibers.{u+1,u} q)
    (e : y ≫ q = x ≫ p) (hf : f ≫ q = p) (hg : g ≫ p = q)
    (a : Witness.Joined q (x ≫ p) (x ≫ f) y)
    (b : Witness.Joined p (y ≫ q) (y ≫ g) x) :
    ∃ v : VerticalInverse p q f, v.inv = g := by
  obtain ⟨L, u, l, r⟩ := J.recover P s hf hg a (by rw [← e]; exact b)
  obtain ⟨R, v, m, n⟩ := K.recover Q t hg hf b (by rw [e]; exact a)
  exact ⟨⟨hf, g, hg, L, u, l, r, R, v, m, n⟩, rfl⟩

end BasedInduction

namespace Recenter
variable {W Y T : Ordinary.{u+1}} {y : W ⟶ Y} {q : Y ⟶ W}
    {Q : Composition q} (hq : Q.Lawful) (hy : y ≫ q = 𝟙 _)

theorem refl_point :
    ∃ b : W ⟶ (singleton hy).total, b ≫ (singleton hy).display = y ∧
      (singleton hy).line b = Line.const y := by
  apply (singleton hy).line_exists y (Line.const y) (fun _ _ => rfl)
  intro j
  cases j
  · change y = y ≫ q ≫ y
    rw [← Category.assoc, hy, Category.id_comp]
  · exact (Category.comp_id _).symm

include hq in
theorem path_induction {b : W ⟶ (singleton hy).total} (h : b ≫ (singleton hy).display = y) :
    BasedInduction b := by
  intro M d D _ z e
  obtain ⟨c, j⟩ := singleton_contraction hq hy
  obtain ⟨I⟩ := induce (Composition.total_lawful ((singleton hy).lawful hq) hq)
    D.lawful (by rw [← Category.assoc, h, hy]) e c j
  exact ⟨_, I.section_over D.lawful, I.beta, I.vertical, I.begin_at, I.end_at⟩

def codeLift {p : T ⟶ Y} (F : Composition p) {x : W ⟶ T} (hx : x ≫ p = y) :=
  let a := singleton hy
  F.followLine (a.line (𝟙 _)) ((a.display ≫ q) ≫ x) (by
    rw [a.line_end, Category.id_comp]
    change ((a.display ≫ q) ≫ x) ≫ p = a.display ≫ q ≫ y
    rw [Category.assoc, hx, Category.assoc])

/-- Encode by actual transport in the display of codes. The path at
reflexivity comes from the very same lift, read backwards. -/
theorem encode_refl {p : T ⟶ Y} {F : Composition p} (hp : F.Lawful)
    {x : W ⟶ T} (hx : x ≫ p = y)
    {b : W ⟶ (singleton hy).total} (h : b ≫ (singleton hy).display = y)
    (r : (singleton hy).line b = Line.const y) :
    let a := singleton hy
    let L := codeLift hy F hx
    L.Above p (a.line (𝟙 _)) ∧
      L.atEnd false = (a.display ≫ q) ≫ x ∧ L.atEnd true ≫ p = a.display ∧
      (L.reindex b).reverse.Above p (Line.const (b ≫ a.display)) ∧
      (L.reindex b).reverse.atEnd false = b ≫ L.atEnd true ∧
      (L.reindex b).reverse.atEnd true = x := by
  let a := singleton hy
  let z := (a.display ≫ q) ≫ x
  have start : z ≫ p = (a.line (𝟙 _)).atEnd false := by
    rw [a.line_end, Category.id_comp]
    change ((a.display ≫ q) ≫ x) ≫ p = a.display ≫ q ≫ y
    rw [Category.assoc, hx, Category.assoc]
  let L := codeLift hy F hx
  have u : L.Above p (a.line (𝟙 _)) := F.followLine_over hp start
  have s : L.atEnd false = z := F.followLine_start hp start
  refine ⟨u, s, ?_, ?_, (Line.reverse_atEnd _ false).trans rfl,
    (Line.reverse_atEnd _ true).trans ?_⟩
  · rw [Line.Above.atEnd u, a.line_end, Category.id_comp]
    exact Category.comp_id _
  · have e : (a.line (𝟙 _)).reindex b = Line.const (b ≫ a.display) := by
      rw [← a.line_pre, Category.comp_id, h]
      exact r
    intro Z I t j
    exact (u (atLabel b t) (Chain.reverse j)).trans
      (congrArg (fun H => Line.val H t (Chain.reverse j)) e)
  · change b ≫ L.atEnd false = _
    unfold z at s
    rw [s, ← Category.assoc, ← Category.assoc, h, hy, Category.id_comp]

theorem encode {p : T ⟶ Y} {F : Composition p} (hp : F.Lawful)
    {x : W ⟶ T} (hx : x ≫ p = y)
    {b : W ⟶ (singleton hy).total} (h : b ≫ (singleton hy).display = y)
    (r : (singleton hy).line b = Line.const y) :
    let a := singleton hy
    let L := codeLift hy F hx
    L.Above p (a.line (𝟙 _)) ∧
      L.atEnd false = (a.display ≫ q) ≫ x ∧ L.atEnd true ≫ p = a.display ∧
      Witness.Joined p (b ≫ a.display) (b ≫ L.atEnd true) x := by
  obtain ⟨o, l, t, a⟩ := encode_refl hy hp hx h r
  exact ⟨o, l, t, (codeLift hy F hx |>.reindex b).reverse, a⟩

variable {X : Ordinary.{u+1}} {i : X ⟶ T} {x : W ⟶ X} {p : T ⟶ Y}
    (J : BasedInduction x) (H : LocalLifting i) (hx : (x ≫ i) ≫ p = y)
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    (Q' : LocalOperations q) (t : SmallFibers.{u+1,u} q)

/- Extend a specified branch with computation at the chosen reflexive path. -/
include J H hx P s Q' t in
theorem comparison_with {b : W ⟶ (singleton hy).total} {branch : X ⟶ (singleton hy).total}
    (h : b ≫ (singleton hy).display = y) (r : (singleton hy).line b = Line.const y)
    (o : branch ≫ (singleton hy).display = i ≫ p)
    (w : Witness.Joined (singleton hy).display (x ≫ i ≫ p) (x ≫ branch) b) :
    let a := singleton hy
    ∃ (decode : T ⟶ a.total) (v : VerticalInverse p a.display decode) (L : Line a.total T),
      i ≫ decode = branch ∧ L = codeLift hy P.comp hx ∧ L.Above p (a.line (𝟙 _)) ∧
      L.atEnd false = (a.display ≫ q) ≫ (x ≫ i) ∧ v.inv = L.atEnd true ∧
      Witness.Joined p (b ≫ a.display) (b ≫ v.inv) (x ≫ i) := by
  let a := singleton hy
  let U := Q'.paths a
  have small : SmallFibers.{u+1,u} a.display :=
    Vertical.small_fibers (SmallFibers.pull t (IsPullback.of_hasPullback q q))
  have e : b ≫ a.display = (x ≫ i) ≫ p := h.trans hx.symm
  obtain ⟨decode, d, u⟩ := H.lift U.patch U.lawful branch p o
  have k : Witness.Joined a.display ((x ≫ i) ≫ p) ((x ≫ i) ≫ decode) b := by
    rw [Category.assoc, Category.assoc, d]
    exact w
  let L := codeLift hy P.comp hx
  obtain ⟨l, f, g, z⟩ := encode hy P.lawful hx h r
  obtain ⟨v, inv⟩ := BasedInduction.inverse (J.extend H) (path_induction Q'.lawful hy h)
    P s U small e u g k z
  exact ⟨decode, v, L, d, rfl, l, f, inv, by rw [inv]; exact z⟩

include J H hx P s Q' t in
theorem comparison :
    let a := singleton hy
    ∃ (b : W ⟶ a.total) (branch : X ⟶ a.total)
      (decode : T ⟶ a.total) (v : VerticalInverse p a.display decode) (L : Line a.total T),
      b ≫ a.display = y ∧ a.line b = Line.const y ∧
      i ≫ decode = branch ∧ Witness.Joined a.display (x ≫ i ≫ p) (x ≫ branch) b ∧
      L = codeLift hy P.comp hx ∧ L.Above p (a.line (𝟙 _)) ∧ L.atEnd false = (a.display ≫ q) ≫ (x ≫ i) ∧
      v.inv = L.atEnd true ∧ Witness.Joined p (b ≫ a.display) (b ≫ v.inv) (x ≫ i) := by
  let a := singleton hy
  let U := Q'.paths a
  have small : SmallFibers.{u+1,u} a.display :=
    Vertical.small_fibers (SmallFibers.pull t (IsPullback.of_hasPullback q q))
  obtain ⟨b, h, r⟩ := refl_point hy
  have e : b ≫ a.display = (x ≫ i) ≫ p := h.trans hx.symm
  obtain ⟨branch, o, w⟩ := J.map U small (i ≫ p) (e.trans (Category.assoc _ _ _))
  obtain ⟨decode, v, L, d, l, f, g, inv, z⟩ := comparison_with hy J H hx P s Q' t h r o w
  exact ⟨b, branch, decode, v, L, h, r, d, w, l, f, g, inv, z⟩

end Recenter
end SquareKit.Cubical.SmoothModes
