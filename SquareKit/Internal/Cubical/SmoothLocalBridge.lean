import SquareKit.Internal.Cubical.SmoothCompareTotal
import SquareKit.Internal.Cubical.SmoothLocalOperations

/-! Compare local extensions with a vertical equivalence between their inputs. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u
variable {H E B S T W : Ordinary.{u}} {i : H ⟶ S} {k : H ⟶ E} {e : E ⟶ B}
    {j : B ⟶ T} {p : S ⟶ W} {q : T ⟶ W} {t : E ⟶ W} {a : B ⟶ W}
    {f : S ⟶ T} {m : E ⟶ S} {g : T ⟶ S}

theorem Line.Above.post_over {L : Line H E} {b : H ⟶ W}
    (h : L.Above t (Line.const b)) (r : m ≫ p = t) :
    (L.post m).Above p (Line.const b) :=
  fun x z => (congrArg (fun y => atLabel y (L.val x z)) r).trans (h x z)

namespace LocalLifting
variable (I : LocalLifting i) (K : LocalLifting k) (J : LocalLifting j)
    (v : VerticalInverse t a e) (P : LocalOperations p) (Q : LocalOperations q)
    (him : k ≫ m = i) (hm : m ≫ p = t) (hj : j ≫ q = a)
    (hf : f ≫ q = p) (u : i ≫ f = k ≫ e ≫ j)
    (hg : g ≫ p = q) (w : j ≫ g = v.inv ≫ m)

include I v P him hm hf u hg w in
theorem bridge_left :
    ∃ L : Line S S, L.Above p (Line.const p) ∧ L.atEnd false = f ≫ g ∧ L.atEnd true = 𝟙 S := by
  have b : i ≫ p = k ≫ t := by rw [← him, Category.assoc, hm]
  let l := (v.left.reindex k).post m
  have d : l.Above p (Line.const (i ≫ p)) := by
    rw [b]
    exact Line.Above.post_over (L := v.left.reindex k) (fun x z => v.left_over (atLabel k x) z) hm
  have s : l.atEnd false = i ≫ f ≫ g := by
    change (k ≫ v.left.atEnd false) ≫ m = _
    rw [← Category.assoc i, u]
    simp only [v.left_start, Category.assoc, w]
  have r : l.atEnd true = i ≫ 𝟙 S := by
    change (k ≫ v.left.atEnd true) ≫ m = _
    rw [v.left_finish, Category.comp_id, him, Category.comp_id]
  obtain ⟨L, h, x, y, _⟩ := I.line P.patch P.lawful (f := f ≫ g) (by rw [Category.assoc, hg, hf])
    (Category.id_comp _) l d s r
  exact ⟨L, h, x, y⟩

include K v Q him hm hj hf u in
theorem bridge_middle :
    ∃ L : Line B T, L.Above q (Line.const a) ∧ L.atEnd false = v.inv ≫ m ≫ f ∧
      L.atEnd true = j := by
  have b : (e ≫ j) ≫ q = t := by rw [Category.assoc, hj, v.over]
  have c : (m ≫ f) ≫ q = t := by rw [Category.assoc, hf, hm]
  have r : k ≫ m ≫ f = k ≫ e ≫ j := by rw [← Category.assoc, him, u]
  obtain ⟨D, d, x, y, _⟩ := K.line Q.patch Q.lawful c b (Line.const (k ≫ e ≫ j))
    (by rw [← b, ← Category.assoc]; intro; intros; rfl) r.symm rfl
  let l := D.reindex v.inv
  have h : l.Above q (Line.const a) := by
    rw [← v.inv_over]
    exact fun x z => d (atLabel v.inv x) z
  have s : l.atEnd true = (v.right.post j).atEnd false := by
    change v.inv ≫ D.atEnd true = v.right.atEnd false ≫ j
    rw [y, v.right_start, Category.assoc]
  obtain ⟨L, o, l₀, l₁⟩ := PathStart.change_end (Composition.homogeneous_lawful Q.lawful)
    h (Line.Above.post_over (L := v.right) v.right_over hj) s
  refine ⟨L, o, l₀.trans (congrArg (v.inv ≫ ·) x), l₁.trans ?_⟩
  change v.right.atEnd true ≫ j = j
  rw [v.right_finish, Category.id_comp]

include I K J v P Q hj hf u in
theorem bridge : Nonempty (VerticalInverse p q f) := by
  have b : i ≫ p = k ≫ t := by
    rw [← hf, ← Category.assoc, u, Category.assoc, Category.assoc, hj, v.over]
  obtain ⟨m, l, r⟩ := K.lift P.patch P.lawful i t b
  obtain ⟨g, w, hg⟩ := J.lift P.patch P.lawful (v.inv ≫ m) q (by rw [Category.assoc, r, v.inv_over, hj])
  obtain ⟨D, d, x, y⟩ := I.bridge_left v P l r hf u hg w
  obtain ⟨L, o, s, z⟩ := K.bridge_middle v Q l r hj hf u
  obtain ⟨C, c, a₀, a₁, _⟩ := J.line Q.patch Q.lawful (f := g ≫ f) (by rw [Category.assoc, hf, hg])
    (Category.id_comp _) L (by rw [hj]; exact o)
    (by rw [s, ← Category.assoc j, w, Category.assoc]) (by rw [z, Category.comp_id])
  exact ⟨⟨hf, g, hg, D, d, x, y, C, c, a₀, a₁⟩⟩
end LocalLifting
end SquareKit.Cubical.SmoothModes
