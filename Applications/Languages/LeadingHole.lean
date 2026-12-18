import Applications.Containers.Calculus
import Applications.Languages.DecompositionBridge
import Applications.Languages.Parser

/-! Restrict structural holes to the left boundary and retain the parses. -/
noncomputable section
set_option autoImplicit false
namespace LanguageWitnesses.Boundary
open Applications.Containers
variable {α : Type} {w v : List α} {a b : α} {P Q : Language α}

abbrev Occurrence (a : α) (w : List α) := {i : Fin w.length // w.get i = a}

def hole (i : Occurrence a w) : Hole (Fin w.length) α :=
  ⟨i.1,fun j => w.get j.1⟩

theorem reconstruct (i : Occurrence a w) :
    List.ofFn (fill (hole i) a) = w := by
  have e : fill (hole i) a = w.get := by
    funext j
    by_cases hj : j = i.1
    · subst j
      exact (at_hole (hole i) a).trans i.2.symm
    · exact away (hole i) _ _ hj
  rw [e, List.ofFn_get]

structure Leading (a : α) (w : List α) where
  pos : Occurrence a w
  first : pos.1.val = 0

instance : Subsingleton (Leading a w) where
  allEq := by
    rintro ⟨⟨i,hi⟩,h⟩ ⟨⟨j,hj⟩,k⟩
    obtain rfl : i = j := Fin.ext (h.trans k.symm)
    rfl

def head (a : α) (v : List α) : Leading a (a :: v) :=
  ⟨⟨⟨0,by simp⟩,rfl⟩,rfl⟩

theorem Leading.word (p : Leading a w) : w = a :: w.tail := by
  cases w with
  | nil => exact Fin.elim0 p.pos.1
  | cons b v =>
    have e : p.pos.1 = ⟨0,by simp⟩ := Fin.ext p.first
    have h := p.pos.2
    rw [e] at h
    exact congrArg (fun c => c :: v) (show b = a from h)

theorem replace (p : Leading a w) (b : α) :
    List.ofFn (fill (hole p.pos) b) = b :: w.tail := by
  have aux (v : List α) (q : Leading a (a :: v)) :
      List.ofFn (fill (hole q.pos) b) = b :: v := by
    obtain rfl : q = head a v := Subsingleton.elim _ _
    rw [List.ofFn_succ]
    congr 1
    · exact at_hole (hole (head a v).pos) _
    · have h : (fun j : Fin v.length => fill (hole (head a v).pos) b j.succ) = v.get := by
        funext j
        exact away (hole (head a v).pos) _ _ (Fin.succ_ne_zero j)
      exact (congrArg List.ofFn h).trans (List.ofFn_get _)
  generalize hv : w.tail = v
  have hw := p.word.trans (congrArg _ hv)
  subst w
  exact aux v p

structure Residual (P : Language α) (a : α) (v : List α) where
  word : List α
  site : Leading a word
  tail : word.tail = v
  witness : P word

def consume (P : Language α) (a : α) (v : List α) : Residual P a v ≃ derivative P a v where
  toFun r := show P (a :: v) from (r.site.word.trans (congrArg (List.cons a) r.tail)) ▸ r.witness
  invFun x := ⟨a :: v,head a v,rfl,x⟩
  left_inv := by
    rintro ⟨w,p,h,x⟩
    have e := p.word.trans (congrArg (List.cons a) h)
    subst w
    obtain rfl : p = head a v := Subsingleton.elim _ _
    rfl
  right_inv _ := rfl

/-- Read a then b by composing the two boundary equivalences. -/
def twice (P : Language α) (a b : α) (v : List α) :
    Residual (Residual P a) b v ≃ P (a :: b :: v) :=
  (consume _ b v).trans (consume _ a (b :: v))

def concatLeft (P Q : Language α) (a : α) (v : List α) :
    Concat (derivative P a) Q v ≃ Concat (Residual P a) Q v where
  toFun c := ⟨c.leftWord,c.rightWord,c.joined,(consume _ _ _).symm c.leftParse,c.rightParse⟩
  invFun c := ⟨c.leftWord,c.rightWord,c.joined,consume _ _ _ c.leftParse,c.rightParse⟩
  left_inv := by rintro ⟨u,w,h,x,y⟩; simp
  right_inv := by rintro ⟨u,w,h,x,y⟩; simp

/-- In the nullable branch the right factor supplies the marked head.
Otherwise the left factor supplies it and the right parse is unchanged. -/
def split (P Q : Language α) (a : α) (v : List α) :
    Residual (Concat P Q) a v ≃
      (P [] × Residual Q a v) ⊕ Concat (Residual P a) Q v :=
  (consume _ _ _).trans ((derivativeConcatIso P Q a v).toEquiv.trans
    (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (consume Q a v).symm)
      (concatLeft P Q a v)))

theorem parser [DecidableEq α] (p : Parser P) (a : α) (v : List α) :
    ((p.derive a).parse v).test = true ↔ Nonempty (Residual P a v) :=
  ((p.derive a).parse_correct v).trans (consume _ _ _).symm.nonempty_congr

open Convolution.WordDecomposition
variable {R : Type}

def weight [Mul R] (p : ∀ w, P w → R) (q : ∀ w, Q w → R) (c : Concat P Q w) :=
  p c.leftWord c.leftParse * q c.rightWord c.rightParse

/-- Compute the same weight from the two branches. The coefficient of the
empty left parse stays on the left even in a noncommutative semiring. -/
theorem split_weight [Mul R] (p : ∀ w, P w → R) (q : ∀ w, Q w → R)
    (r : Residual (Concat P Q) a v) :
    weight p q (consume _ _ _ r) =
      Sum.elim (fun t => p [] t.1 * q (a :: v) (consume Q a v t.2))
        (weight (P := Residual P a) (fun u s => p (a :: u) (consume P a u s)) q)
        (split P Q a v r) := by
  obtain ⟨t,rfl⟩ := (split P Q a v).symm.surjective r
  rw [Equiv.apply_symm_apply]
  cases t <;> rfl

def series [AddCommMonoid R] [∀ w, Fintype (P w)] (p : ∀ w, P w → R) : Convolution.Series α R :=
  ⟨fun w => ∑ x : P w, p w x⟩

variable [Semiring R]

theorem weighted [∀ w, Fintype (P w)] [∀ w, Fintype (Q w)]
    (p : ∀ w, P w → R) (q : ∀ w, Q w → R) (a : α) (v : List α) :
    letI := concatFintype P Q (a :: v)
    (∑ c : Concat P Q (a :: v), weight p q c) =
      series p [] * series q (a :: v) +
      (Convolution.derivative a (series p) * series q) v := by
  let := concatFintype P Q (a :: v)
  let : ∀ u, Fintype (derivative P a u) := fun u => inferInstanceAs (Fintype (P (a :: u)))
  let := concatFintype (derivative P a) Q v
  let e := (derivativeConcatIso P Q a v).toEquiv
  rw [← e.symm.sum_comp (weight p q), Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · simp only [series, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  · exact weighted_concat (P := derivative P a) (fun u x => p (a :: u) x) q v


/-- Recover the series rule from the witness calculation with a single
weighted witness at every word, including at words with zero weight. -/
theorem series_rule (f g : Convolution.Series α R) (a : α) :
    Convolution.derivative a (f * g) =
      Convolution.scale (f []) (Convolution.derivative a g) +
      Convolution.derivative a f * g := by
  let T : Language α := fun _ => Unit
  let : ∀ w, Fintype (T w) := fun _ => inferInstanceAs (Fintype Unit)
  let p : ∀ w, T w → R := fun w _ => f w
  let q : ∀ w, T w → R := fun w _ => g w
  have ep : series p = f := by
    apply Convolution.Series.ext_coeff
    intro w
    simp [series, p, T]
  have eq : series q = g := by
    apply Convolution.Series.ext_coeff
    intro w
    simp [series, q, T]
  apply Convolution.Series.ext_coeff
  intro v
  have h := weighted p q a v
  have hw : (series p * series q) (a :: v) =
      series p [] * series q (a :: v) +
      (Convolution.derivative a (series p) * series q) v :=
    (weighted_concat p q (a :: v)).symm.trans h
  rw [ep,eq] at hw
  exact hw

end LanguageWitnesses.Boundary
