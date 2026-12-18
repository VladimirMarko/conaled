import Applications.Containers.Composition

/-! Regroup a labelled partition by its word of visits, keeping the partition. -/
noncomputable section
set_option autoImplicit false
namespace Applications.Containers.Visits
open Blocks
open Classical
variable {I J X : Type} {n : ℕ}

/-- Each block selects one coordinate. Several blocks may select the same one. -/
abbrev Choice (I : Type) (n : ℕ) := Σ c : OrderedFinpartition n, Fin c.length → I

def visits (d : Choice I n) (i : Fin n) : I := d.2 (d.1.index i)

def Compatible (w : Fin n → I) (c : OrderedFinpartition n) : Prop :=
  ∀ i j, c.index i = c.index j → w i = w j

abbrev Grouping (w : Fin n → I) := {c : OrderedFinpartition n // Compatible w c}

def label (w : Fin n → I) (p : Grouping w) (b : Fin p.1.length) : I :=
  w (p.1.emb b ⟨0, p.1.partSize_pos b⟩)

theorem label_index (w : Fin n → I) (p : Grouping w) (i : Fin n) :
    label w p (p.1.index i) = w i :=
  p.2 _ _ (index_emb _ _ _)

theorem label_emb (w : Fin n → I) (p : Grouping w) (b : Fin p.1.length)
    (a : Fin (p.1.partSize b)) : label w p b = w (p.1.emb b a) := by
  simpa only [index_emb] using label_index w p (p.1.emb b a)

/-- Recover block colours from a visit word exactly when each block is monochrome. -/
def regroup (I : Type) (n : ℕ) : Choice I n ≃ Σ w : Fin n → I, Grouping w where
  toFun d := ⟨visits d, d.1, fun _ _ h => congrArg d.2 h⟩
  invFun z := ⟨z.2.1, label z.1 z.2⟩
  left_inv := by
    rintro ⟨c,l⟩
    refine Sigma.ext (rfl : c = c) (heq_of_eq ?_)
    funext b
    exact congrArg l (index_emb c b _)
  right_inv := by
    rintro ⟨w,p⟩
    have aux (v : Fin n → I) (hv : Compatible v p.1) (e : v = w) :
        (⟨v, p.1, hv⟩ : Σ u, Grouping u) = ⟨w,p⟩ := by subst v; rfl
    exact aux _ _ (funext (label_index w p))

theorem regroup_sum [Fintype I] {R : Type} [AddCommMonoid R]
    (weight : ∀ c : OrderedFinpartition n, (Fin c.length → I) → R) :
    (∑ c, ∑ l, weight c l) =
      ∑ w : Fin n → I, ∑ p : Grouping w, weight p.1 (label w p) := by
  have h := ((regroup I n).symm.sum_comp (fun d => weight d.1 d.2)).symm
  simp only [Fintype.sum_sigma] at h
  exact h

/-- Address equality forces the coarsest compatible grouping. -/
theorem unique (w : Fin n → I) (p : Grouping w) (hl : Function.Injective (label w p)) :
    (⟨p.1, label w p, hl⟩ : Labelled I n) = (classify I n).symm w := by
  apply (classify I n).injective
  rw [Equiv.apply_symm_apply]
  exact funext (label_index w p)

theorem coarser (w : Fin n → I) (p : Grouping w) (i j : Fin n)
    (h : p.1.index i = p.1.index j) :
    ((classify I n).symm w).1.index i = ((classify I n).symm w).1.index j := by
  apply ((classify I n).symm w).2.injective
  change classify I n ((classify I n).symm w) i = classify I n ((classify I n).symm w) j
  rw [Equiv.apply_symm_apply]
  exact p.2 i j h

/-- The grouping read from any structural frame agrees with classification
of its outer itinerary. The inner embeddings and payloads stay in the pieces. -/
def itinerary (z : Higher.Pieces I J X n) : Choice I n := ⟨z.1, z.2.1.1⟩

theorem outer_word (z : Higher.Pieces I J X n) :
    visits (itinerary z) = fun i => ((Higher.compose I J X n z).1 i).1 := rfl

theorem structural (z : Higher.Pieces I J X n) (x : Fin n → X) :
    let w := visits (itinerary z)
    (classify I n).symm w = ⟨z.1,z.2.1.1⟩ ∧
    Higher.fill (Higher.compose I J X n z) x =
      Function.uncurry (Higher.fill z.2.1 fun b =>
        Higher.fill (z.2.2 b) (x ∘ z.1.emb b)) := by
  refine ⟨?_, Higher.fill_compose z x⟩
  let p := (regroup I n (itinerary z)).2
  have h : label (visits (itinerary z)) p = ⇑z.2.1.1 :=
    funext fun b => congrArg z.2.1.1 (index_emb z.1 b _)
  have hi : Function.Injective (label (visits (itinerary z)) p) := by
    rw [h]
    exact z.2.1.1.injective
  refine (unique _ p hi).symm.trans ?_
  exact Sigma.ext rfl (heq_of_eq (DFunLike.ext' h))

/-- A visit with distinct pairs makes its second coordinates injective
inside each monochromatic block, even before requiring maximal blocks. -/
theorem inside (a : Fin n ↪ I × J) (p : Grouping (fun i => (a i).1))
    (b : Fin p.1.length) :
    Function.Injective (fun j => (a (p.1.emb b j)).2) := by
  intro i j hij
  apply (p.1.emb_strictMono b).injective
  apply a.injective
  exact Prod.ext (p.2 _ _ ((index_emb _ _ _).trans (index_emb _ _ _).symm)) hij

/-- Read weights in original label order, including interleaved blocks. -/
def ordered {R : Type} [Monoid R] (u : Fin n → I → R) (w : Fin n → I) : R :=
  (List.ofFn fun i => u i (w i)).prod

theorem weighted [Fintype I] {R : Type} [Semiring R]
    (u : Fin n → I → R) (v : ∀ c : OrderedFinpartition n, (Fin c.length → I) → R) :
    (∑ c, ∑ l, ordered u (visits ⟨c,l⟩) * v c l) =
      ∑ w : Fin n → I, ordered u w * ∑ p : Grouping w, v p.1 (label w p) := by
  rw [regroup_sum (fun c l => ordered u (visits ⟨c,l⟩) * v c l)]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hw : visits ⟨p.1,label w p⟩ = w := funext (label_index w p)
  rw [hw]

/-- No extra grouping choice remains for structural substitution. -/
theorem maximal_iff (w : Fin n → I) (p : Grouping w) :
    Function.Injective (label w p) ↔
      ∀ i j, w i = w j → p.1.index i = p.1.index j := by
  constructor
  · intro h i j hij
    apply h
    rw [label_index, label_index, hij]
  · intro h i j hij
    have e := h _ _ (show w (p.1.emb i ⟨0,p.1.partSize_pos i⟩) =
      w (p.1.emb j ⟨0,p.1.partSize_pos j⟩) from hij)
    simpa only [index_emb] using e

end Applications.Containers.Visits
