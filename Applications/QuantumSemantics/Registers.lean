import Applications.QuantumSemantics.Erasure

/-! Relate labelled partial traces by permutations on the two sides of a split. -/

namespace QuantumSemantics.Encryption
open Matrix Channel
noncomputable section

abbrev Labels (m : ℕ) := Finset (Fin m)
variable {m n : ℕ} {A B C D E R : Type}

abbrev Kept (s t : Labels m) := ({i // i ∈ s} → Bit) × ({i // i ∈ t} → Bit)

/-- Every retained coordinate depends only on the first argument, and
every hidden coordinate depends only on the second. -/
def Wiring (s t : Labels m) (p : B × E ≃ Pairs m) : Prop :=
  ∀ (b b' : B) (e e' : E) i,
    (p (b,e)).1 i = (if i ∈ s then (p (b,e')).1 i else (p (b',e)).1 i) ∧
    (p (b,e)).2 i = (if i ∈ t then (p (b,e')).2 i else (p (b',e)).2 i)

private theorem factor_equiv (f : B × E ≃ C × D) (b₀ : B) (e₀ : E)
    (h : ∀ b e, f (b,e) = ((f (b,e₀)).1, (f (b₀,e)).2)) :
    ∃ (u : B ≃ C) (v : E ≃ D), ∀ b e, f (b,e) = (u b, v e) := by
  let g := fun b => (f (b,e₀)).1
  let k := fun e => (f (b₀,e)).2
  have hg : Function.Bijective g := by
    constructor
    · intro b c he
      have : f (b,e₀) = f (c,e₀) := (h b e₀).trans ((congrArg (fun x => (x,k e₀)) he).trans (h c e₀).symm)
      exact (Prod.mk.inj (f.injective this)).1
    · intro c
      obtain ⟨⟨b,e⟩,hf⟩ := f.surjective (c,k e₀)
      exact ⟨b, congrArg Prod.fst ((h b e).symm.trans hf)⟩
  have hk : Function.Bijective k := by
    constructor
    · intro b c he
      have : f (b₀,b) = f (b₀,c) := (h b₀ b).trans ((congrArg (fun x => (g b₀,x)) he).trans (h b₀ c).symm)
      exact (Prod.mk.inj (f.injective this)).2
    · intro d
      obtain ⟨⟨b,e⟩,hf⟩ := f.surjective (g b₀,d)
      exact ⟨e, congrArg Prod.snd ((h b e).symm.trans hf)⟩
  exact ⟨Equiv.ofBijective g hg, Equiv.ofBijective k hk, h⟩

variable {s t : Labels m} {p : B × E ≃ Pairs m}

theorem Wiring.permutations (h : Wiring s t p) :
    ∃ (u : B ≃ Kept s t) (v : E ≃ (({i // i ∉ s} → Bit) × ({i // i ∉ t} → Bit))),
      ∀ b e, subsetSplit s t (u b,v e) = p (b,e) := by
  obtain ⟨⟨b₀,e₀⟩,_⟩ := p.surjective (0,0)
  let f := p.trans (subsetSplit s t).symm
  have hf : ∀ b e, f (b,e) = ((f (b,e₀)).1, (f (b₀,e)).2) := by
    intro b e
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · funext i
      exact (h b b₀ e e₀ i).1.trans (ite_eq_left i.property)
    · funext i
      exact (h b b₀ e e₀ i).2.trans (ite_eq_left i.property)
    · funext i
      exact (h b b₀ e e₀ i).1.trans (ite_eq_right i.property)
    · funext i
      exact (h b b₀ e e₀ i).2.trans (ite_eq_right i.property)
  obtain ⟨u,v,hv⟩ := factor_equiv f b₀ e₀ hf
  exact ⟨u,v,fun b e => (subsetSplit s t).eq_symm_apply.mp (hv b e).symm⟩

variable [Fintype B] [Fintype E] [Fintype R] [DecidableEq R]

theorem Wiring.marginal (h : Wiring s t p) :
    ∃ u : B ≃ Kept s t, ∀ ρ : Operator (Pairs m),
      ((Channel.discard (subsetSplit s t)).run ρ).submatrix u u =
        (Channel.discard p).run ρ := by
  obtain ⟨u,v,hv⟩ := h.permutations
  refine ⟨u, fun ρ => ?_⟩
  ext x y
  rw [submatrix_apply, marginal_entry, marginal_entry, ← Equiv.sum_comp v]
  simp_rw [hv]

theorem Wiring.reference (h : Wiring s t p) :
    ∃ u : B ≃ Kept s t, ∀ ρ : Operator (Pairs m × R),
      ((Channel.discard (subsetSplit s t)).extend.run ρ).submatrix
        (Prod.map u id) (Prod.map u id) = (Channel.discard p).extend.run ρ := by
  obtain ⟨u,hu⟩ := h.marginal
  refine ⟨u, fun ρ => ?_⟩
  ext ⟨x,i⟩ ⟨y,j⟩
  have he := hu (block ρ i j)
  rw [← block_extend, ← block_extend] at he
  exact congrFun (congrFun he x) y

def mask (s : Labels m) (i : Fin m) : Bool := decide (i ∈ s)

theorem mask_sign (s : Labels m) : ∏ i, sign (mask s i) = (-1 : ℂ) ^ s.card := by
  simp [mask, sign]

def halfSplit (s : Labels m) := (Equiv.prodComm _ _).trans (exchange (mask s))

theorem half_wiring (h : ∀ i, i ∈ t ↔ i ∉ s) : Wiring s t (halfSplit s) := by
  intro b c e f i
  by_cases hi : i ∈ s <;> simp [halfSplit, exchange, mask, h, hi]

variable (S N : Labels (n+1)) (j : Fin (n+1))

def rest (S : Labels (n+1)) (j : Fin (n+1)) : Labels n :=
  Finset.univ.filter fun i => j.succAbove i ∈ S

theorem mem_rest (i : Fin n) : i ∈ rest S j ↔ j.succAbove i ∈ S := by simp [rest]

def fullSplit :=
  enlarge (selection j (mask (rest S j))) (extras (rest S j ∩ rest N j))

theorem full_wiring (hs : j ∈ S) (ht : j ∈ N) (hc : ∀ i, i ∈ S ∨ i ∈ N) :
    Wiring S N (fullSplit S N j) := by
  rintro ⟨⟨b,k⟩,u⟩ ⟨⟨c,l⟩,v⟩ e f i
  cases i using Fin.succAboveCases j with
  | x => simp [fullSplit, enlarge, selection, exchange, join, hs, ht]
  | p i =>
    specialize hc (j.succAbove i)
    by_cases a : j.succAbove i ∈ S <;> by_cases b : j.succAbove i ∈ N <;>
      simp_all [fullSplit, enlarge, selection, exchange, balanced, join, mask,
        extras, Equiv.piEquivPiSubtypeProd_symm_apply, mem_rest]

def omittedSplit :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr (subsetSplit (rest S j) (rest N j)) (Equiv.refl _)).trans (skipPair j))

theorem omitted_wiring (hs : j ∉ S) (ht : j ∉ N) :
    Wiring S N (omittedSplit S N j) := by
  intro b c e f i
  cases i using Fin.succAboveCases j with
  | x => simp [omittedSplit, skipPair, join, hs, ht]
  | p i =>
    by_cases a : j.succAbove i ∈ S <;> by_cases d : j.succAbove i ∈ N <;>
      simp [omittedSplit, skipPair, join, subsetSplit, extras, mem_rest,
        Equiv.piEquivPiSubtypeProd_symm_apply, a, d]

theorem omitted_run (ρ : Operator (Pairs (n+1))) :
    (Channel.discard (omittedSplit S N j)).run ρ =
      (Channel.discard (subsetSplit (rest S j) (rest N j))).run
        ((Channel.discard (skipPair j)).run ρ) := by
  ext
  simp_rw [marginal_entry, Fintype.sum_prod_type]
  rfl

end
end QuantumSemantics.Encryption
