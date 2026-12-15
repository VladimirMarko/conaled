import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-! A word of outer addresses is a partition labelled injectively by addresses.
Prepending an address preserves Mathlib's order of blocks by greatest index. -/
namespace Applications.Containers.Blocks
open OrderedFinpartition
variable {n : ℕ} {I : Type}

abbrev Labelled (I : Type) (n : ℕ) := Σ c : OrderedFinpartition n, Fin c.length ↪ I

noncomputable def word (z : Labelled I n) (j : Fin n) : I := z.2 (z.1.index j)

theorem index_emb (c : OrderedFinpartition n) (i : Fin c.length) (j : Fin (c.partSize i)) :
    c.index (c.emb i j) = i :=
  congrArg Sigma.fst (c.equivSigma.symm_apply_apply ⟨i,j⟩)

private theorem index_of (c : OrderedFinpartition n) (i : Fin c.length) (j : Fin n)
    (h : ∃ k, c.emb i k = j) : c.index j = i := by
  obtain ⟨k,rfl⟩ := h
  exact index_emb c i k

set_option backward.isDefEq.respectTransparency false in
private theorem left_succ (c : OrderedFinpartition n) (j : Fin n) :
    c.extendLeft.index j.succ = (c.index j).succ := by
  apply index_of
  exact ⟨c.invEmbedding j, by simp [extendLeft]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem middle_succ (c : OrderedFinpartition n) (i : Fin c.length) (j : Fin n) :
    (c.extendMiddle i).index j.succ = c.index j := by
  apply index_of
  by_cases h : c.index j = i
  · subst i
    have e : (c.extendMiddle (c.index j)).partSize (c.index j) =
        c.partSize (c.index j) + 1 := by simp
    exact ⟨(c.invEmbedding j).succ.cast e.symm, by simp [extendMiddle]⟩
  · have e : (c.extendMiddle i).partSize (c.index j) = c.partSize (c.index j) := by simp [h]
    exact ⟨(c.invEmbedding j).cast e.symm, by simp [extendMiddle,h]⟩

private abbrev Step (I : Type) (c : OrderedFinpartition n) :=
  Σ o : Option (Fin c.length), Fin (c.extend o).length ↪ I

private def peel (c : OrderedFinpartition n) : Step I c → (Fin c.length ↪ I) × I
  | ⟨none,l⟩ => (⟨fun j => l j.succ,l.injective.comp (Fin.succ_injective _)⟩,l (0 : Fin (c.length+1)))
  | ⟨some i,l⟩ => (l,l i)

private theorem peel_bijective (c : OrderedFinpartition n) :
    Function.Bijective (peel (I := I) c) := by
  constructor
  · rintro ⟨o,l⟩ ⟨p,k⟩ h
    have e := congrArg Prod.fst h
    have a := congrArg Prod.snd h
    cases o <;> cases p
    · have : l = k := by
        ext j
        exact Fin.cases a (fun i => DFunLike.congr_fun e i) j
      cases this; rfl
    · rename_i i
      exact (Fin.succ_ne_zero i (l.injective ((DFunLike.congr_fun e i).trans a.symm))).elim
    · rename_i i
      exact (Fin.succ_ne_zero i (k.injective ((DFunLike.congr_fun e i).symm.trans a))).elim
    · rename_i i j
      change l = k at e
      subst k
      obtain rfl := l.injective (show l i = l j from a)
      rfl
  · rintro ⟨l,a⟩
    by_cases h : a ∈ Set.range l
    · obtain ⟨i,rfl⟩ := h
      exact ⟨⟨some i,l⟩,rfl⟩
    · refine ⟨⟨none,⟨Fin.cons a l,Fin.cons_injective_of_injective h l.injective⟩⟩,?_⟩
      apply Prod.ext
      · ext i; exact Fin.cons_succ (α := fun _ => I) a l i
      · rfl

private noncomputable def grow (I : Type) (n : ℕ) :
    (Σ c : OrderedFinpartition n, Step I c) ≃ Labelled I (n+1) :=
  (Equiv.sigmaAssoc (fun (c : OrderedFinpartition n) (o : Option (Fin c.length)) =>
    Fin (c.extend o).length ↪ I)).symm.trans
    (Equiv.sigmaCongr (extendEquiv n) (fun _ => Equiv.refl _))

private noncomputable def consWord (e : Labelled I n ≃ (Fin n → I)) :
    (Σ c : OrderedFinpartition n, Step I c) ≃ (Fin (n+1) → I) :=
  (Equiv.sigmaCongrRight fun c => Equiv.ofBijective (peel c) (peel_bijective c)).trans
    ((Equiv.sigmaProdDistrib _ _).symm.trans
      ((Equiv.prodComm _ _).trans
        ((Equiv.prodCongr (Equiv.refl _) e).trans (Fin.consEquiv (fun _ => I)))))

private theorem bijective (I : Type) (n : ℕ) : Function.Bijective (word (I := I) (n := n)) := by
  induction n with
  | zero =>
    constructor
    · rintro ⟨c,l⟩ ⟨p,k⟩ _
      obtain rfl : c = p := Subsingleton.elim _ _
      have : l = k := by
        ext j
        exact (Nat.not_lt_zero _ (lt_of_lt_of_le j.isLt c.length_le)).elim
      cases this; rfl
    · intro f
      exact ⟨⟨atomic 0,⟨Fin.elim0,fun j => Fin.elim0 j⟩⟩,funext fun j => Fin.elim0 j⟩
  | succ n ih =>
    let e := Equiv.ofBijective word ih
    suffices h : word ∘ grow I n = ⇑(consWord e) by
      exact (Function.Bijective.of_comp_iff _ (grow I n).bijective).mp (h.symm ▸ (consWord e).bijective)
    funext z j
    obtain ⟨c,o,l⟩ := z
    cases o with
    | none =>
      change l (c.extendLeft.index j) =
        (Fin.cons (l (0 : Fin (c.length+1))) (fun i => l (c.index i).succ) : Fin (n+1) → I) j
      cases j using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        apply congrArg l
        exact index_of _ _ _ ⟨⟨0,by simp⟩,by simp [extendLeft]⟩
      | succ j => rw [left_succ, Fin.cons_succ]
    | some i =>
      change l ((c.extendMiddle i).index j) =
        (Fin.cons (l i) (fun a => l (c.index a)) : Fin (n+1) → I) j
      cases j using Fin.cases with
      | zero => rw [index_extendMiddle_zero, Fin.cons_zero]
      | succ j => rw [middle_succ, Fin.cons_succ]

/-- Blocks are labelled by distinct outer addresses. Reading the label
at each index forgets exactly the partition determined by those addresses. -/
noncomputable def classify (I : Type) (n : ℕ) : Labelled I n ≃ (Fin n → I) :=
  Equiv.ofBijective word (bijective I n)

end Applications.Containers.Blocks
