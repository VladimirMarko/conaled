import ReverseMath.Principles.TreePaths
import ReverseMath.RCA0.Functions

/-! Hereditary tests on finite binary words in arbitrary RCA₀ models. -/
namespace ReverseMath.Monitor
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A passing longer word passes on restriction. Short tests that do not fit yet are deferred. -/
def Hereditary (G : Set V) : Prop :=
  ∀ i s t, IsBinarySeq s → IsBinarySeq t → t ⊆ s → ⟪i, s⟫ ∈ G → ⟪i, t⟫ ∈ G

/-- A passing prefix of length at least b fixes a positive answer on all extensions. -/
def Stable (G : Set V) (i b : V) : Prop :=
  ∀ s t, IsBinarySeq s → IsBinarySeq t → t ⊆ s → b ≤ lh t → ⟪i, t⟫ ∈ G → ⟪i, s⟫ ∈ G

def FinitePass (G : Set V) : Prop :=
  ∀ n, ∃ s, IsBinarySeq s ∧ lh s = n ∧ ∀ i < n, ⟪i, s⟫ ∈ G

def GlobalPass (G X : Set V) : Prop :=
  ∀ n, ∃ s, IsBinarySeq s ∧ lh s = n ∧ AgreesWith s X ∧ ∀ i, ⟪i, s⟫ ∈ G

def tests (G : Set V) : Set V := {s | IsBinarySeq s ∧ ∀ i < lh s, ⟪i, s⟫ ∈ G}

lemma shorter {s t : V} (hs : IsBinarySeq s) (ht : Arithmetic.Seq t) (h : t ⊆ s) :
    IsBinarySeq t := by
  refine ⟨ht, fun i hi ↦ ?_⟩
  rw [ht.znth_eq_of_subset hs.1 h hi]
  exact hs.2 i (hi.trans_le (ht.lh_le_of_subset hs.1 h))

lemma tree {G : Set V} (h : Hereditary G) : IsBinaryTree (tests G) := by
  refine ⟨⟨fun _ hs ↦ hs.1.1, fun s hs t ht hts ↦ ?_⟩, fun _ hs ↦ hs.1⟩
  have hb := shorter hs.1 ht hts
  exact ⟨hb, fun i hi ↦ h i s t hs.1 hb hts (hs.2 i (hi.trans_le
    (ht.lh_le_of_subset hs.1.1 hts)))⟩

variable {𝔐 : Model} [RCA₀ 𝔐]

/-- After WKL, revisit the path at a level past the row number to discharge that row. -/
theorem forward (hw : WKL 𝔐) {G : Set 𝔐.N} (hg : G ∈ 𝔐.sets)
    (hh : Hereditary G) (hf : FinitePass G) : ∃ X ∈ 𝔐.sets, GlobalPass G X := by
  have ht := tree hh
  have hm : tests G ∈ 𝔐.sets := by
    unfold tests IsBinarySeq
    exact RCA₀.setOf_mem (by rm_definability)
  have hi : IsInfinite (tests G) := by
    apply ht.isInfinite_iff.mpr
    intro n
    obtain ⟨s, hs, hl, hp⟩ := hf n
    exact ⟨s, ⟨hs, hl.symm ▸ hp⟩, hl⟩
  obtain ⟨X, hX, hp⟩ := hw _ hm ht hi
  refine ⟨X, hX, fun n ↦ ?_⟩
  obtain ⟨t, ht', hl, ha⟩ := hp.exists_agreesWith n
  refine ⟨t, ht'.1, hl, ha, fun i ↦ ?_⟩
  obtain ⟨s, hs, he, hb⟩ := hp.exists_agreesWith (max n (i + 1))
  apply hh i s t hs.1 ht'.1
  · exact AgreesWith.subset ht'.1 hs.1 ha hb (by rw [hl, he]; exact le_max_left _ _)
  · exact hs.2 i (by rw [he]; exact (lt_add_one i).trans_le (le_max_right _ _))

/-- Collect a failure index for each candidate code at one level and derive a contradiction. -/
theorem survivor {G : Set 𝔐.N} (hg : G ∈ 𝔐.sets) (hh : Hereditary G)
    (hf : FinitePass G) (b : 𝔐.N) :
    ∃ s, IsBinarySeq s ∧ lh s = b ∧ ∀ i, ⟪i, s⟫ ∈ G := by
  by_contra! h
  have hbad : ∀ s < Exp.exp ⟪b, 1⟫, ∃ i, (IsBinarySeq s ∧ lh s = b) → ⟪i, s⟫ ∉ G := by
    intro s _
    by_cases hs : IsBinarySeq s ∧ lh s = b
    · obtain ⟨i, hi⟩ := h s hs.1 hs.2
      exact ⟨i, fun _ ↦ hi⟩
    · exact ⟨0, fun e ↦ (hs e).elim⟩
  obtain ⟨k, hk⟩ := RCA₀.bounding (𝔐 := 𝔐) hbad (by unfold IsBinarySeq; rm_definability)
  obtain ⟨s, hs, hl, hp⟩ := hf (max b k)
  have hb : b ≤ lh s := hl.symm ▸ le_max_left _ _
  have ht := shorter hs (hs.1.restr hb) (restr_subset_self _ _)
  have he := hs.1.restr_lh hb
  obtain ⟨i, hi, hn⟩ := hk _ (ht.lt_exp he.le)
  exact hn ⟨ht, he⟩ (hh i _ _ hs ht (restr_subset_self _ _)
    (hp i (hi.trans_le (le_max_right _ _))))

theorem window {X : Set 𝔐.N} (hx : X ∈ 𝔐.sets) (n : 𝔐.N) :
    ∃ t, IsBinarySeq t ∧ lh t = n ∧ AgreesWith t X := by
  classical
  obtain ⟨t, ht, hl, hz⟩ := RCA₀.exists_seq (𝔐 := 𝔐) (f := fun i ↦ if i ∈ X then 1 else 0) n
  have ht' : IsBinarySeq t := by
    refine ⟨ht, fun i hi ↦ ?_⟩
    rw [hz i (hi.trans_le hl.le)]
    split <;> simp
  have ha' : AgreesWith t X := by
    intro i hi
    rw [hz i (hi.trans_le hl.le)]
    by_cases hm : i ∈ X <;> simp [hm]
  exact ⟨t, ht', hl, ha'⟩

/-- Pad one surviving word with zeros. This needs no tree path principle. -/
theorem bounded {G : Set 𝔐.N} (hg : G ∈ 𝔐.sets) (hh : Hereditary G) (b : 𝔐.N)
    (hb : ∀ i, Stable G i b) (hf : FinitePass G) : ∃ X ∈ 𝔐.sets, GlobalPass G X := by
  classical
  obtain ⟨s, hs, he, hp⟩ := survivor hg hh hf b
  let X := {i | i < b ∧ znth s i = 1}
  have hx : X ∈ 𝔐.sets := by
    unfold X
    exact RCA₀.setOf_mem (by rm_definability)
  have ha : AgreesWith s X := fun i hi ↦ ⟨fun h ↦ ⟨hi.trans_le he.le, h⟩, fun h ↦ h.2⟩
  refine ⟨X, hx, fun n ↦ ?_⟩
  obtain ⟨t, ht', hl, ha'⟩ := window hx n
  refine ⟨t, ht', hl, ha', fun i ↦ ?_⟩
  rcases le_total (lh s) (lh t) with h | h
  · exact hb i t s ht' hs (AgreesWith.subset hs ht' ha ha' h) he.ge (hp i)
  · exact hh i s t hs ht' (AgreesWith.subset ht' hs ha' ha h) (hp i)

end ReverseMath.Monitor
