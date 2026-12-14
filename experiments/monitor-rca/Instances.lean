import Syntax

/-! Specialization of the testing tree and fixed-bound argument to formula codes. -/
namespace ReverseMath.Monitor
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {𝔐 : Model} [RCA₀ 𝔐] (H : Horizon 𝔐) (E : Evaluation 𝔐)

/-- A row imposes no restriction until its window fits. -/
def Pass (c s : 𝔐.N) : Prop :=
  H.h c < lh s → Reads E.r c s 0

def rows (F : 𝔐.N → 𝔐.N) : Set 𝔐.N :=
  {p | Pass H E (F (π₁ p)) (π₂ p)}

theorem rows_mem {F : 𝔐.N → 𝔐.N} (hf : F ∈ 𝔐.funs) : rows H E F ∈ 𝔐.sets := by
  have hm := H.mem
  have em := E.mem
  unfold rows Pass Reads addr
  exact RCA₀.setOf_mem (by rm_definability)

theorem row {F : 𝔐.N → 𝔐.N} {i s : 𝔐.N} :
    ⟪i, s⟫ ∈ rows H E F ↔ Pass H E (F i) s := by simp [rows]

theorem hereditary (F : 𝔐.N → 𝔐.N) : Hereditary (rows H E F) := by
  intro i s t hs ht hts hp
  refine (row H E).mpr fun h ↦ ?_
  have a := agreement H E E hs.1 ht.1 hts (F i) 0 (zero_le.trans_lt h) (by simpa using h)
  exact a.mpr ((row H E).mp hp (h.trans_le (ht.1.lh_le_of_subset hs.1 hts)))

theorem stable (F : 𝔐.N → 𝔐.N) {i b : 𝔐.N} (hb : H.h (F i) < b) :
    Stable (rows H E F) i b := by
  intro s t hs ht hts h hp
  have fit := hb.trans_le h
  refine (row H E).mpr fun _ ↦ ?_
  exact (agreement H E E hs.1 ht.1 hts (F i) 0 (zero_le.trans_lt fit)
    (by simpa using fit)).mp ((row H E).mp hp fit)

def Windows (F : 𝔐.N → 𝔐.N) : Prop :=
  ∀ m, ∃ s, IsBinarySeq s ∧ ∀ i < m, H.h (F i) < lh s ∧ Reads E.r (F i) s 0

def Common (F : 𝔐.N → 𝔐.N) (X : Set 𝔐.N) : Prop :=
  ∀ i, ∃ s, IsBinarySeq s ∧ AgreesWith s X ∧ H.h (F i) < lh s ∧ Reads E.r (F i) s 0

/-- The formula sequence must have a graph in the model. Only the trace is shared. -/
def SimpleCompact : Prop :=
  ∀ F ∈ 𝔐.funs, Windows H E F → ∃ X ∈ 𝔐.sets, Common H E F X

theorem finite {F : 𝔐.N → 𝔐.N} (hf : Windows H E F) : FinitePass (rows H E F) := by
  intro n
  obtain ⟨s, hs, hp⟩ := hf n
  rcases le_total n (lh s) with h | h
  · have ht := shorter hs (hs.1.restr h) (restr_subset_self _ _)
    exact ⟨_, ht, hs.1.restr_lh h, fun i hi ↦ hereditary H E F i _ _ hs ht
      (restr_subset_self _ _) ((row H E).mpr (fun _ ↦ (hp i hi).2))⟩
  obtain ⟨t, ht, hl, hz⟩ := RCA₀.exists_seq (𝔐 := 𝔐)
    (f := fun i ↦ if i < lh s then znth s i else 0) n
  have hb : IsBinarySeq t := by
    refine ⟨ht, fun i hi ↦ ?_⟩
    rw [hz i (hi.trans_le hl.le)]
    split
    · exact hs.2 _ ‹_›
    · exact Or.inl rfl
  have hst : s ⊆ t := (hs.1.subset_iff ht).mpr ⟨h.trans hl.ge, fun i hi ↦ by
    rw [hz i (hi.trans_le h), ite_eq_left hi]⟩
  refine ⟨t, hb, hl, fun i hi ↦ ?_⟩
  exact stable H E F (hp i hi).1 t s hb hs hst le_rfl
    ((row H E).mpr (fun _ ↦ (hp i hi).2))

theorem common {F : 𝔐.N → 𝔐.N} {X : Set 𝔐.N} (hp : GlobalPass (rows H E F) X) :
    Common H E F X := by
  intro i
  obtain ⟨s, hs, hl, ha, h⟩ := hp (H.h (F i) + 1)
  have fit : H.h (F i) < lh s := by rw [hl]; exact lt_add_one _
  exact ⟨s, hs, ha, fit, (row H E).mp (h i) fit⟩

theorem of_wkl (hw : WKL 𝔐) : SimpleCompact H E := by
  intro F hf hwindows
  obtain ⟨X, hX, hp⟩ := forward hw (rows_mem H E hf) (hereditary H E F) (finite H E hwindows)
  exact ⟨X, hX, common H E hp⟩

/-- One common upper bound on the widths removes the WKL hypothesis. -/
theorem uniform {F : 𝔐.N → 𝔐.N} (hf : F ∈ 𝔐.funs) (b : 𝔐.N) (hb : ∀ i, H.h (F i) < b)
    (hw : Windows H E F) : ∃ X ∈ 𝔐.sets, Common H E F X := by
  obtain ⟨X, hX, hp⟩ := bounded (rows_mem H E hf) (hereditary H E F) b
    (fun i ↦ stable H E F (hb i)) (finite H E hw)
  exact ⟨X, hX, common H E hp⟩


/-- The least sufficient width is itself an internal function. At m = 0
the minimum is zero. No sequence of witnessing words is required. -/
theorem widths {F : 𝔐.N → 𝔐.N} (hf : F ∈ 𝔐.funs) :
    ∃ w ∈ 𝔐.funs, ∀ m b, w m ≤ b ↔ ∀ i < m, H.h (F i) < b := by
  have hm := H.mem
  let P := fun m b ↦ ∀ i < m, H.h (F i) < b
  have hx (m : 𝔐.N) : ∃ w, P m w ∧ ∀ b < w, ¬P m b := by
    obtain ⟨b, hb⟩ := RCA₀.bounding (𝔐 := 𝔐) (a := m)
      (R := fun i j ↦ H.h (F i) = j) (fun i _ ↦ ⟨_, rfl⟩)
    have hp : P m b := by
      intro i hi
      obtain ⟨j, hj, he⟩ := hb i hi
      exact he.symm ▸ hj
    exact RCA₀.least_number (𝔐 := 𝔐) hp (by unfold P; rm_definability)
  choose w hw hl using hx
  refine ⟨w, RCA₀.fun_mem (RCA₀.definableFn_of_least (P := P) hw hl
    (by unfold P; rm_definability)), fun m b ↦ ?_⟩
  exact ⟨fun h i hi ↦ (hw m i hi).trans_le h, fun h ↦ not_lt.mp fun hlt ↦ hl m b hlt h⟩

theorem exact_windows {F w : 𝔐.N → 𝔐.N}
    (hw : ∀ m b, w m ≤ b ↔ ∀ i < m, H.h (F i) < b) :
    Windows H E F ↔ ∀ m, ∃ s, IsBinarySeq s ∧ lh s = w m ∧ ∀ i < m, Reads E.r (F i) s 0 := by
  constructor
  · intro h m
    obtain ⟨s, hs, hp⟩ := h m
    have le := (hw m (lh s)).mpr fun i hi ↦ (hp i hi).1
    have ht := shorter hs (hs.1.restr le) (restr_subset_self _ _)
    have hl := hs.1.restr_lh le
    refine ⟨_, ht, hl, fun i hi ↦ ?_⟩
    have fit := (hw m _).mp hl.ge i hi
    exact (row H E).mp (hereditary H E F i _ _ hs ht (restr_subset_self _ _)
      ((row H E).mpr (fun _ ↦ (hp i hi).2))) fit
  · intro h m
    obtain ⟨s, hs, hl, hp⟩ := h m
    exact ⟨s, hs, fun i hi ↦ ⟨(hw m _).mp hl.ge i hi, hp i hi⟩⟩
end ReverseMath.Monitor
