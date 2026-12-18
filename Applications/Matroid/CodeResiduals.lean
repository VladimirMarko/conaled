import Applications.Matroid.CodeLanguage

/-! # Classify all derivatives of a code language, including rejection -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker.CodeLanguage
open LanguageDerivatives SyndromeDecoder
variable {E : Type} {n : ℕ} (e : Fin n ≃ E) (C : Submodule Bit (E → Bit))

abbrev Layer (i : Fin (n+1)) := CodeState C (beforeCut e i)
abbrev States := Set.range (after e C)

variable (i : Fin (n+1))

def representative (s : Layer e C i) : C :=
  Function.surjInv (codeState_surjective C (beforeCut e i)) s

theorem represents (s : Layer e C i) :
    codeState C (beforeCut e i) (representative e C i s) = s :=
  Function.surjInv_eq _ _

def live (s : Layer e C i) := after e C (pre e i (representative e C i s).val)

theorem live_state (x : C) :
    live e C i (codeState C (beforeCut e i) x) = after e C (pre e i x.val) :=
  (after_eq_iff e C i _ _).mpr (represents e C i _)

theorem live_injective : Function.Injective (live e C i) := by
  intro s t h
  have he := (after_eq_iff e C i _ _).mp h
  rwa [represents,represents] at he

theorem live_witness (s : Layer e C i) :
    post e i (representative e C i s).val ∈ live e C i s :=
  (accepts_cross e C i _ _).mpr rfl

theorem live_ne_zero (s : Layer e C i) : live e C i s ≠ 0 :=
  fun h => by have hw := live_witness e C i s; rw [h] at hw; exact hw

theorem layer_cases (u : List Bit) (hu : u.length = i.val) :
    after e C u = 0 ∨ ∃ s, live e C i s = after e C u := by
  by_cases h : ∃ t, t ∈ after e C u
  · obtain ⟨t,x,hx⟩ := h
    right
    refine ⟨codeState C (beforeCut e i) x,?_⟩
    rw [live_state,pre,hx,← hu,List.take_left]
  exact Or.inl (Language.ext fun t => iff_of_false (fun ht => h ⟨t,ht⟩) (fun ht => ht))

theorem live_length {s : Layer e C i} {t} (h : t ∈ live e C i s) : i.val + t.length = n := by
  have hl := length_after e C h
  rwa [length_pre] at hl

def classify : Option (Σ j, Layer e C j) → Language Bit
  | none => 0
  | some ⟨j,s⟩ => live e C j s

theorem classify_injective : Function.Injective (classify e C) := by
  rintro (_|⟨i,s⟩) (_|⟨j,t⟩) h
  · rfl
  · exact (live_ne_zero e C j t h.symm).elim
  · exact (live_ne_zero e C i s h).elim
  change live e C i s = live e C j t at h
  have hw := live_witness e C i s
  have hl := live_length e C i hw
  rw [h] at hw
  have hj := live_length e C j hw
  obtain rfl : i = j := Fin.ext (by omega)
  rw [live_injective e C i h]

theorem dead : after e C (List.replicate (n+1) 0) = 0 := by
  apply Language.ext
  intro t
  apply iff_of_false _ (fun h => h)
  intro h
  have he := length_after e C h
  simp at he; omega

theorem classify_range : Set.range (classify e C) = States e C := by
  ext L
  constructor
  · rintro ⟨(_|⟨j,s⟩),rfl⟩
    · exact ⟨_,dead e C⟩
    exact ⟨pre e j (representative e C j s).val,rfl⟩
  rintro ⟨u,rfl⟩
  by_cases h : u.length ≤ n
  · let j : Fin (n+1) := ⟨_,Nat.lt_succ_of_le h⟩
    rcases layer_cases e C j u rfl with he|⟨s,hs⟩
    · exact ⟨none,he.symm⟩
    exact ⟨some ⟨j,s⟩,hs⟩
  refine ⟨none,Language.ext fun t => iff_of_false (fun ht => ht) ?_⟩
  intro ht
  have := length_after e C ht
  omega

end Applications.Matroid.FieldPlucker.CodeLanguage
