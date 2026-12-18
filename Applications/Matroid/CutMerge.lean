import Applications.Matroid.CutSums

/-! # Move one homogeneous run to the cheaper split -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.CutBlocks
open ColumnReduction
variable {E B : Type*} {tag : E → B} {d : Set E → ℕ}

theorem inside {xs ys : List E} (a z : List E) (hp : xs.Perm ys) (post : Bool)
    (hle : ∀ g : ℕ → ℕ, Monotone g → segment (g ∘ d) post xs z ≤ segment (g ∘ d) post ys z) :
    Improves d (a ++ xs ++ z) (a ++ ys ++ z) := by
  refine ⟨(hp.append_left a).append_right z,?_⟩
  intro g hg
  have h := hle g hg
  have hb : segment (g ∘ d) false xs z ≤ segment (g ∘ d) false ys z := by
    cases post
    · exact h
    have hx := shift (g ∘ d) xs z
    have hy := shift (g ∘ d) ys z
    rw [show labels (xs ++ z) = labels (ys ++ z) from
      Set.ext fun _ => (hp.append_right z).mem_iff] at hx
    omega
  simp only [List.append_assoc,segment_append,List.append_nil,
    segment_perm _ _ a (hp.append_right z)]
  omega

structure Run (tag : E → B) (b : B) (xs : List E) : Prop where
  nonempty : xs ≠ []
  same : ∀ e ∈ xs, tag e = b

variable {b : B} {l r : List E}

theorem Run.outside (h : Run tag b l) {e : E} (he : tag e ≠ b) : e ∉ l :=
  fun hm => he (h.same e hm)

/-- The two split values just inside the runs bound the charges of
all moved copies. The middle word may contain further copies. -/
theorem merge (hs : Split tag d) (hl : Run tag b l) (hr : Run tag b r)
    (a m z : List E) (hn : (l ++ m ++ r ++ z).Nodup) :
    Improves d (a ++ (l ++ r ++ m) ++ z) (a ++ (l ++ m ++ r) ++ z) ∨
    Improves d (a ++ (m ++ l ++ r) ++ z) (a ++ (l ++ m ++ r) ++ z) := by
  rw [List.append_assoc,List.append_assoc] at hn
  obtain ⟨dl,hd,hdis⟩ := List.nodup_append.mp hn
  obtain ⟨dm,drz,_⟩ := List.nodup_append.mp hd
  have dr := drz.of_append_left
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hl.nonempty
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hr.nonempty
  have out (u : E) (hu : u ∈ l) : u ∉ m ++ (r ++ z) :=
    fun h => hdis u hu u h rfl
  have middle (t : List E) (ht : t ⊆ m) (s : List E)
      (he : ∀ e, tag e ≠ b → (e ∈ s ↔ e ∈ r ++ z)) :
      d (labels (t ++ s)) ≤ d (labels (t ++ (r ++ z))) := by
    apply hs b _ _ ⟨y,by simp [hy],hr.same y hy⟩
      ⟨x,fun h => out x hx (List.mem_append.mpr
        ((List.mem_append.mp h).imp (fun h => ht h) id)),hl.same x hx⟩
    intro e h
    simp [he e h]
  rcases le_total (d (labels (m ++ (r ++ z)))) (d (labels (r ++ z))) with h|h
  · left
    apply inside a z (by simp only [List.append_assoc]; exact List.perm_append_comm.append_left l) false
    intro g hg
    have hm := segment_le (g ∘ d) false (ys := z) (zs := r ++ z) dm
      (fun t ht _ => hg (middle t ht z (fun e he => by simp [hr.outside he])))
    have hr' : segment (g ∘ d) false r (m ++ z) ≤ segment (g ∘ d) false r z := by
      apply segment_le _ _ dr
      rintro t ht ⟨u,hu,hu'⟩
      apply hg
      refine le_trans ?_ (h.trans ?_)
      · apply hs b _ _ ⟨y,by simp [hy],hr.same y hy⟩ ⟨x,out x hx,hl.same x hx⟩
        intro e he
        simp [hr.outside he,show e ∉ t from fun h => hr.outside he (ht h)]
      · apply hs b _ _ ⟨u,by simp [hu'.mpr rfl],hr.same u hu⟩
          ⟨x,fun h => out x hx (by
            rcases List.mem_append.mp h with h|h
            · simp [ht h]
            simp [h]),hl.same x hx⟩
        intro e he
        simp [hr.outside he,show e ∉ t from fun h => hr.outside he (ht h)]
    have hp : (r ++ (m ++ z)).Perm (m ++ (r ++ z)) := by
      simpa only [List.append_assoc] using
        (show (r ++ m).Perm (m ++ r) from List.perm_append_comm).append_right z
    simp only [segment_append,List.append_assoc,segment_perm _ _ l hp]
    omega
  · right
    apply inside a z (List.perm_append_comm.append_right r) true
    intro g hg
    have hm := segment_le (g ∘ d) true (ys := l ++ (r ++ z)) (zs := r ++ z) dm
      (fun t ht _ => hg (middle t ht _ (fun e he => by simp [hl.outside he])))
    have hl' : segment (g ∘ d) true l (r ++ z) ≤
        segment (g ∘ d) true l (m ++ (r ++ z)) := by
      apply segment_le _ _ dl
      rintro t ht ⟨u,hu,hu'⟩
      apply hg
      refine le_trans ?_ (h.trans ?_)
      · apply hs b _ _ ⟨y,by simp [hy],hr.same y hy⟩
          ⟨x,fun h => out x hx (by simp [List.mem_append.mp h]),hl.same x hx⟩
        intro e he
        simp [show e ∉ t from fun h => hl.outside he (ht h)]
      · apply hs b _ _ ⟨y,by simp [hy],hr.same y hy⟩
          ⟨u,fun h => (List.mem_append.mp h).elim
            (fun ht => by simp at hu'; exact hu' ht) (out u hu),hl.same u hu⟩
        intro e he
        simp [show e ∉ t from fun h => hl.outside he (ht h)]
    simp only [segment_append,List.append_assoc]
    omega

end Applications.Matroid.CutBlocks
