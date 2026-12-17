import Applications.Matroid.CodeState

/-! # An optimal conventional trellis in any fixed label order -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open Function Set
universe u v w
variable {k : Type u} {E : Type v} {n : ℕ} (e : Fin n ≃ E)

/-- Labels strictly before a cut, including the two endpoint cuts. -/
def beforeCut (i : Fin (n+1)) : Set E := {a | (e.symm a).val < i.val}

/-- Edges may be nondeterministic. A word is accepted by any complete
path. A missing edge needs no explicit rejecting vertex. -/
structure CodeTrellis (k : Type u) (n : ℕ) where
  State : Fin (n+1) → Type w
  Edge : ∀ j : Fin n, State j.castSucc → k → State j.succ → Prop

namespace CodeTrellis
variable (T : CodeTrellis k n)

def Path (x : E → k) (s : ∀ i, T.State i) : Prop :=
  ∀ j : Fin n, T.Edge j (s j.castSucc) (x (e j)) (s j.succ)

def Accepts (x : E → k) : Prop := ∃ s, T.Path e x s

variable [Field k] (C : Submodule k (E → k))

def Presents : Prop := ∀ x, T.Accepts e x ↔ x ∈ C

/-- Splicing paths at any common vertex gives an accepted splice of words. -/
theorem splice {x y : E → k} {s t : ∀ i, T.State i} (hs : T.Path e x s)
    (ht : T.Path e y t) (i : Fin (n+1)) (hi : s i = t i) :
    T.Accepts e (spliceWord (beforeCut e i) x y) := by
  refine ⟨fun l ↦ if l < i then s l else t l,fun j ↦ ?_⟩
  dsimp only
  have hsucc : j.succ.val = j.val + 1 := rfl
  have hmem : e j ∈ beforeCut e i ↔ j.val < i.val := by simp [beforeCut]
  by_cases hj : j.val < i.val
  · rw [spliceWord_of_mem _ _ _ (hmem.mpr hj),ite_eq_left (show j.castSucc < i from hj)]
    by_cases h : j.succ < i
    · rw [ite_eq_left h]
      exact hs j
    rw [ite_eq_right h]
    have he : j.succ = i := by omega
    have ht' : s j.succ = t j.succ := by rw [he,hi]
    rw [← ht']
    exact hs j
  rw [spliceWord_of_notMem _ _ _ (mt hmem.mp hj),ite_eq_right (show ¬ j.castSucc < i from hj),
    ite_eq_right (show ¬ j.succ < i by omega)]
  exact ht j

/-- Choose one path for a representative of each feasible state.
Splicing proves these paths use distinct vertices at the cut. -/
theorem lower_bound (h : T.Presents e C) (i : Fin (n+1)) :
    Nonempty (CodeState C (beforeCut e i) ↪ T.State i) := by
  choose x hx using codeState_surjective C (beforeCut e i)
  choose s hs using fun a ↦ (h _).mpr (x a).property
  refine ⟨⟨fun a ↦ s a i,fun a b hab ↦ ?_⟩⟩
  have hw := (h _).mp (T.splice e (hs a) (hs b) i hab)
  exact (hx a).symm.trans (((codeState_eq_iff C _ (x a) (x b)).mpr hw).trans (hx b))

/-- Keep exactly the local transitions witnessed by a codeword. -/
def canonical : CodeTrellis k n where
  State i := CodeState C (beforeCut e i)
  Edge j a b d := ∃ x : C, codeState C (beforeCut e j.castSucc) x = a ∧
    x.val (e j) = b ∧ codeState C (beforeCut e j.succ) x = d

theorem word_path (x : C) :
    (canonical e C).Path e x.val (fun i ↦ codeState C (beforeCut e i) x) :=
  fun _ ↦ ⟨x,rfl,rfl,rfl⟩

/-- At each vertex, a path prefix can be completed by any valid suffix
through that vertex. -/
theorem complete_prefix {x : E → k} {s : ∀ i, (canonical e C).State i}
    (h : (canonical e C).Path e x s) (i : Fin (n+1)) (y : C)
    (hy : codeState C (beforeCut e i) y = s i) :
    spliceWord (beforeCut e i) x y.val ∈ C := by
  induction i using Fin.induction generalizing y with
  | zero =>
    have he : spliceWord (beforeCut e 0) x y.val = y.val :=
      funext fun _ ↦ spliceWord_of_notMem _ _ _ (by simp [beforeCut])
    rw [he]
    exact y.property
  | succ j ih =>
    obtain ⟨z,hz,hx,ht⟩ := h j
    let w : C := ⟨_,ih z hz⟩
    have he : codeState C (beforeCut e j.succ) w = codeState C (beforeCut e j.succ) z := by
      rw [codeState_eq_iff]
      have hw : spliceWord (beforeCut e j.succ) w.val z.val = w.val := by
        funext a
        by_cases ha : a ∈ beforeCut e j.succ
        · exact spliceWord_of_mem _ _ _ ha
        rw [spliceWord_of_notMem _ _ _ ha]
        apply Eq.symm
        apply spliceWord_of_notMem
        exact fun h' ↦ ha (Nat.lt_succ_of_lt h')
      rw [hw]
      exact w.property
    have hw := (codeState_eq_iff C _ w y).mp (he.trans (ht.trans hy.symm))
    suffices spliceWord (beforeCut e j.succ) x y.val =
        spliceWord (beforeCut e j.succ) w.val y.val by rwa [this]
    funext a
    by_cases ha : a ∈ beforeCut e j.succ
    · rw [spliceWord_of_mem _ _ _ ha,spliceWord_of_mem _ _ _ ha]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hb|hb
      · exact (spliceWord_of_mem (beforeCut e j.castSucc) x z.val hb).symm
      have he' : a = e j := e.symm_apply_eq.mp (Fin.ext hb)
      subst a
      exact hx.symm.trans (spliceWord_of_notMem (beforeCut e j.castSucc) x z.val
        (by simp [beforeCut])).symm
    rw [spliceWord_of_notMem _ _ _ ha,spliceWord_of_notMem _ _ _ ha]

theorem canonical_presents : (canonical e C).Presents e C := by
  intro x
  refine ⟨?_,fun hx ↦ ⟨_,word_path e C ⟨x,hx⟩⟩⟩
  rintro ⟨s,hs⟩
  obtain ⟨y,hy⟩ := codeState_surjective C (beforeCut e (Fin.last n)) (s _)
  have h := complete_prefix e C hs _ y hy
  have he : spliceWord (beforeCut e (Fin.last n)) x y.val = x :=
    funext fun a ↦ spliceWord_of_mem _ _ _ (e.symm a).isLt
  rwa [he] at h

theorem deterministic (j : Fin n) {p : (canonical e C).State j.castSucc} {a : k}
    {q r : (canonical e C).State j.succ}
    (hq : (canonical e C).Edge j p a q) (hr : (canonical e C).Edge j p a r) :
    q = r := by
  obtain ⟨x,rfl,rfl,rfl⟩ := hq
  obtain ⟨y,hp,ha,rfl⟩ := hr
  apply (codeState_eq_iff C _ x y).mpr
  have he : spliceWord (beforeCut e j.succ) x.val y.val =
      spliceWord (beforeCut e j.castSucc) x.val y.val := by
    funext b
    by_cases hb : b ∈ beforeCut e j.castSucc
    · rw [spliceWord_of_mem _ _ _ hb,spliceWord_of_mem _ _ _ (show b ∈ beforeCut e j.succ from
        Nat.lt_succ_of_lt hb)]
    rw [spliceWord_of_notMem _ _ _ hb]
    by_cases h : b ∈ beforeCut e j.succ
    · rw [spliceWord_of_mem _ _ _ h]
      have he : b = e j := e.symm_apply_eq.mp (Fin.ext
        (le_antisymm (Nat.le_of_lt_succ h) (le_of_not_gt hb)))
      exact he.symm ▸ ha.symm
    exact spliceWord_of_notMem _ _ _ h
  rw [he]
  exact (codeState_eq_iff C _ x y).mp hp.symm

theorem endpoints (i : Fin (n+1)) (h : i = 0 ∨ i = Fin.last n) :
    Subsingleton ((canonical e C).State i) := by
  constructor
  intro a b
  obtain ⟨x,rfl⟩ := codeState_surjective C (beforeCut e i) a
  obtain ⟨y,rfl⟩ := codeState_surjective C (beforeCut e i) b
  apply (codeState_eq_iff C _ x y).mpr
  rcases h with rfl|rfl
  · have he : spliceWord (beforeCut e 0) x.val y.val = y.val :=
      funext fun _ ↦ spliceWord_of_notMem _ _ _ (by simp [beforeCut])
    exact he.symm ▸ y.property
  have he : spliceWord (beforeCut e (Fin.last n)) x.val y.val = x.val :=
    funext fun a ↦ spliceWord_of_mem _ _ _ (e.symm a).isLt
  exact he.symm ▸ x.property

end CodeTrellis
end Applications.Matroid.FieldPlucker
