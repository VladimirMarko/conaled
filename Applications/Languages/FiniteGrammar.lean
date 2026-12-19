import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Infix

/-! A finite ordered grammar retains multiplicity. Compare the caller's
answers on all possible suffixes before numbering residual states.
Only observed results need decidable equality. -/
namespace FiniteGrammar

abbrev Word := List Bool
variable {A O K : Type}

abbrev Grammar (A : Type) := List (Word × A)

def strip (u : Word) (p : Word × A) : Option (Word × A) :=
  if u <+: p.1 then some (p.1.drop u.length,p.2) else none

def after (g : Grammar A) (u : Word) := g.filterMap (strip u)

theorem after_append (g : Grammar A) (u v : Word) :
    after (after g u) v = after g (u ++ v) := by
  unfold after
  rw [List.filterMap_filterMap]
  congr 1
  funext ⟨w,a⟩
  by_cases h : u <+: w
  · obtain ⟨w,rfl⟩ := h
    simp [strip,List.prefix_append]
  · have hn : ¬ u ++ v <+: w := fun e => h ((List.prefix_append _ _).trans e)
    simp [strip,h,hn]

def pool (g : Grammar A) :=
  (g.flatMap fun (p : Word × A) => p.1.inits).map (after g) ++ [[]]

theorem member (g : Grammar A) (u : Word) : after g u ∈ pool g := by
  by_cases h : after g u = []
  · simp [pool,h]
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨q,hq,e⟩ := List.mem_filterMap.mp hp
  have hu : u <+: q.1 := by
    by_contra hn
    simp [strip,hn] at e
  exact List.mem_append_left _ (List.mem_map.mpr
    ⟨u,List.mem_flatMap.mpr ⟨q,hq,(List.mem_inits _ _).mpr hu⟩,rfl⟩)

def answers (g : Grammar A) (u : Word) := g.filterMap fun p =>
  if p.1 = u then some p.2 else none

theorem residual_answers (g : Grammar A) (u v : Word) :
    answers (after g u) v = answers g (u ++ v) := by
  unfold answers after
  rw [List.filterMap_filterMap]
  congr 1
  funext ⟨w,a⟩
  by_cases h : u <+: w
  · obtain ⟨w,rfl⟩ := h
    simp [strip,List.prefix_append]
  · have hn : w ≠ u ++ v := by rintro rfl; exact h (List.prefix_append _ _)
    simp [strip,h,hn]

theorem dead (g : Grammar A) : ∃ u, after g u = [] := by
  suffices ∃ n, ∀ w : Word, n ≤ w.length → after g w = [] by
    obtain ⟨n,h⟩ := this
    exact ⟨List.replicate n false,h _ (by simp)⟩
  induction g with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons p g ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n + p.1.length + 1,fun w hw => ?_⟩
    have hn : ¬ w <+: p.1 := fun e => by have := e.length_le; omega
    have ht := h w (by omega)
    unfold after at *
    simp [strip,hn] at ht ⊢
    exact ht


theorem pool_iff (g : Grammar A) (r : Grammar A) :
    r ∈ pool g ↔ ∃ u, after g u = r := by
  constructor
  · rw [pool,List.mem_append,List.mem_singleton]
    rintro (h|rfl)
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
      exact ⟨w,rfl⟩
    · exact dead g
  · rintro ⟨w,rfl⟩
    exact member g w

/-- One finite test suite per grammar, independent of the view. -/
def suite (g : Grammar A) := (g.flatMap fun (p : Word × A) => p.1.tails).dedup

def profile (g : Grammar A) (observe : List A → O) (u : Word) :=
  (suite g).map fun v => observe (answers g (u ++ v))

theorem outside (g : Grammar A) (u v : Word) (h : v ∉ suite g) :
    answers g (u ++ v) = [] := by
  by_contra hn
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨⟨w,b⟩,hp,e⟩ := List.mem_filterMap.mp ha
  have he : w = u ++ v := by
    by_contra ne
    simp [ne] at e
  subst w
  apply h
  rw [suite,List.mem_dedup]
  exact List.mem_flatMap.mpr ⟨_,hp,(List.mem_tails _ _).mpr (List.suffix_append _ _)⟩

theorem profile_iff (g : Grammar A) (observe : List A → O) (u w : Word) :
    profile g observe u = profile g observe w ↔
      ∀ v, observe (answers g (u ++ v)) = observe (answers g (w ++ v)) := by
  unfold profile
  rw [List.map_inj_left]
  constructor
  · intro e v
    by_cases hv : v ∈ suite g
    · exact e v hv
    rw [outside _ _ _ hv,outside _ _ _ hv]
  · exact fun h v _ => h v

theorem stable (g : Grammar A) (observe : List A → O) (u w : Word)
    (h : profile g observe u = profile g observe w) (x : Bool) :
    profile g observe (u ++ [x]) = profile g observe (w ++ [x]) := by
  rw [profile_iff] at *
  intro v
  simp only [List.append_assoc,h]

def signature (g : Grammar A) (view : List A → O) (r : Grammar A) :=
  (suite g).map fun v => view (answers r v)

theorem sig_after (g : Grammar A) (view : List A → O) (u : Word) :
    signature g view (after g u) = profile g view u := by
  simp [signature,profile,residual_answers]

variable [DecidableEq O]
def classes (g : Grammar A) (view : List A → O) :=
  ((pool g).map (signature g view)).dedup

def code (g : Grammar A) (view : List A → O) (u : Word) :=
  (classes g view).idxOf (profile g view u)

/-- Choose the first matching residual. The default only covers invalid codes. -/
def rep (g : Grammar A) (view : List A → O) (n : Nat) :=
  ((pool g).find? fun r => decide (some (signature g view r) = (classes g view)[n]?)).getD []

theorem realizes (g : Grammar A) (view : List A → O) (l : List O) :
    l ∈ classes g view ↔ ∃ u, profile g view u = l := by
  rw [classes,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨w,rfl⟩ := (pool_iff _ _).mp hr
    exact ⟨w,(sig_after _ _ _).symm⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_,member g u,sig_after _ _ _⟩

theorem representative (g : Grammar A) (view : List A → O) (u : Word) :
    ∃ w, rep g view (code g view u) = after g w ∧
      profile g view w = profile g view u := by
  have hu := (realizes g view _).mpr ⟨u,rfl⟩
  simp only [rep,code,List.getElem?_idxOf hu,Option.some.injEq]
  generalize he : List.find? _ _ = result
  cases result with
  | none =>
    have bad := List.find?_eq_none.mp he _ (member g u)
    simp [sig_after] at bad
  | some r =>
    have hr := List.mem_of_find?_eq_some he
    have hs := List.find?_some he
    simp only [decide_eq_true_eq] at hs
    obtain ⟨w,rfl⟩ := (pool_iff _ _).mp hr
    exact ⟨w,rfl,(sig_after _ _ _).symm.trans hs⟩

def delta (g : Grammar A) (view : List A → O) (n : Nat) (x : Bool) :=
  (classes g view).idxOf (signature g view (after (rep g view n) [x]))

def out (g : Grammar A) (view : List A → O) (n : Nat) :=
  view (answers (rep g view n) [])

theorem commute (g : Grammar A) (view : List A → O) (u : Word) (x : Bool) :
    delta g view (code g view u) x = code g view (u ++ [x]) := by
  obtain ⟨w,h,e⟩ := representative g view u
  rw [delta,h,after_append,sig_after,stable _ _ _ _ e]
  rfl

theorem observe (g : Grammar A) (view : List A → O) (u : Word) :
    out g view (code g view u) = view (answers g u) := by
  obtain ⟨w,h,e⟩ := representative g view u
  rw [out,h,residual_answers]
  simpa using (profile_iff _ _ _ _).mp e []

theorem cover (g : Grammar A) (view : List A → O) (u : Word) :
    code g view u ∈ List.range (classes g view).length :=
  List.mem_range.mpr (List.idxOf_lt_length_of_mem ((realizes _ _ _).mpr ⟨u,rfl⟩))

theorem code_iff (g : Grammar A) (view : List A → O) (u v : Word) :
    code g view u = code g view v ↔
      ∀ w, view (answers g (u ++ w)) = view (answers g (v ++ w)) := by
  rw [← profile_iff]
  constructor
  · intro e
    have h := congrArg (fun n => (classes g view)[n]?) e
    simp only [code,List.getElem?_idxOf ((realizes g view _).mpr ⟨u,rfl⟩),
      List.getElem?_idxOf ((realizes g view _).mpr ⟨v,rfl⟩),Option.some.injEq] at h
    exact h
  · exact congrArg (classes g view).idxOf

/-- Any saved summary supporting every suffix needs at least this many values. -/
theorem minimal (g : Grammar A) (view : List A → O)
    (ks : List K) (save : Word → K) (read : K → Word → O)
    (cover : ∀ u, save u ∈ ks)
    (ok : ∀ u v, read (save u) v = view (answers g (u ++ v))) :
    (classes g view).length ≤ ks.length := by
  let signatureOf := fun k => (suite g).map (read k)
  suffices classes g view ⊆ ks.map signatureOf by
    simpa [classes] using (List.nodup_dedup _).length_le_of_subset this
  intro l hl
  obtain ⟨u,rfl⟩ := (realizes g view l).mp hl
  exact List.mem_map.mpr ⟨_,cover u,List.map_congr_left fun v _ => ok u v⟩

variable {P : Type} [DecidableEq P]

/-- Translate a saved code without the input word. A stronger view may
separate two representatives. In that case no total migration is correct. -/
def recode (g : Grammar A) (old : List A → O) (newView : List A → P) (n : Nat) :=
  (classes g newView).idxOf (signature g newView (rep g old n))

theorem recode_iff (g : Grammar A) (old : List A → O) (newView : List A → P) :
    (∀ u, recode g old newView (code g old u) = code g newView u) ↔
      ∀ u v, code g old u = code g old v → code g newView u = code g newView v := by
  constructor
  · intro h u v e
    rw [← h,← h,e]
  · intro h u
    obtain ⟨w,hr,he⟩ := representative g old u
    rw [recode,hr,sig_after]
    exact h w u (congrArg (classes g old).idxOf he)

theorem weaken (g : Grammar A) (view : List A → O) (f : O → P) (u : Word) :
    recode g view (f ∘ view) (code g view u) = code g (f ∘ view) u := by
  apply (recode_iff _ _ _).mpr _ u
  intro a b h
  rw [code_iff] at h ⊢
  exact fun w => congrArg f (h w)

end FiniteGrammar
