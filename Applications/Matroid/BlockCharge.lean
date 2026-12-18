import Applications.Matroid.TrellisBlocks

/-! # Boundary and internal charges of a trellis block -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.TrellisOrder
open SubsetOrder ColumnReduction CutBlocks
variable {E B k : Type*} [Field k]

/-- Apply one cut charge with multiplicity, including the zero-copy case. -/
def many (o : Objective) (n d t : ℕ) : ℕ :=
  match o with
  | .peak => if n = 0 then t else max d t
  | .tests => n * (2 * 2 ^ d) + t
  | .penalized w p => n * (2 * 2 ^ d + if d ≤ w then 0 else p) + t

theorem many_zero (o : Objective) (d t : ℕ) : many o 0 d t = t := by
  cases o <;> simp [many]

theorem many_succ (o : Objective) (n d t : ℕ) :
    many o (n+1) d t = charge o d (many o n d t) := by
  cases o with
  | peak => cases n <;> simp [many,charge]
  | tests | penalized => unfold many charge; dsimp only; rw [Nat.succ_mul]; omega

variable (parts : B → List E) (o : Objective) (dim : List E → ℕ)

/-- The shared boundary cut is charged once per nonempty subset. -/
def boundary (bs : List B) (t : ℕ) := charge o (dim (bs.flatMap parts)) t

/-- Skip the extra rank query for singletons. -/
def internal (b : B) (bs : List B) (t : ℕ) :=
  match (parts b).tail with
  | [] => t
  | x :: xs => many o (xs.length+1) (dim (x :: (xs ++ bs.flatMap parts))) t

def blockStep : List B → ℕ → ℕ
  | [], t => t
  | b :: bs, t => boundary parts o dim (b :: bs) (internal parts o dim b bs t)

theorem charges (h : ∀ {xs ys}, List.Perm xs ys → dim xs = dim ys) :
    Charges (boundary parts o dim) (internal parts o dim) (blockStep parts o dim) where
  common := by
    constructor
    · intro xs ys hp t
      unfold boundary
      rw [h (hp.flatMap_right parts)]
    intro xs a b hab
    cases o <;> simp only [boundary,charge] <;> omega
  each b := by
    constructor
    · intro xs ys hp t
      unfold internal
      split
      · rfl
      next x zs _ => rw [h (((hp.flatMap_right parts).append_left zs).cons x)]
    intro xs a c hac
    unfold internal
    split
    · exact hac
    cases o <;> simp [many] <;> omega
  combine _ _ _ := rfl

structure Fibres (tag : E → B) : Prop where
  nonempty : ∀ b, parts b ≠ []
  nodup : ∀ b, (parts b).Nodup
  mem : ∀ b e, e ∈ parts b ↔ tag e = b

variable {parts} {tag : E → B} (C : Submodule k (E → k))

private theorem copies (hs : Split tag (stateDim C)) (x : E) (xs z : List E)
    (hx : x ∉ xs ++ z) (he : ∀ e ∈ xs, tag e = tag x) :
    price C o (xs ++ z) =
      many o xs.length (dimension C (xs ++ z)) (price C o z) := by
  induction xs with
  | nil => simp [many_zero]
  | cons a xs ih =>
    have hn : x ∉ xs ++ z := fun h => hx (List.mem_cons_of_mem _ h)
    rw [List.cons_append,price_cons,List.length_cons,many_succ,
      ih hn (fun e h => he e (List.mem_cons_of_mem _ h))]
    cases xs with
    | nil => simp [many_zero]
    | cons b xs =>
      have ha := he a (by simp)
      have hb := he b (by simp)
      have hdim : dimension C (b :: xs ++ z) = dimension C (a :: (b :: xs ++ z)) := by
        have same (e) (h : tag e ≠ tag x) : e ≠ a := fun he => h (he ▸ ha)
        apply le_antisymm
        · apply hs (tag x) _ _ ⟨a,by simp,ha⟩ ⟨x,hx,rfl⟩
          intro e h
          simp [same e h]
        apply hs (tag x) _ _ ⟨b,by simp,hb⟩ ⟨x,hn,rfl⟩
        intro e h
        simp [same e h]
      rw [hdim]

theorem block_score (hs : Split tag (stateDim C)) (hf : Fibres parts tag)
    (bs : List B) (hn : bs.Nodup) :
    score (blockStep parts o (dimension C)) bs = price C o (bs.flatMap parts) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hb,hd⟩ := List.nodup_cons.mp hn
    rw [score,blockStep,ih hd,List.flatMap_cons]
    unfold boundary internal
    rw [List.flatMap_cons]
    cases hp : parts b with
    | nil => exact False.elim (hf.nonempty b hp)
    | cons x xs =>
      have hx := (hf.mem b x).mp (by simp [hp])
      have hz : x ∉ xs ++ bs.flatMap parts := by
        rw [List.mem_append]
        refine not_or.mpr ⟨(List.nodup_cons.mp (hp ▸ hf.nodup b : (x :: xs).Nodup)).1,?_⟩
        intro h
        obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp h
        exact hb ((hx.symm.trans ((hf.mem c x).mp he)).symm ▸ hc)
      have he (e) (h : e ∈ xs) : tag e = tag x :=
        ((hf.mem b e).mp (by simp [hp,h])).trans hx.symm
      rw [List.cons_append,price_cons,copies o C hs x xs _ hz he]
      cases xs <;> simp [many_zero]

end Applications.Matroid.TrellisOrder
