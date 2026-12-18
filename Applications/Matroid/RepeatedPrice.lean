import Applications.Matroid.RepeatedColumns

/-! # Pricing an order using only representatives and multiplicities -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.TrellisOrder
open FieldPlucker ColumnReduction SubsetOrder
variable {E B k : Type*} [Field k] [DecidableEq k] [DecidableEq B] {r : ℕ}
  (v : B → Fin r → k) (all : List B)

/-- Rank of all representatives outside the given list. -/
def otherRank (bs : List B) := (orderedBasis v (all.filter (· ∉ bs))).length

def repeatedPrice (copies : B → ℕ) (o : Objective) : List B → ℕ
  | [] => 0
  | b :: bs =>
    let a := (orderedBasis v (b :: bs)).length
    let total := (orderedBasis v all).length
    let boundaryDim := a + otherRank v all (b :: bs) - total
    let internalDim := a + otherRank v all bs - total
    charge o boundaryDim (many o (copies b - 1) internalDim (repeatedPrice copies o bs))

variable [Fintype E] {parts : B → List E} {tag : E → B}
  (hf : Fibres parts tag) (ha : ∀ b, b ∈ all)
include hf ha

theorem repeated_price (o : Objective) (bs : List B) (hn : bs.Nodup) :
    price (dependencySpace (v ∘ tag)) o (bs.flatMap parts) =
      repeatedPrice v all (fun b => (parts b).length) o bs := by
  have h := mixed_of_columns (tag := tag) (v ∘ tag) (fun _ _ he => congrArg v he)
  have hc (as : List B) : (labels as)ᶜ = labels (all.filter (· ∉ as)) := by
    ext; simp [ha]
  rw [← block_score o _ (split _ _ h) hf bs hn]
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hb,hd⟩ := List.nodup_cons.mp hn
    rw [score,blockStep,ih hd,repeatedPrice,boundary]
    rw [repeated_dimension v all hf.onto ha _ _ _ (hf.image_blocks _) ((hf.image_compl _).trans (hc _))]
    unfold internal otherRank
    cases hp : parts b with
    | nil => exact False.elim (hf.nonempty b hp)
    | cons x xs =>
      cases xs with
      | nil => simp [many_zero]
      | cons y ys =>
        obtain ⟨hl,hr⟩ := hf.images_inside hb hp
        have he := repeated_dimension v all hf.onto ha _ _ _ hl (hr.trans (hc _))
        simp only [List.tail_cons,List.length_cons,Nat.add_sub_cancel,he]

end Applications.Matroid.TrellisOrder
