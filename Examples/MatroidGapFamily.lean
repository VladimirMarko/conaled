import Examples.MatroidGapLines

/-! # From six classes to arbitrarily many labelled coordinates -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidTrellisGap
open Applications.Matroid TrellisOrder FieldPlucker SyndromeDecoder SubsetOrder

variable (t : ℕ)

abbrev Label := Σ b : Class, Fin (copies t b)
def tag (x : Label t) := x.1
def parts (b : Class) : List (Label t) := (List.finRange (copies t b)).map (Sigma.mk b)
def columns : Label t → Fin 3 → Bit := check ∘ tag t
abbrev code := dependencySpace (columns t)
noncomputable abbrev index := Fintype.equivFin (Label t)

theorem fibres : Fibres (parts t) (tag t) where
  nonempty b := by
    have h : 0 < copies t b := by unfold copies; split_ifs <;> omega
    have hm : (⟨b,⟨0,h⟩⟩ : Label t) ∈ parts t b :=
      List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩
    exact List.ne_nil_of_mem hm
  nodup b := (List.nodup_finRange _).map (by intro x y he; simpa using he)
  mem b := by
    rintro ⟨c,i⟩
    change _ ↔ c = b
    constructor
    · intro h
      obtain ⟨_,_,he⟩ := List.mem_map.mp h
      exact (congrArg Sigma.fst he).symm
    rintro rfl
    exact List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩

theorem mixed : Mixed (code t) (tag t) :=
  mixed_of_columns _ (fun _ _ h => congrArg check h)

def expand (bs : List Class) := bs.flatMap (parts t)

theorem price_expand (o : Objective) {bs : List Class} (h : bs.Perm all) :
    price (code t) o (expand t bs) = repeatedPrice check all (copies t) o bs := by
  have hd := h.nodup_iff.mpr (List.nodup_finRange 6)
  have he := repeated_price check all (fibres t) (fun _ => List.mem_finRange _) o bs hd
  simp only [parts,List.length_map,List.length_finRange] at he
  exact he

theorem realized {bs : List Class} (h : bs.Perm all) :
    ∃ e : Fin (Fintype.card (Label t)) ≃ Label t, List.ofFn e = expand t bs := by
  have hd := (fibres t).distinct (h.nodup_iff.mpr (List.nodup_finRange 6))
  have hc (x) : x ∈ expand t bs :=
    ((fibres t).mem_blocks _ _).mpr (h.mem_iff.mpr (List.mem_finRange _))
  have hp : (expand t bs).Perm (members (index t) (2 ^ Fintype.card (Label t) - 1)) := by
    apply (List.perm_ext_iff_of_nodup hd (nodup _ _)).mpr
    exact fun x => iff_of_true (hc x) (mem_full _ x)
  have hl := hp.length_eq.trans (((optimal (index t) (columns t) .peak).perm.length_eq).symm.trans
    (length_order _ _ _))
  exact ⟨enumerate _ hl hd hc,ofFn_enumerate _ hl hd hc⟩

theorem lower (xs : List (Label t)) (hd : xs.Nodup) (hc : ∀ x, x ∈ xs) :
    2 ≤ price (code t) .peak xs ∧
    min (66 + 12*t) (74 + 8*t) ≤ price (code t) .tests xs ∧
    (price (code t) .peak xs ≤ 2 → 66 + 12*t ≤ price (code t) .tests xs) := by
  obtain ⟨bs,hb,hm,_,hle⟩ :=
    group_le _ _ (mixed t) (parts t) (fibres t).nodup (fibres t).mem xs hd hc
  have h : bs.Perm all := by
    apply (List.perm_ext_iff_of_nodup hb (List.nodup_finRange 6)).mpr
    exact fun b => iff_of_true ((hm b).mpr ((fibres t).onto b)) (List.mem_finRange _)
  have hw := hle .peak
  have ht := hle .tests
  rw [← expand,price_expand t _ h,widths] at hw
  rw [← expand,price_expand t _ h,tests_line] at ht
  obtain ⟨hw',ht',hc'⟩ := envelope t h
  exact ⟨hw'.trans hw,ht'.trans ht,fun he => (hc' (hw.trans he)).trans ht⟩

end Examples.MatroidTrellisGap
