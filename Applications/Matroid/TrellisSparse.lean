import Applications.Matroid.TrellisBlocksSparse

/-! # Assembling sparse blocks on the two planes and lifted axes -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder.Cloud.Sparse
open FieldPlucker SyndromeDecoder Module Submodule Planes
open scoped Classical

variable {r s d m : ℕ}

def planes (r : ℕ) : Finset (Space (r+r)) := {base r (A r),base r (B r)}
def lifts (r : ℕ) : Finset (Space (r+r)) :=
  insert (through r (last r)) (Finset.univ.image fun i => through r (axis r i))

def coreSize (r d : ℕ) := 2 * (d * length (r+r))
def size (r d m : ℕ) := coreSize r d + (r+1) * (m * length (r+r))

structure Design (r d m : ℕ) (S : Finset (Vec (r+r))) : Prop where
  clean : Clean S d
  count : S.card ≤ size r d m
  core : ∀ W ∈ planes r, Hits S W d
  axes : ∀ W ∈ lifts r, Hits S W m
  small : ∃ R : Finset (Vec (r+r)), R.card ≤ coreSize r d ∧
    (∀ x ∈ R, ∃ W ∈ planes r, x ∈ W) ∧ ∀ x ∈ S, x ∈ R ∨ ∃ W ∈ lifts r, x ∈ W

theorem design (hr : 0 < r) (hd : 1 ≤ d)
    (h : 8 * (size r d m + 1)^d ≤ 2^r) :
    ∃ S, Design r d m S := by
  have hp : ∀ W ∈ planes r, Room W (size r d m) d := by
    intro W hw
    simp only [planes,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl <;> simpa [Room,rank_base,rank_A,rank_B] using h
  have hl : ∀ W ∈ lifts r, Room W (size r d m) d := by
    intro W hw
    apply le_trans h
    apply Nat.pow_le_pow_right (by decide)
    rcases Finset.mem_insert.mp hw with rfl|hw
    · rw [rank_through _ (last_ne hr)]; omega
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    rw [rank_through _ (axis_ne i)]; omega
  have hc : (∅ : Finset (Vec (r+r))).card + (planes r).card * (d * length (r+r)) ≤ coreSize r d := by
    rw [Finset.card_empty,zero_add]
    apply Nat.mul_le_mul_right
    exact (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨R,_,hb,hR,he,hf⟩ := assemble (planes r) hp hd
    (show Clean ∅ d from fun T ht hn => False.elim (by obtain ⟨x,hx⟩ := hn; exact Finset.notMem_empty x (ht hx)))
    (hc.trans (Nat.le_add_right _ _))
  have ha : (lifts r).card ≤ r+1 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans (by simp)))
  have hu := Nat.add_le_add (hb.trans hc) (Nat.mul_le_mul_right (m * length (r+r)) ha)
  obtain ⟨S,a,b,c,e,f⟩ := assemble (lifts r) hl hd hR hu
  exact ⟨S,c,b.trans hu,fun W hw => (hf W hw).mono a le_rfl,f,R,hb.trans hc,
    fun x hx => (he x hx).resolve_left (Finset.notMem_empty _),e⟩

variable {S : Finset (Vec (r+r))}

theorem Design.covered (h : Design r d m S) (hm : d ≤ m) : Covered S d := by
  obtain ⟨R,_,hc,hl⟩ := h.small
  intro x
  rcases hl _ x.property with hx|⟨W,hw,hx⟩
  · obtain ⟨W,hw,hx⟩ := hc _ hx
    exact ⟨W,hx,h.core W hw⟩
  exact ⟨W,hx,(h.axes W hw).mono (by rfl) hm⟩

theorem Design.localCover (h : Design r d m S) (hd : 0 < d) (hm : 0 < m) :
    LocalCover r r (col S) where
  a := (h.core _ (by simp [planes])).forces hd
  b := (h.core _ (by simp [planes])).forces hd
  axes i := (h.axes _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
    (Finset.mem_univ i)))).forces hm
  endAxis := (h.axes _ (Finset.mem_insert_self _ _)).forces hm

theorem Design.spread (h : Design r d m S) (hr : 0 < r) :
    Spread (col S) (hull r (A r)) (hull r (B r)) m := by
  intro U hu
  obtain ⟨i,hi⟩ := not_forall.mp (fun ha => hu (generated hr ha))
  have hb : ¬ through r (axis r i) ≤ hull r (B r) := by
    intro he
    have hx := he (section_mem _ _)
    change proj r r (sectionMap r r (axis r i)) ∈ B r at hx
    rw [project] at hx
    exact axis_out _ i hx
  exact (h.axes _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
    (Finset.mem_univ i)))).embed hb hi

theorem Design.narrow (h : Design r d m S) :
    ∃ p : S ≃ Fin (Fintype.card S),
      price (dependencySpace (col S)) .peak (List.ofFn p.symm) ≤ r+r := by
  apply two_ends_peak _ (U := hull r (A r)) (W := hull r (B r))
  · rw [rank_hull,rank_A]
  · rw [rank_hull,rank_B]
  obtain ⟨R,_,hc,hl⟩ := h.small
  intro x
  rcases hl _ x.property with hx|⟨W,hw,hx⟩
  · obtain ⟨W,hw,hx⟩ := hc _ hx
    simp only [planes,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact Or.inl (base_le _ _ hx)
    exact Or.inr (base_le _ _ hx)
  rcases Finset.mem_insert.mp hw with rfl|hw
  · exact Or.inr (through_le _ (last_in r) hx)
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
  exact Or.inl (through_le _ (axis_mem r i) hx)

def wideCost (s d m : ℕ) :=
  let r := s+s
  size r d m * (2 * 2^(s+1+r)) + coreSize r d * (2 * 2^(r+r+1))

theorem Design.wide {T : Finset (Vec (s+s+(s+s)))} (h : Design (s+s) d m T) (hs : 0 < s) :
    ∃ p : T ≃ Fin (Fintype.card T), work (col T) p ≤ wideCost s d m := by
  let r := s+s
  obtain ⟨R,hR,_,hl⟩ := h.small
  let M := {x : T | x.val ∈ R}
  have hc : M.ncard ≤ coreSize r d := by
    have he := Set.ncard_le_ncard_of_injOn (col T) (s := M) (t := (R : Set (Vec (r+r))))
      (fun _ h => h) Subtype.val_injective.injOn
    rw [Set.ncard_coe_finset] at he
    exact he.trans hR
  have hf : finrank Bit (hull r (front s)) ≤ s+1+r := by
    rw [rank_hull]
    exact Nat.add_le_add_right (rank_front s hs) _
  have hb : finrank Bit (hull r (back s)) ≤ s+1+r := by
    rw [rank_hull]
    have := rank_back s
    omega
  obtain ⟨p,hp⟩ := two_ends_work (col T) hf hb M (by
    intro x
    rcases hl _ x.property with hx|⟨W,hw,hx⟩
    · exact Or.inr (Or.inr hx)
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact Or.inl (place_last s r hx)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    rcases place_axis s r i with ha|ha
    · exact Or.inl (ha hx)
    exact Or.inr (Or.inl (ha hx)))
  have ht : Fintype.card T ≤ size (s+s) d m := (Fintype.card_coe T).trans_le h.count
  exact ⟨p,hp.trans (Nat.add_le_add (Nat.mul_le_mul_right _ ht) (Nat.mul_le_mul_right _ hc))⟩

end Applications.Matroid.TrellisOrder.Cloud.Sparse
