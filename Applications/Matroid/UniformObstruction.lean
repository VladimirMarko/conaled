import Applications.Matroid.CountingTract
import Applications.Matroid.UniformCoordinates

/-! # Sharp failure of higher relations on a uniform support -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.CountingTract
open Set PluckerCoordinates
variable {m n r : ℕ} [Fact (2 ≤ m)] {E : Type*}

theorem bounded {p : PluckerCoordinates (Carrier m) E r} (hp : p.FullSupport) :
    p.Bounded m := by
  cases r with
  | zero => trivial
  | succ n =>
    apply (p.bounded_iff_injective m).mpr
    intro x y hx hy hlo hhi
    rw [NullFamily,null_iff,hp.term_count hx hy]
    exact ⟨by omega,hhi⟩

theorem weak {p : PluckerCoordinates (Carrier m) E r} (hm : 3 ≤ m) (hp : p.FullSupport) :
    p.Weak :=
  ⟨hp.exchange,(bounded hp).threeTerm hm⟩

/-- Any injective pair exceeding the tract bound witnesses failure, even
though the support itself has exchange. -/
theorem failure {p : PluckerCoordinates (Carrier m) E (n+1)} (hp : p.FullSupport)
    {x : Fin (n+2) → E} {y : Fin n → E} (hx : Function.Injective x)
    (hy : Function.Injective y) (h : m < (range x \ range y).ncard) :
    ¬ NullFamily (p.relationTerms x y) := by
  rw [NullFamily,null_iff,hp.term_count hx hy]
  exact fun hn ↦ h.not_ge hn.2

/-- Split the labels into the long and short tuples of the failed relation. -/
abbrev Labels (n : ℕ) := Fin (n+2) ⊕ Fin n

theorem card_labels (n : ℕ) : Nat.card (Labels n) = 2*(n+1) := by
  simp [Labels,Nat.card_eq_fintype_card]
  omega

theorem index_size (n : ℕ) :
    (range (Sum.inl : Fin (n+2) → Labels n) \ range Sum.inr).ncard = n+2 := by
  have he : range (Sum.inl : Fin (n+2) → Labels n) \ range Sum.inr = range Sum.inl := by
    ext z
    cases z <;> simp
  rw [he,ncard_range_of_injective Sum.inl_injective,Nat.card_fin]

variable [Fact (2 ≤ n+1)]

def obstruction (n : ℕ) [Fact (2 ≤ n+1)] :
    PluckerCoordinates (Carrier (n+1)) (Labels n) (n+1) :=
  uniformOn _ epsilon_eq_one ⟨fun i ↦ Sum.inl i.castSucc,
    Sum.inl_injective.comp (Fin.castSucc_injective _)⟩

theorem full : (obstruction n).FullSupport := uniformOn_full _ _

theorem missing_relation :
    ¬ NullFamily ((obstruction n).relationTerms Sum.inl Sum.inr) := by
  apply failure full Sum.inl_injective Sum.inr_injective
  rw [index_size]
  omega

theorem not_strong : ¬ (obstruction n).Strong :=
  fun h ↦ missing_relation (h Sum.inl Sum.inr)

theorem not_next_bound : ¬ (obstruction n).Bounded (n+2) :=
  fun h ↦ not_strong ((obstruction n).bounded_rank_succ_iff.mp h)

/-- The support map retains the bases but admits the formerly excluded sum. -/
theorem support_strong (hn : 3 ≤ n+1) :
    ((obstruction n).map (Krasner.support _)).Strong :=
  (KrasnerRecovery.weak_iff_strong _).mp ((weak hn full).map _)

end Applications.Matroid.Coefficients.CountingTract
