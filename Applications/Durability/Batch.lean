import Applications.Durability.Publication

/-! Admission from two observations on arbitrary typed offers. The
sender determines expansion. The owner independently supplies the request. -/
namespace Durability.Publication
variable {I K V W : Type} {keys : I → List K} {f : K → V}

theorem rows_iff (xs : List (K × V)) (i : I) :
    xs = produce keys f i ↔
      xs.map Prod.fst = keys i ∧ ∀ p ∈ xs, p.2 = f p.1 := by
  constructor
  · rintro rfl
    simp [produce, List.map_map, Function.comp_def]
  · rintro ⟨hk, hv⟩
    unfold produce
    rw [← hk, List.map_map]
    conv => lhs; rw [← List.map_id xs]
    exact List.map_congr_left fun p hp => Prod.ext rfl (hv p hp)

structure Batch (keys : I → List K) (f : K → V) (W : Type) where
  expand : W → List (K × V)
  metadata : I → W → Bool
  content : W → Bool
  metadata_iff : ∀ i w, metadata i w ↔ (expand w).map Prod.fst = keys i
  content_iff : ∀ w, content w ↔ ∀ p ∈ expand w, p.2 = f p.1

namespace Batch
variable (b : Batch keys f W)

theorem exact_rows (i : I) (w : W) :
    b.expand w = produce keys f i ↔ b.metadata i w ∧ b.content w := by
  rw [rows_iff, b.metadata_iff, b.content_iff]

/-- Preserve metadata error priority, even with an earlier bad value.
Expand only on success and keep the submitted values. -/
def check (q : Record I) (w : W) : Except Refusal (Record (Receipt keys f)) :=
  if hk : b.metadata q.payload w then
    if hv : b.content w then
      .ok ⟨q.session, q.id, q.payload, b.expand w, (b.exact_rows _ _).mpr ⟨hk, hv⟩⟩
    else .error .content
  else .error .metadata

theorem check_eq [DecidableEq K] [DecidableEq V] (q : Record I) (w : W) :
    b.check q w = admitRows keys f q (b.expand w) := by
  unfold check admitRows
  split
  · rename_i hk
    rw [ite_eq_left ((b.metadata_iff _ _).mp hk)]
    split
    · rename_i hv
      rw [dite_eq_left ((b.exact_rows _ _).mpr ⟨hk, hv⟩)]
    · rename_i hv
      rw [dite_eq_right (fun h => hv ((b.exact_rows _ _).mp h).2)]
  · rename_i hk
    rw [ite_eq_right (fun h => hk ((b.metadata_iff _ _).mpr h))]

theorem accepted (q : Record I) (w : W) (h : b.expand w = produce keys f q.payload) :
    b.check q w = .ok (localResult keys f q) := by
  obtain ⟨hk, hv⟩ := (b.exact_rows _ _).mp h
  unfold check
  rw [dite_eq_left hk, dite_eq_left hv]
  unfold localResult
  congr 3

end Batch
end Durability.Publication
