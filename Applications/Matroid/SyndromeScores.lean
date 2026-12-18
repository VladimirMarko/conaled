import Applications.Matroid.SyndromeSupport
import Applications.Matroid.SyndromeWork

/-! # Scores retained by the executable syndrome decoder -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.SyndromeDecoder
open FieldPlucker ColumnReduction Set
variable {E : Type*} [Fintype E] {r n : ℕ} (p : E ≃ Fin n)
  (v : E → Fin r → Bit) (fee : E → Bit → ℤ) {xs ys : List E}

private theorem node_le {table : List (Node E r)} (h : Invariant v fee xs table)
    {x : Node E r} (hx : x ∈ table) (w : E → Bit)
    (hw : contribution v (labels xs) w = x.syndrome.get) :
    x.score ≤ price fee xs w := by
  have hs : x.syndrome.get ∈ Set.range (stateValue v (labels xs)) := by
    rw [← reached v fee h]
    exact ⟨x,hx,rfl⟩
  rw [stateValue_range,← hw] at hs
  obtain ⟨u,hu,he⟩ := (can_finish v _ w).mp hs.2
  obtain ⟨y,hy,hyz,hle⟩ := h.dominates u hu
  have hz : x.syndrome.get = y.syndrome.get :=
    hw.symm.trans ((congrArg (columnMap v) (indicator_congr he)).trans hyz.symm)
  have hxy := List.inj_on_of_nodup_map h.unique hx hy
    (Vector.ext fun j hj => congrFun hz ⟨j,hj⟩)
  have hp : price fee xs w = price fee xs u :=
    congrArg List.sum (List.map_congr_left fun i hi => congrArg (fee i) (he hi))
  rwa [hxy,hp]

theorem node_score (hd : xs.Nodup) {table : List (Node E r)} (h : Invariant v fee xs table)
    {x : Node E r} (hx : x ∈ table) : score v fee xs x.syndrome.get = ↑x.score := by
  obtain ⟨w,_,hz,hp,_⟩ := h.sound _ hx
  apply le_antisymm
  · exact (score_le v fee hd _ _).mpr ⟨w,hz.symm,hp.ge⟩
  cases hs : score v fee xs x.syndrome.get with
  | top => exact le_top
  | coe t =>
    obtain ⟨u,hu,hle⟩ := (score_le v fee hd _ t).mp hs.le
    exact WithTop.coe_le_coe.mpr ((node_le v fee h hx u hu).trans hle)

/-- The actual table after a prefix has exactly the live keys, and their
unpruned convolution scores. Histories use reverse order internally. -/
theorem pruned (hd : (xs ++ ys).Nodup) (hc : ∀ e, e ∈ xs ++ ys) :
    let table := ((prepare p v (xs ++ ys)).take xs.length).foldl (step fee) [initial]
    {z | ∃ x ∈ table, x.syndrome.get = z} = live v fee xs ys ∧
      ∀ x ∈ table, score v fee xs x.syndrome.get = ↑x.score := by
  have hinv := cut_invariant p v fee hd hc
  obtain ⟨hx,hy,hxy⟩ := List.nodup_append.mp hd
  have hcomp : labels ys = (labels xs)ᶜ := by
    ext e
    exact ⟨fun h h' => hxy e h' e h rfl,fun h => (List.mem_append.mp (hc e)).resolve_left h⟩
  constructor
  · rw [reached v fee hinv,live_range v fee hx hy hcomp,
      show labels xs.reverse = labels xs by ext; simp]
  intro x h
  rw [← score_perm v fee (List.nodup_reverse.mpr hx) (List.reverse_perm xs)]
  exact node_score v fee (List.nodup_reverse.mpr hx) hinv h

/-- A scalar score specifies the value of a winning word. It need not
identify which tied witness the decoder retains. -/
theorem witness (hd : xs.Nodup) (hc : ∀ e, e ∈ xs) :
    let w := (decode p v fee xs).get ∘ p
    w ∈ dependencySpace v ∧ score v fee xs 0 = ↑(∑ e, fee e (w e)) := by
  intro w
  obtain ⟨hw,hm⟩ := decode_optimal p v fee hd hc
  have he (u : E → Bit) : contribution v (labels xs) u = columnMap v u := by
    rw [contribution,show labels xs = univ by ext; simp [hc],indicator_univ]
  refine ⟨hw,le_antisymm ((score_le v fee hd _ _).mpr
    ⟨w,(he w).trans hw,(price_full fee hd hc w).le⟩) ?_⟩
  cases hs : score v fee xs 0 with
  | top => exact le_top
  | coe t =>
    obtain ⟨u,hu,hp⟩ := (score_le v fee hd _ t).mp hs.le
    rw [he] at hu
    rw [price_full fee hd hc] at hp
    exact WithTop.coe_le_coe.mpr ((hm u hu).trans hp)

end Applications.Matroid.SyndromeDecoder
