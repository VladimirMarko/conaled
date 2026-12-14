import Dense

/-! The sequence of forbidden prefixes forces a path through any infinite binary tree. -/
namespace ReverseMath.Monitor
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {𝔐 : Model} [RCA₀ 𝔐] (H : Horizon 𝔐) (E : Evaluation 𝔐) (D : Dense 𝔐)

open Classical in
noncomputable def forbidden (T : Set 𝔐.N) (i : 𝔐.N) :=
  if D.d i ∈ T then truth else neg (D.f i)

lemma forbidden_mem {T : Set 𝔐.N} (ht : T ∈ 𝔐.sets) : forbidden D T ∈ 𝔐.funs := by
  have hd := D.dm
  have hf := D.fm
  exact RCA₀.fun_mem (by unfold forbidden truth neg both; rm_definability)

theorem windows {T : Set 𝔐.N} (hm : T ∈ 𝔐.sets) (ht : IsBinaryTree T) (hi : IsInfinite T) :
    Windows H E (forbidden D T) := by
  obtain ⟨w, _, hw⟩ := widths H (forbidden_mem D hm)
  apply (exact_windows H E hw).mpr
  intro m
  obtain ⟨s, hs, hl⟩ := ht.isInfinite_iff.mp hi (w m)
  refine ⟨s, ht.isBinarySeq hs, hl, fun i h ↦ ?_⟩
  have fit := (hw m _).mp hl.ge i h
  unfold forbidden at fit ⊢
  split
  · exact reads_truth E s 0
  · rename_i hn
    rw [ite_eq_right hn, H.not, D.horizon] at fit
    rw [E.not, D.matches_zero E (ht.isBinarySeq hs) i fit]
    exact fun hsub ↦ hn (ht.mem_of_subset hs (D.binary i).1 hsub)

theorem path {T X : Set 𝔐.N} (hx : X ∈ 𝔐.sets) (hc : Common H E (forbidden D T) X) :
    IsPath T X := by
  intro n
  obtain ⟨s, hb, hl, ha⟩ := window hx n
  refine ⟨s, ?_, hl, fun i hi ↦ ha i (hi.trans_le hl.ge)⟩
  obtain ⟨m, he⟩ := D.covers hb
  obtain ⟨t, ht, hat, fit, ok⟩ := hc m
  by_contra hn
  have h : D.d m ∉ T := he.symm ▸ hn
  rw [forbidden, ite_eq_right h, H.not, D.horizon] at fit
  rw [forbidden, ite_eq_right h, E.not, D.matches_zero E ht m fit] at ok
  exact ok (he.symm ▸ AgreesWith.subset hb ht ha hat (he ▸ fit.le))

theorem reversal : SimpleCompact H E ↔ WKL 𝔐 := by
  refine ⟨fun hc T hm ht hi ↦ ?_, of_wkl H E⟩
  obtain ⟨D⟩ := dense_exists 𝔐
  obtain ⟨X, hx, hh⟩ := hc _ (forbidden_mem D hm) (windows H E D hm ht hi)
  exact ⟨X, hx, path H E D hx hh⟩

theorem reversal_fun : SimpleCompact H E ↔ WKLFun 𝔐 :=
  (reversal H E).trans RCA₀.wkl_iff_wklFun

end ReverseMath.Monitor
