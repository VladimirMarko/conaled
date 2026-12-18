import Applications.Matroid.CodeTrain
import Applications.Matroid.TrellisPrices

/-! # Optimize over orders and all trains computing the code indicator -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open CodeTrellis CodeLanguage SyndromeDecoder TrellisOrder
variable {E : Type} [Fintype E] (C : Submodule Bit (E → Bit)) (F : Type*) [Field F]

structure Realization where
  order : E ≃ Fin (Fintype.card E)
  network : TensorTrain.{0} F (Fintype.card E)
  exact : network.contract order.symm = codeTensor C F

namespace Realization

def canonical (p : E ≃ Fin (Fintype.card E)) : Realization C F :=
  ⟨p,train p.symm C F,train_contract p.symm C F⟩

variable {C F}

def peak (T : Realization C F) := Finset.univ.sup fun i => Nat.card (T.network.Bond i)

/-- Include the initial bond and omit the terminal one. At length zero
the sum is empty. Neither boundary is omitted from the peak. -/
def total (T : Realization C F) :=
  ∑ j : Fin (Fintype.card E), Nat.card (T.network.Bond j.castSucc)

theorem bounds (T : Realization C F) :
    rankPeak T.order.symm C ≤ T.peak ∧ rankSum T.order.symm C ≤ T.total := by
  have h (i) := (rank_state T.order.symm C i).trans_le
    (T.network.code_bound _ _ T.exact i)
  exact ⟨Finset.sup_mono_fun fun i _ => h i,Finset.sum_le_sum fun j _ => h j.castSucc⟩

variable (C F)

theorem peak_eq (p : E ≃ Fin (Fintype.card E)) :
    (canonical C F p).peak = rankPeak p.symm C :=
  congrArg Finset.univ.sup (funext fun i => (rank_state p.symm C i).symm)

theorem total_eq (p : E ≃ Fin (Fintype.card E)) :
    (canonical C F p).total = rankSum p.symm C :=
  Finset.sum_congr rfl fun j _ => (rank_state p.symm C j.castSucc).symm

variable {C F}
private theorem optimal {p : E ≃ Fin (Fintype.card E)} {b : ℕ}
    (hp : Minimizes (fun q : E ≃ Fin (Fintype.card E) => rankPeak q.symm C)
      (fun q => rankSum q.symm C) b p) :
    Minimizes peak total b (canonical C F p) := by
  refine ⟨(peak_eq _ _ _).trans_le hp.1,fun T ht => ?_⟩
  exact (total_eq _ _ _).trans_le ((hp.2 T.order (T.bounds.1.trans ht)).trans T.bounds.2)

theorem gap {r w k : ℕ} {v : E → Fin r → Bit} (F : Type*) [Field F] (g : Gap v w (2*k)) :
    DoubledGap (peak (C := dependencySpace v) (F := F)) total (2^w) k := by
  let C := dependencySpace v
  obtain ⟨p,hp⟩ := g.ranks.lower
  obtain ⟨q,hq⟩ := g.ranks.upper
  have hl := optimal (F := F) hp
  have hh := optimal (F := F) hq
  refine ⟨?_,⟨_,hl⟩,⟨_,hh⟩,?_⟩
  · obtain ⟨u,hu⟩ := g.ranks.minimum.1
    refine ⟨⟨canonical C F u,(peak_eq _ _ _).trans hu⟩,?_⟩
    rintro _ ⟨T,rfl⟩
    exact (g.ranks.minimum.2 ⟨T.order,rfl⟩).trans T.bounds.1
  intro A B hA hB
  have h := g.ranks.ratio _ _ hp hq
  have ha := hl.2 A hA.1
  have hb := hB.2 _ hh.1
  rw [total_eq] at ha hb
  exact (Nat.mul_le_mul_left _ hb).trans_lt (h.trans_le ha)

end Realization
end Applications.Matroid.FieldPlucker
