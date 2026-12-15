import SquareKit.FirstOrderNaturality

/-! A direct form of compiler naturality for two targets with the same objects. -/
namespace SquareKit.FirstOrderNaturality
open FirstOrderCompiler
variable {P : Ty → Ty → Type}

def onArrows (J K : Target P) (φ : {a b : Ty} → J.Hom a b → K.Hom a b) :
    RawMap (FirstOrderCategory.ops J) (FirstOrderCategory.ops K) where
  obj := id
  map := φ

theorem map_compile (J K : Target P) (φ : {a b : Ty} → J.Hom a b → K.Hom a b)
    (L : MapLaws (onArrows J K φ) (equality _) (equality _))
    (S : Preserves (onArrows J K φ) (equality _) (ofTarget J) (ofTarget K))
    (t : Term P Γ a) :
    φ (FirstOrderCompiler.compile J t) = FirstOrderCompiler.compile K t := by
  have h := naturality L (equality_congr _)
    (show ModelCongr (equality _) (ofTarget K) from ⟨by intros; subst_vars; rfl⟩) S t
  change φ (compile (ofTarget J) t) = compile (ofTarget K) t at h
  rw [compile_ofTarget,compile_ofTarget] at h
  exact h
end SquareKit.FirstOrderNaturality
