import Applications.Matroid.ConformalElimination

/-! # Strong elimination for signed circuits of ordered field columns -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Function Set Coefficients.SignTract
variable {k E : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k] [Fintype E]
  {r : ℕ} {v : E → Fin r → k} {X Y : E → SignType} {e f : E}

/-- The sign pattern of a minimal dependency of the given columns. -/
def IsSignedCircuit (v : E → Fin r → k) (X : E → SignType) : Prop :=
  ∃ x, MinimalVector (dependencySpace v) x ∧ ∀ i, signMap k (x i) = X i

theorem IsSignedCircuit.neg (h : IsSignedCircuit v X) : IsSignedCircuit v (-X) := by
  obtain ⟨x,hx,h⟩ := h
  refine ⟨(-1 : k) • x,hx.smul (neg_ne_zero.mpr one_ne_zero),?_⟩
  intro i
  rw [Pi.neg_apply,← h i,Pi.smul_apply,smul_eq_mul,neg_one_mul,signMap_apply,signMap_apply,
    Left.sign_neg]

theorem IsSignedCircuit.isCircuit (h : IsSignedCircuit v X) (hv : ∃ b, minor v b ≠ 0) :
    (columnMatroid v hv).IsCircuit (support X) := by
  obtain ⟨x,hx,h⟩ := h
  have hs : support X = support x := by
    ext i
    rw [mem_support,mem_support,← h i,ne_eq,ne_eq,Coefficients.Hom.map_eq_zero_iff]
  rw [hs]
  exact ((minimalVector_iff v hv x).mp hx).2

theorem circuit_iff_signed (v : E → Fin r → k) (hv : ∃ b, minor v b ≠ 0) (C : Set E) :
    (columnMatroid v hv).IsCircuit C ↔ ∃ X, IsSignedCircuit v X ∧ support X = C := by
  constructor
  · intro hc
    obtain ⟨x,hx,_,rfl⟩ := ((column_isCircuit v hv C).mp hc).prop
    refine ⟨fun i ↦ signMap k (x i),⟨x,(minimalVector_iff v hv x).mpr ⟨hx,hc⟩,fun _ ↦ rfl⟩,?_⟩
    ext i
    simp [mem_support]
  rintro ⟨X,hX,rfl⟩
  exact hX.isCircuit hv

/-- Opposite signs at e can be eliminated while keeping a nonzero
sign of X at f unless Y opposes that sign there. -/
theorem IsSignedCircuit.eliminate (hX : IsSignedCircuit v X) (hY : IsSignedCircuit v Y)
    (he : X e ≠ 0) (hop : X e = -Y e)
    (hf : X f ≠ 0) (hkeep : Y f = 0 ∨ Y f = X f) :
    ∃ Z, IsSignedCircuit v Z ∧ Z e = 0 ∧ Z f = X f ∧
      ∀ i, Z i = 0 ∨ Z i = X i ∨ Z i = Y i := by
  obtain ⟨x,hx,hxX⟩ := hX
  obtain ⟨y,hy,hyY⟩ := hY
  simp only [← hxX,← hyY] at he hop hf hkeep ⊢
  obtain ⟨z,hz,hze,hzf,h⟩ := conformal_elimination hx.1 hy.1
    (toFinite _) (toFinite _) he hop hf hkeep
  refine ⟨fun i ↦ signMap k (z i),⟨z,hz,fun _ ↦ rfl⟩,by simp [hze],hzf,?_⟩
  intro i
  by_cases hi : z i = 0
  · exact Or.inl (by simp [hi])
  exact Or.inr (h i hi)

end Applications.Matroid.FieldPlucker
