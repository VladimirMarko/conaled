import Applications.AD.ScalarSensitivity

/-! Coherence of three ordered levels, before contracting any name. -/
namespace Applications.AD.Scalar
open Applications.Containers.OpenTerm SquareKit.DependentTheoryMaps
variable {V W X Y : Type}
noncomputable section

theorem expand (t : Term V) (σ : V → Term W) (f : Path t σ → Y) :
    (order t σ).map f = (List.ofFn fun i : Addr t =>
      List.ofFn (fun j => f ⟨i,j⟩)).flatten := by
  simp only [order,List.map_flatten,List.map_ofFn,Function.comp_def]

abbrev Triple (t : Term V) (σ : V → Term W) (τ : W → Term X) :=
  Σ i : Addr t, Path (σ ((ports t).get i)) τ

def right (t : Term V) (σ : V → Term W) (τ : W → Term X)
    (p : Path t (fun v => (σ v).subst τ)) : Triple t σ τ :=
  ⟨p.1,address _ τ p.2⟩

def left (t : Term V) (σ : V → Term W) (τ : W → Term X)
    (p : Path (t.subst σ) τ) : Triple t σ τ :=
  let ij := address t σ p.1
  have eq : (ports (t.subst σ)).get p.1 = label t σ ij :=
    (congrFun (name t σ) p.1).symm
  ⟨ij.1,ij.2,cast (congrArg (fun w => Addr (τ w)) eq) p.2⟩

private theorem row (t : Term V) (σ : V → Term W) (τ : W → Term X)
    (p : Addr (t.subst σ)) :
    List.ofFn (fun k => left t σ τ ⟨p,k⟩) =
      List.ofFn (fun k => (⟨(address t σ p).1,(address t σ p).2,k⟩ : Triple t σ τ)) := by
  have eq : (ports (t.subst σ)).get p = label t σ (address t σ p) :=
    (congrFun (name t σ) p).symm
  rw [List.ofFn_congr (congrArg (fun w => (ports (τ w)).length) eq)]
  congr 1
  funext k
  simp [left,Fin.cast_eq_cast]
  congr 1

theorem reassociate (t : Term V) (σ : V → Term W) (τ : W → Term X) :
    (order (t.subst σ) τ).map (left t σ τ) =
      (order t (fun v => (σ v).subst τ)).map (right t σ τ) := by
  let rows := fun p : Path t σ =>
    List.ofFn (fun k => (⟨p.1,p.2,k⟩ : Triple t σ τ))
  rw [expand,expand]
  have a : (List.ofFn fun i => List.ofFn fun j => left t σ τ ⟨i,j⟩) =
      (order t σ).map rows := by
    rw [← enumerate,List.map_ofFn]
    exact congrArg List.ofFn (funext (row t σ τ))
  rw [a,expand,List.flatten_flatten,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  let f := fun p : Path (σ ((ports t).get i)) τ => (⟨i,p⟩ : Triple t σ τ)
  have h := expand (σ ((ports t).get i)) τ f
  rw [← enumerate,List.map_ofFn] at h
  exact h.symm

/-- The order agrees pointwise at the same flat rank. -/
theorem at_rank (t : Term V) (σ : V → Term W) (τ : W → Term X)
    (i : Addr ((t.subst σ).subst τ)) :
    left t σ τ (address _ τ i) =
      right t σ τ (address t _ (Fin.cast
        (congrArg (fun z => (ports z).length) (Expr.subst_comp σ τ t)) i)) := by
  have h := reassociate t σ τ
  rw [← enumerate,← enumerate,List.map_ofFn,List.map_ofFn,
    List.ofFn_congr (congrArg (fun z => (ports z).length) (Expr.subst_comp σ τ t)).symm] at h
  exact congrFun (List.ofFn_injective h) i

def observation (t : Term V) (σ : V → Term W) (x : W → ℝ) (p : Path t σ) :=
  (label t σ p, weightAt t (fun v => eval realOps (σ v) x) p.1 *
    weightAt (σ ((ports t).get p.1)) x p.2)

theorem observe_path (t : Term V) (σ : V → Term W) (x : W → ℝ)
    (i : Addr (t.subst σ)) :
    observation t σ x (address t σ i) =
      ((ports (t.subst σ)).get i,weightAt (t.subst σ) x i) := by
  unfold observation
  rw [← weight_subst]
  exact Prod.ext (congrFun (name t σ) i)
    (congrArg (weightAt (t.subst σ) x) ((address t σ).symm_apply_apply i))

private theorem transport (a b : Term V) (x : V → ℝ) (e : a = b) (i : Addr a) :
    ((ports a).get i,weightAt a x i) =
      let j := Fin.cast (congrArg (fun z => (ports z).length) e) i
      ((ports b).get j,weightAt b x j) := by
  subst b
  rfl

theorem coherent (t : Term V) (σ : V → Term W) (τ : W → Term X) (x : X → ℝ)
    (i : Addr ((t.subst σ).subst τ)) :
    let j := Fin.cast (congrArg (fun z => (ports z).length) (Expr.subst_comp σ τ t)) i
    let p := address (t.subst σ) τ i
    let q := address t (fun v => (σ v).subst τ) j
    (left t σ τ p,observation (t.subst σ) τ x p) =
      (right t σ τ q,observation t _ x q) := by
  dsimp only
  rw [at_rank,observe_path,observe_path]
  exact congrArg _ (transport _ _ x (Expr.subst_comp σ τ t) i)

end
end Applications.AD.Scalar
