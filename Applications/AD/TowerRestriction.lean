import Applications.AD.DualTower

/-! Restrict a smooth dual tower to a selected list of labels in increasing order. -/
noncomputable section
set_option autoImplicit false
namespace Applications.AD.DualTower
open SquareKit.SmoothAlgebra
attribute [local instance] Stage.ring Stage.scalar Stage.smooth DualExtension.smoothStructure

variable {k m n : ℕ}

def forgetLast (n : ℕ) : Hom (Cube (n+1)) (Cube n) :=
  ⟨drop, fun f x => drop_run f x⟩

/-- Keep the new direction on both sides. -/
def keepLast (h : Hom (Cube n) (Cube k)) : Hom (Cube (n+1)) (Cube (k+1)) :=
  DualExtension.lift (DualExtension.inclusion.comp h) DualNumber.eps DualNumber.eps_mul_eps

theorem keepLast_apply (h : Hom (Cube n) (Cube k)) (z : Cube (n+1)) :
    keepLast h z = join (h (drop z)) (h (slope z)) := by
  apply TrivSqZeroExt.ext
  · change _ + _ * (0 : Cube k) = _
    rw [mul_zero,add_zero]
    rfl
  · change (0 : Cube k) + (_ * 1 + 0 * 0) = _
    rw [mul_one,zero_mul,add_zero,zero_add]
    rfl

/-- The same homomorphism extracts the chosen coefficient on arbitrary
inputs and selects the corresponding directions of every pure seed. -/
structure Restricts (e : Fin k → Fin n) (s : Fin n → Bool)
    (h : Hom (Cube n) (Cube k)) : Prop where
  coeff : ∀ z, top (h z) = read n s z
  pure : ∀ {r : ℕ} (x : Fin r → ℝ) (v : Fin n → Fin r → ℝ) i,
    h (seed x n v i) = seed x k (v ∘ e) i

private theorem omitLast (e : Fin k → Fin n) (s : Fin (n+1) → Bool)
    (hs : s (Fin.last n) ≠ true) {h : Hom (Cube n) (Cube k)}
    (hh : Restricts e (Fin.init s) h) :
    Restricts (Fin.castSucc ∘ e) s (h.comp (forgetLast n)) where
  coeff z := by rw [read, ite_eq_right hs]; exact hh.coeff (drop z)
  pure x v i := hh.pure x (Fin.init v) i

private theorem keep (e : Fin (k+1) → Fin (n+1)) (a : Fin k → Fin n)
    (he : ∀ i, e i.castSucc = (a i).castSucc) (hl : e (Fin.last k) = Fin.last n)
    (s : Fin (n+1) → Bool) (hs : s (Fin.last n) = true)
    {h : Hom (Cube n) (Cube k)} (hh : Restricts a (Fin.init s) h) :
    Restricts e s (keepLast h) where
  coeff z := by
    rw [keepLast_apply, read, ite_eq_left hs]
    exact hh.coeff (slope z)
  pure x v i := by
    rw [keepLast_apply, seed, seed]
    change join (h (seed x n (Fin.init v) i))
      (h (algebraMap ℝ (Cube n) (v (Fin.last n) i))) = _
    have hinit : Fin.init (v ∘ e) = Fin.init v ∘ a := by
      funext j
      exact congrArg v (he j)
    rw [hh.pure, h.map_scalar, hinit, Function.comp_apply, hl]

def mask (e : Fin k → Fin n) (i : Fin n) : Bool := decide (∃ j, e j = i)

theorem restrict_exists (e : Fin k → Fin n) (he : StrictMono e) :
    ∃ h, Restricts e (mask e) h := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨Hom.ident, fun _ => rfl, fun _ _ _ => rfl⟩
    | succ k => exact Fin.elim0 (e 0)
  | succ n ih =>
    by_cases hit : ∃ j, e j = Fin.last n
    · cases k with
      | zero => exact Fin.elim0 hit.choose
      | succ k =>
        have hl : e (Fin.last k) = Fin.last n := by
          obtain ⟨j,hj⟩ := hit
          exact le_antisymm (Fin.le_last _) (hj ▸ he.monotone (Fin.le_last j))
        let a : Fin k → Fin n := fun j =>
          ⟨(e j.castSucc).val, (he (Fin.castSucc_lt_last j)).trans_le (Fin.le_last _)⟩
        have ha (j : Fin k) : e j.castSucc = (a j).castSucc := rfl
        have am : StrictMono a := fun _ _ h => he (Fin.castSucc_lt_castSucc_iff.mpr h)
        have hm : Fin.init (mask e) = mask a := by
          funext i
          apply Bool.eq_iff_iff.mpr
          simp only [Fin.init, mask, decide_eq_true_eq]
          constructor
          · rintro ⟨j,hj⟩
            induction j using Fin.lastCases with
            | last => rw [hl] at hj; exact (Fin.castSucc_ne_last i hj.symm).elim
            | cast j => exact ⟨j, Fin.castSucc_injective _ hj⟩
          · rintro ⟨j,rfl⟩
            exact ⟨j.castSucc, rfl⟩
        obtain ⟨h,hh⟩ := ih a am
        exact ⟨keepLast h, keep e a ha hl _ (by simp [mask,hit]) (hm.symm ▸ hh)⟩
    · have ne (j) : e j ≠ Fin.last n := fun eq => hit ⟨j,eq⟩
      let a : Fin k → Fin n := fun j => (e j).castPred (ne j)
      have ea : e = Fin.castSucc ∘ a := rfl
      have am : StrictMono a := fun _ _ h => he h
      have hm : Fin.init (mask e) = mask a := by
        funext i
        simp [Fin.init, mask, ea, Fin.castSucc_inj]
      obtain ⟨h,hh⟩ := ih a am
      exact ⟨h.comp (forgetLast n), omitLast a _ (by simp [mask,hit]) (hm.symm ▸ hh)⟩

theorem read_seed_run (f : Operation m) (x : Fin m → ℝ) (v : Fin n → Fin m → ℝ)
    (e : Fin k → Fin n) (he : StrictMono e) :
    read n (mask e) (run n f (seed x n v)) = top (run k f (seed x k (v ∘ e))) := by
  obtain ⟨h,hh⟩ := restrict_exists e he
  rw [← hh.coeff, run, h.map_act]
  simp only [hh.pure]
  rfl

/-- Coordinate generators of the iterated dual algebra. -/
def axes (n : ℕ) (j i : Fin n) : ℝ := if j = i then 1 else 0

def generators (n : ℕ) : Fin n → Cube n := seed 0 n (axes n)

private theorem seed_zero (n : ℕ) (v : Fin n → Fin m → ℝ) (i : Fin m)
    (h : ∀ j, v j i = 0) : seed 0 n v i = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [seed]; rw [ih (Fin.init v) (fun j => h j.castSucc), h, map_zero]
    rfl

private theorem last_generator (n : ℕ) :
    generators (n+1) (Fin.last n) = (DualNumber.eps : DualNumber (Cube n)) := by
  simp only [generators, seed]; rw [seed_zero n (Fin.init (axes (n+1))) (Fin.last n) (by simp [Fin.init, axes, Fin.castSucc_ne_last])]
  simp only [axes, ↓reduceIte, map_one]
  rfl

private theorem old_generator (i : Fin n) :
    generators (n+1) i.castSucc = DualExtension.inclusion (generators n i) := by
  have aux (k : ℕ) (v : Fin k → Fin n → ℝ) (w : Fin k → Fin (n+1) → ℝ)
      (h : ∀ j, w j i.castSucc = v j i) :
      seed 0 k w i.castSucc = seed 0 k v i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [seed]; rw [ih (Fin.init v) (Fin.init w) (fun j => h j.castSucc), h]
  simp only [generators, seed]; rw [aux n (axes n) (Fin.init (axes (n+1))) (by simp [axes, Fin.init])]
  have hz : axes (n+1) (Fin.last n) i.castSucc = 0 := by
    simp [axes, Ne.symm (Fin.castSucc_ne_last i)]
  rw [hz, map_zero]
  rfl

/-- Every mixed input is the evaluation of a smooth operation on pure axes.
The inductive construction uses only constants, projections, sums and products. -/
theorem interpolate (z : Cube n) : ∃ g : Operation n, run n g (generators n) = z := by
  induction n with
  | zero => exact ⟨constant 0 z, rfl⟩
  | succ n ih =>
    have extend (y : Cube n) :
        ∃ g : Operation (n+1), run (n+1) g (generators (n+1)) = DualExtension.inclusion y := by
      obtain ⟨f,hf⟩ := ih y
      refine ⟨substitute f (fun i => projection i.castSucc), ?_⟩
      rw [← hf, substitution, run, run, Hom.map_act]
      simp only [run, Structure.projection, old_generator]
      rfl
    obtain ⟨a,ha⟩ := extend (drop z)
    obtain ⟨b,hb⟩ := extend (slope z)
    refine ⟨substitute addition ![a, substitute multiplication ![b,projection (Fin.last n)]], ?_⟩
    unfold run at *
    rw [Structure.substitute, Structure.addition]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Structure.substitute,
      Structure.multiplication, Structure.projection, ha, hb, last_generator]
    apply TrivSqZeroExt.ext
    · change _ + _ * (0 : Cube n) = _
      rw [mul_zero, add_zero]
      rfl
    · change (0 : Cube n) + (_ * 1 + 0 * 0) = _
      rw [mul_one, zero_mul, add_zero, zero_add]
      rfl

end Applications.AD.DualTower
