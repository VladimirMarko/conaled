import Applications.AD.MixedEvaluation

/-! Independent directions at arbitrary order. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Applications.AD.DualTower
open SquareKit.SmoothAlgebra
open scoped ContDiff

structure Stage where
  carrier : Type
  [ring : CommRing carrier]
  [scalar : Algebra ℝ carrier]
  [smooth : Structure carrier]

attribute [local instance] Stage.ring Stage.scalar Stage.smooth

def next (S : Stage) : Stage where
  carrier := DualNumber S.carrier
  smooth := DualExtension.smoothStructure

def stage : ℕ → Stage
  | 0 => { carrier := ℝ }
  | n+1 => next (stage n)

abbrev Cube (n : ℕ) := (stage n).carrier

variable {m n r : ℕ}

def run (n : ℕ) (f : Operation m) (z : Fin m → Cube n) : Cube n := act f z

theorem substitution (f : Operation m) (g : Fin m → Operation r) (z : Fin r → Cube n) :
    run n (substitute f g) z = run n f (fun i => run n (g i) z) :=
  Structure.substitute _ _ _

def join (x y : Cube n) : Cube (n+1) := (⟨x,y⟩ : DualNumber (Cube n))
def drop (z : Cube (n+1)) : Cube n := (show DualNumber (Cube n) from z).fst
def slope (z : Cube (n+1)) : Cube n := (show DualNumber (Cube n) from z).snd

theorem drop_run (f : Operation m) (z : Fin m → Cube (n+1)) :
    drop (run (n+1) f z) = run n f (fun i => drop (z i)) := rfl

theorem slope_run (f : Operation m) (z : Fin m → Cube (n+1)) :
    slope (run (n+1) f z) =
      differential f (fun i => drop (z i)) (fun i => slope (z i)) := rfl

def read : (n : ℕ) → (Fin n → Bool) → Cube n → ℝ
  | 0, _, z => z
  | n+1, s, z => read n (Fin.init s) (if s (Fin.last n) then slope z else drop z)

def assemble : (n : ℕ) → ((Fin n → Bool) → ℝ) → Cube n
  | 0, a => a Fin.elim0
  | n+1, a => join (assemble n (fun s => a (Fin.snoc s false)))
      (assemble n (fun s => a (Fin.snoc s true)))

theorem read_assemble (a : (Fin n → Bool) → ℝ) (s : Fin n → Bool) :
    read n s (assemble n a) = a s := by
  induction n with
  | zero => exact congrArg a (Subsingleton.elim _ _)
  | succ n ih =>
    rw [read,assemble]
    split
    · rename_i h
      exact (ih (fun t => a (Fin.snoc t true)) (Fin.init s)).trans
        (by rw [← h,Fin.snoc_init_self])
    · rename_i h
      exact (ih (fun t => a (Fin.snoc t false)) (Fin.init s)).trans
        (by rw [← Bool.eq_false_iff.mpr h,Fin.snoc_init_self])

def seed (x : Fin m → ℝ) : (n : ℕ) → (Fin n → Fin m → ℝ) → Fin m → Cube n
  | 0, _ => x
  | n+1, v => fun i => join (seed x n (Fin.init v) i)
      (algebraMap ℝ (Cube n) (v (Fin.last n) i))

def direction (f : Operation m) (v : Fin m → ℝ) : Operation m :=
  ⟨fun x => fderiv ℝ f.val x v,
    (f.property.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩

theorem assemble_read (z : Cube n) : assemble n (fun s => read n s z) = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [assemble]
    simp only [read,Fin.init_snoc,Fin.snoc_last,Bool.false_eq_true,↓reduceIte,ih]
    rfl

def coordinates (n : ℕ) : Cube n ≃ ((Fin n → Bool) → ℝ) where
  toFun z s := read n s z
  invFun := assemble n
  left_inv := assemble_read
  right_inv a := funext (read_assemble a)

theorem read_drop (z : Cube (n+1)) (s : Fin n → Bool) :
    read n s (drop z) = read (n+1) (Fin.snoc s false) z := by
  simp [read]

private theorem direction_eq (f : Operation m) (v : Fin m → ℝ) :
    (show freeAlgebra m from direction f v) =
      ∑ i, (show freeAlgebra m from derivative f i) * algebraMap ℝ _ (v i) := by
  apply Subtype.ext
  funext x
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  exact linear_coordinates (fderiv ℝ f.val x) v

theorem eval_direction {A : Type} [CommRing A] [Algebra ℝ A] [Structure A]
    (f : Operation m) (v : Fin m → ℝ) (x : Fin m → A) :
    act (direction f v) x = differential f x (fun i => algebraMap ℝ A (v i)) := by
  have he := congrArg (evaluate x).toAlgHom (direction_eq f v)
  simp only [map_sum] at he
  refine he.trans (Finset.sum_congr rfl ?_)
  intro i _
  exact ((evaluate x).toAlgHom.map_mul _ _).trans
    (congrArg (fun y => act (derivative f i) x * y) ((evaluate x).toAlgHom.commutes (v i)))

def top (z : Cube n) : ℝ := read n (fun _ => true) z

theorem full (f : Operation m) (x : Fin m → ℝ) (v : Fin n → Fin m → ℝ) :
    top (run n f (seed x n v)) = iteratedFDeriv ℝ n f.val x v := by
  induction n generalizing f with
  | zero =>
    rw [iteratedFDeriv_zero_apply]
    rfl
  | succ n ih =>
    change top (differential f (seed x n (Fin.init v))
      (fun i => algebraMap ℝ (Cube n) (v (Fin.last n) i))) = _
    rw [← eval_direction,iteratedFDeriv_succ_apply_right]
    refine (ih (direction f (v (Fin.last n))) (Fin.init v)).trans ?_
    let L := ContinuousLinearMap.apply ℝ ℝ (v (Fin.last n))
    have h := L.iteratedFDeriv_comp_left
      (x := x) (f.property.fderiv_right (m := ∞) (by simp)).contDiffAt (i := n) (by simp)
    exact congrArg (fun D => D (Fin.init v)) h

theorem composition (f : Operation m) (g : Fin m → Operation r)
    (x : Fin r → ℝ) (v : Fin n → Fin r → ℝ) :
    top (run n f (fun i => run n (g i) (seed x n v))) =
      ∑ c : OrderedFinpartition n,
        iteratedFDeriv ℝ c.length f.val (fun i => (g i).val x)
          (c.applyOrderedFinpartition (fun j =>
            iteratedFDeriv ℝ (c.partSize j) (fun y i => (g i).val y) x) v) := by
  rw [← substitution,full]
  let G := fun y i => (g i).val y
  have hg : ContDiff ℝ ∞ G := contDiff_pi.mpr fun i => (g i).property
  change iteratedFDeriv ℝ n (f.val ∘ G) x v = _
  rw [iteratedFDeriv_comp f.property.contDiffAt hg.contDiffAt (by simp)]
  simp only [FormalMultilinearSeries.taylorComp,sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  rfl

/-- Use one smaller independent probe per block. The same input coordinate
or component of the inner function can contribute in several blocks. -/
theorem block_runs (f : Operation m) (g : Fin m → Operation r)
    (x : Fin r → ℝ) (v : Fin n → Fin r → ℝ) :
    top (run n f (fun i => run n (g i) (seed x n v))) =
      ∑ c : OrderedFinpartition n,
        top (run c.length f (seed (fun i => (g i).val x) c.length
          (fun j i => top (run (c.partSize j) (g i)
            (seed x (c.partSize j) (v ∘ c.emb j)))))) := by
  rw [composition]
  apply Finset.sum_congr rfl
  intro c _
  rw [full]
  congr 1
  funext j i
  rw [full]
  let G := fun y i => (g i).val y
  have hg : ContDiff ℝ ∞ G := contDiff_pi.mpr fun i => (g i).property
  let L : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h := L.iteratedFDeriv_comp_left (x := x) hg.contDiffAt (i := c.partSize j) (by simp)
  exact congrArg (fun D => D (v ∘ c.emb j)) h.symm

/-- The coefficient of tⁿ in the diagonal Taylor polynomial has the
factorial denominator. The independent mixed coefficient has none. -/
theorem diagonal (f : Operation m) (x u : Fin m → ℝ) (n : ℕ) :
    top (run n f (seed x n (fun _ => u))) / n.factorial =
      (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f.val x (fun _ => u) := by
  rw [full,div_eq_inv_mul,smul_eq_mul]

attribute [local instance] DualExtension.smoothStructure

/-- Select any face by setting the omitted infinitesimals to zero. -/
def face : (n : ℕ) → (Fin n → Bool) → Hom (Cube n) (Cube n)
  | 0, _ => Hom.ident
  | n+1, s =>
    let h := face n (Fin.init s)
    let k := DualExtension.inclusion.comp h
    if s (Fin.last n) then DualExtension.lift k DualNumber.eps DualNumber.eps_mul_eps
    else DualExtension.lift k 0 (zero_mul _)

theorem face_run (s : Fin n → Bool) (f : Operation m) (z : Fin m → Cube n) :
    face n s (run n f z) = run n f (fun i => face n s (z i)) :=
  (face n s).map_act f z

private theorem face_step (s : Fin (n+1) → Bool) (z : Cube (n+1)) :
    face (n+1) s z = join (face n (Fin.init s) (drop z))
      (if s (Fin.last n) then face n (Fin.init s) (slope z) else 0) := by
  by_cases h : s (Fin.last n) = true <;> simp only [face,h,↓reduceIte]
  · apply TrivSqZeroExt.ext
    · change _ + _ * (0 : Cube n) = _
      rw [mul_zero,add_zero]
      rfl
    · change (0 : Cube n) + (_ * 1 + 0 * 0) = _
      rw [mul_one,zero_mul,add_zero,zero_add]
      rfl
  · apply TrivSqZeroExt.ext
    · change _ + _ * (0 : Cube n) = _
      rw [mul_zero,add_zero]
      rfl
    · change (0 : Cube n) + (_ * 0 + 0 * 0) = _
      rw [mul_zero,mul_zero,add_zero,add_zero]
      rfl

private theorem read_zero (s : Fin n → Bool) : read n s 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [read]
    split <;> exact ih _

theorem read_face (s t : Fin n → Bool) (z : Cube n) :
    read n t (face n s z) = if t ≤ s then read n t z else 0 := by
  induction n with
  | zero =>
    rw [ite_eq_left (show t ≤ s from fun i => Fin.elim0 i)]
    rfl
  | succ n ih =>
    have le : t ≤ s ↔ Fin.init t ≤ Fin.init s ∧ t (Fin.last n) ≤ s (Fin.last n) :=
      ⟨fun h => ⟨fun i => h _,h _⟩,fun h i => Fin.lastCases h.2 (fun j => h.1 j) i⟩
    rw [face_step,read,read]
    simp only [le]
    cases t (Fin.last n) <;> cases s (Fin.last n) <;>
      simp only [Bool.false_eq_true,↓reduceIte,Bool.false_le,le_refl,show ¬ (true ≤ false) by decide,and_true,
        and_false]
    all_goals first | exact ih _ _ _ | exact read_zero _

end Applications.AD.DualTower
