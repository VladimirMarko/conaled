import RichCodes

/-! Independent read and horizon graphs, compared with the expansion. -/
namespace ReverseMath.Monitor.Rich
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic Expansion
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Expose the logical connectives to the graph definability tactic. -/
def branch (p a b : Prop) := (p ∧ a) ∨ (¬p ∧ b)

theorem branch_eq (p a b : Prop) [Decidable p] : branch p a b = (if p then a else b) := by
  unfold branch
  split <;> simp_all

def inspect (c : V) (old : V → Prop) (r : V → V → Prop) : Prop :=
  let t := π₁ c
  let w := π₂ c
  let x := π₁ w
  let y := π₂ w
  branch (t = 0) (old w) <|
  branch (t = 1) ((old 0 ∧ y = 1) ∨ (¬old 0 ∧ x = 1)) <|
  branch (t = 2) (¬r w 0) <|
  branch (t = 3) (r w 1) <|
  branch (t = 4) (r x 0 ∧ r y 0) <|
  ∃ d ≤ x, r (π₂ y) d ∧ ∀ j < d, r (π₁ y) j

variable {𝔐 : Model} [RCA₀ 𝔐] (E : Evaluation 𝔐)

structure Direct where
  r : 𝔐.N → 𝔐.N
  mem : r ∈ 𝔐.funs
  eq : ∀ c s k, Reads r c s k ↔
    inspect c (fun a => Reads E.r a s k) (fun a d => Reads r a s (k+d))

/-- Recursion on a code and remaining length. Each recursive read has a smaller
address even when the time argument advances by a nonstandard offset. -/
theorem direct_exists : Nonempty (Direct E) := by
  classical
  have em := E.mem
  let g := fun (p h : 𝔐.N) =>
    if inspect (π₁ p) (fun a => E.r ⟪a,π₂ p⟫ = 1)
      (fun a d => znth h ⟪a,⟪π₁ (π₂ p),π₂ (π₂ p) - d⟫⟫ = 1)
    then (1 : 𝔐.N) else 0
  obtain ⟨r,h,hist⟩ := RCA₀.exists_rec_history (𝔐 := 𝔐) (g := g)
    (by unfold g inspect branch; rm_definability)
  refine ⟨r,h,fun c s k => ?_⟩
  obtain ⟨l,_,_,hz,hr⟩ := hist (addr c s k)
  change r (addr c s k) = 1 ↔ _
  rw [hr]
  simp only [g,addr,pi₁_pair,pi₂_pair,ite_eq_iff,zero_ne_one,
    and_false,or_false,and_true]
  by_cases ht : π₁ c = 0
  · simp [inspect,branch,ht,Reads,addr]
  have hw := child ht
  have hy := (pi₂_le_self _).trans_lt hw
  have lookup (a : 𝔐.N) (ha : a < c) (d : 𝔐.N) :
      znth l ⟪a,⟪s,lh s - k - d⟫⟫ = r (addr a s (k+d)) := by
    unfold addr
    rw [← Arithmetic.sub_sub]
    apply hz
    exact (pair_le_pair_right _ (pair_le_pair_right _ (Arithmetic.sub_le_self _ _))).trans_lt
      (pair_lt_pair_left ha _)
  simp only [inspect,lookup _ hw,lookup _ hy,lookup _ ((pi₁_le_self _).trans_lt hw),
    lookup _ ((pi₁_le_self _).trans_lt hy),lookup _ ((pi₂_le_self _).trans_lt hy)]
  rfl

end ReverseMath.Monitor.Rich

namespace ReverseMath.Monitor.Rich
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic Expansion

variable {𝔐 : Model} [RCA₀ 𝔐] {U : Unroll 𝔐} {H : Horizon 𝔐} {E : Evaluation 𝔐}

theorem table_read (a b s k : 𝔐.N) :
    Reads E.r (table a b) s k ↔
    (Reads E.r 0 s k ∧ b = 1) ∨ (¬Reads E.r 0 s k ∧ a = 1) := by
  by_cases h : a = 1 <;> by_cases j : b = 1 <;>
    simp [table,h,j,E.not,reads_truth]
  tauto

theorem table_width (a b : 𝔐.N) : H.h (table a b) = 0 := by
  by_cases h : a = 1 <;> by_cases j : b = 1 <;>
    simp [table,h,j,truth,H.not,H.and,H.atom]

/-- The evaluators share a simple-code interpretation. This equality compares
read cells, including their shared convention outside a fitting window. -/
theorem agree (C : Compiler U) (D : Direct E) (c s : 𝔐.N) :
    ∀ k, Reads D.r c s k ↔ Reads E.r (C.f c) s k := by
  have cm := C.mem
  have dm := D.mem
  have em := E.mem
  refine RCA₀.pi01_strong_induction (𝔐 := 𝔐)
    (P := fun x ↦ ∀ k, Reads D.r x s k ↔ Reads E.r (C.f x) s k) ?_ c
    (by unfold Reads addr; rm_definability)
  intro x ih k
  rw [D.eq,C.eq x]
  simp only [inspect,branch_eq,Layer.atCode,lowering,id_eq]
  by_cases ht : π₁ x = 0
  · simp [ht]
  have hw := child ht
  have hy := (pi₂_le_self _).trans_lt hw
  simp only [ht,↓reduceIte,ih _ hw,ih _ hy,ih _ ((pi₁_le_self _).trans_lt hw),
    ih _ ((pi₁_le_self _).trans_lt hy),ih _ ((pi₂_le_self _).trans_lt hy),add_zero]
  split
  · exact (table_read _ _ _ _).symm
  split
  · exact (E.not _ _ _).symm
  split
  · exact (E.next _ _ _).symm
  split
  · exact (E.and _ _ _ _).symm
  exact (reads U E _ _ _ _ _).symm

end ReverseMath.Monitor.Rich

namespace ReverseMath.Monitor.Rich
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic Expansion
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def measure (old : V → V) : Layer V :=
  ⟨old,fun _ _ => 0,id,fun x => x+1,max,fun n a b => n + max a b⟩

variable {𝔐 : Model} [RCA₀ 𝔐] {U : Unroll 𝔐} (H : Horizon 𝔐)

structure Width where
  h : 𝔐.N → 𝔐.N
  mem : h ∈ 𝔐.funs
  eq : ∀ c, h c = (measure H.h).atCode c h

theorem width_exists : Nonempty (Width H) := by
  have hm := H.mem
  obtain ⟨f,h,hf⟩ := internal (𝔐 := 𝔐) (measure H.h)
    (by simp only [Layer.atCode,measure,id_eq,max_def]; rm_definability)
  exact ⟨f,h,hf⟩

variable {H}

theorem width (C : Compiler U) (W : Width H) (c : 𝔐.N) : W.h c = H.h (C.f c) := by
  have hm := H.mem
  have wm := W.mem
  have cm := C.mem
  refine RCA₀.strong_induction (𝔐 := 𝔐) (P := fun x ↦ W.h x = H.h (C.f x)) ?_ c
  intro x ih
  rw [W.eq x,C.eq x]
  simp only [Layer.atCode,measure,lowering,id_eq]
  by_cases ht : π₁ x = 0
  · simp [ht]
  have hw := child ht
  have hy := (pi₂_le_self _).trans_lt hw
  simp only [ht,↓reduceIte,ih _ hw,ih _ hy,ih _ ((pi₁_le_self _).trans_lt hw),
    ih _ ((pi₁_le_self _).trans_lt hy),ih _ ((pi₂_le_self _).trans_lt hy)]
  split
  · exact (table_width _ _).symm
  split
  · exact (H.not _).symm
  split
  · exact (H.next _).symm
  split
  · exact (H.and _ _).symm
  exact (horizon U H _ _ _).symm

end ReverseMath.Monitor.Rich
