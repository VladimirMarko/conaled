import Dense
import Mathlib.Tactic.Ring

/-! Expand bounded until in any RCA₀ model and count its tree nodes. -/
namespace ReverseMath.Monitor.Expansion
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def either (x y : V) := neg (both (neg x) (neg y))

/-- The tautology keeps the left structural horizon even at zero. -/
noncomputable def start (x y : V) := both (either x (neg x)) y

noncomputable def advance (x y z : V) := either y (both x (step z))

variable (𝔐 : Model) [RCA₀ 𝔐]

structure Unroll where
  f : 𝔐.N → 𝔐.N
  mem : f ∈ 𝔐.funs
  zero : ∀ x y, f ⟪⟪x,y⟫,0⟫ = start x y
  succ : ∀ x y n, f ⟪⟪x,y⟫,n+1⟫ = advance x y (f ⟪⟪x,y⟫,n⟫)

theorem unroll_exists : Nonempty (Unroll 𝔐) := by
  obtain ⟨f,h,z,t⟩ := RCA₀.exists_rec₂ (𝔐 := 𝔐)
    (fun p => start (π₁ p) (π₂ p)) (g := fun p _ w => advance (π₁ p) (π₂ p) w)
    (by unfold start either both neg; rm_definability)
    (by unfold advance either step both neg; rm_definability)
  exact ⟨f,h,fun x y => by simpa using z ⟪x,y⟫,fun x y n => by simpa using t ⟪x,y⟫ n⟩

variable {𝔐} (U : Unroll 𝔐) (H : Horizon 𝔐) (E : Evaluation 𝔐)

theorem either_reads (x y s k : 𝔐.N) :
    Reads E.r (either x y) s k ↔ Reads E.r x s k ∨ Reads E.r y s k := by
  unfold either
  rw [E.not,E.and,E.not,E.not]
  tauto

theorem either_horizon (x y : 𝔐.N) :
    H.h (either x y) = max (H.h x) (H.h y) := by
  unfold either
  rw [H.not,H.and,H.not,H.not]

theorem horizon (x y n : 𝔐.N) :
    H.h (U.f ⟪⟪x,y⟫,n⟫) = n + max (H.h x) (H.h y) := by
  have hm := H.mem
  have um := U.mem
  generalize hz : max (H.h x) (H.h y) = z
  refine RCA₀.induction (𝔐 := 𝔐) (P := fun i ↦ H.h (U.f ⟪⟪x,y⟫,i⟫) = i + z) ?_ ?_ n
  · rw [U.zero,start,H.and,either_horizon,H.not,max_self,hz,zero_add]
  · intro i ih
    rw [U.succ,advance,either_horizon,H.and,H.next,ih]
    have l : z ≤ i + z + 1 := le_add_self.trans (lt_add_one _).le
    rw [max_eq_right (((le_max_left _ _).trans hz.le).trans l),
      max_eq_right (((le_max_right _ _).trans hz.le).trans l),add_right_comm]

/-- Until includes the right endpoint and excludes it from the waiting interval. -/
def Wait (r : V → V) (x y s k n : V) : Prop :=
  ∃ d ≤ n, Reads r y s (k+d) ∧ ∀ i < d, Reads r x s (k+i)

/-- At zero the left operand imposes no semantic obligation. -/
theorem wait_zero (r : V → V) (x y s k : V) :
    Wait r x y s k 0 ↔ Reads r y s k := by
  simp [Wait]

theorem wait_succ (r : V → V) (x y s k n : V) :
    Wait r x y s k (n+1) ↔ Reads r y s k ∨ Reads r x s k ∧ Wait r x y s (k+1) n := by
  constructor
  · rintro ⟨d,hd,goal,pre⟩
    rcases zero_or_succ d with rfl | ⟨j,rfl⟩
    · exact .inl (by simpa using goal)
    refine .inr ⟨by simpa using pre 0 (by simp),j,?_,?_,?_⟩
    · exact le_of_add_le_add_right hd
    · rwa [add_right_comm,add_assoc]
    · intro i hi
      rw [add_right_comm,add_assoc]
      exact pre (i+1) (by simpa)
  · rintro (goal | ⟨first,j,hj,goal,pre⟩)
    · exact ⟨0,by simp,by simpa,by simp⟩
    refine ⟨j+1,by simpa,?_,?_⟩
    · rwa [← add_assoc,add_right_comm]
    · intro i hi
      rcases zero_or_succ i with rfl | ⟨v,rfl⟩
      · simpa
      rw [← add_assoc,add_right_comm]
      exact pre v (by simpa using hi)

theorem reads (x y s n : 𝔐.N) :
    ∀ k, Reads E.r (U.f ⟪⟪x,y⟫,n⟫) s k ↔ Wait E.r x y s k n := by
  have um := U.mem
  have em := E.mem
  refine RCA₀.pi01_induction (𝔐 := 𝔐)
    (P := fun i ↦ ∀ k, Reads E.r (U.f ⟪⟪x,y⟫,i⟫) s k ↔ Wait E.r x y s k i) ?_ ?_ n
    (by unfold Wait Reads addr; rm_definability)
  · intro k
    rw [U.zero,start,E.and,either_reads,E.not,wait_zero]
    tauto
  · intro i ih k
    rw [U.succ,advance,either_reads,E.and,E.next,wait_succ,ih]

end ReverseMath.Monitor.Expansion

namespace ReverseMath.Monitor.Expansion
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable (𝔐 : Model) [RCA₀ 𝔐]

structure Nodes where
  count : 𝔐.N → 𝔐.N
  mem : count ∈ 𝔐.funs
  atom : count 0 = 1
  not : ∀ x, count (neg x) = count x + 1
  next : ∀ x, count (step x) = count x + 1
  and : ∀ x y, count (both x y) = count x + count y + 1

theorem nodes_exist : Nonempty (Nodes 𝔐) := by
  let g := fun (c r : 𝔐.N) =>
    let a := π₁ (c-1)
    let b := π₂ (c-1)
    if c = 0 then 1 else if a = 0 then znth r b + 1
    else if b = 0 then znth r (a-1) + 1 else znth r (a-1) + znth r (b-1) + 1
  obtain ⟨f,h,hist⟩ := RCA₀.exists_rec_history (𝔐 := 𝔐) (g := g)
  refine ⟨f,h,?_,?_,?_,?_⟩
  · obtain ⟨_,_,_,_,e⟩ := hist 0
    simpa [g] using e
  · intro x
    obtain ⟨_,_,_,hz,e⟩ := hist (neg x)
    rw [e]
    simp [g,neg,hz _ (neg_lt x)]
  · intro x
    obtain ⟨_,_,_,hz,e⟩ := hist (step x)
    rw [e]
    simp [g,step,hz _ (step_lt x)]
  · intro x y
    obtain ⟨_,_,_,hz,e⟩ := hist (both x y)
    rw [e]
    simp [g,both,hz _ (left_lt x y),hz _ (right_lt x y)]

variable {𝔐}

/-- Count tree nodes before any sharing. This does not bound the number coding the tree. -/
theorem expansion_size (U : Unroll 𝔐) (N : Nodes 𝔐) (x y n : 𝔐.N) :
    N.count (U.f ⟪⟪x,y⟫,n⟫) = N.count x + (n+1) * (N.count x + N.count y + 6) := by
  have um := U.mem
  have nm := N.mem
  refine RCA₀.induction (𝔐 := 𝔐) (P := fun i =>
    N.count (U.f ⟪⟪x,y⟫,i⟫) = N.count x + (i+1) * (N.count x + N.count y + 6)) ?_ ?_ n
  · rw [U.zero]
    simp only [start,either,N.not,N.and]
    ring
  · intro i ih
    rw [U.succ]
    simp only [advance,either,N.not,N.and,N.next,ih]
    ring

end ReverseMath.Monitor.Expansion
