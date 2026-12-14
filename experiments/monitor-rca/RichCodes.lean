import Until

/-! Truth tables, formula codes and a total internal lowering to the simple fragment. -/
namespace ReverseMath.Monitor.Rich
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic Expansion
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def table (a b : V) : V :=
  if a = 1 then (if b = 1 then (truth : V) else neg (0 : V))
  else (if b = 1 then (0 : V) else neg (truth : V))

theorem child {c : V} (h : π₁ c ≠ 0) : π₂ c < c := by
  have a : 0 < π₁ c := lt_of_le_of_ne zero_le (Ne.symm h)
  exact (le_pair_right 0 _).trans_lt ((pair_lt_pair_left a _).trans_eq (pair_unpair c))

/-- Tag zero embeds a simple code. Remaining tags use their second
component for parameters and strictly smaller child indices. -/
structure Layer (V : Type*) where
  old : V → V
  atom : V → V → V
  flip : V → V
  next : V → V
  and : V → V → V
  bounded : V → V → V → V

noncomputable def Layer.atCode (L : Layer V) (c : V) (f : V → V) :=
  let t := π₁ c
  let w := π₂ c
  let x := π₁ w
  let y := π₂ w
  if t = 0 then L.old w else if t = 1 then L.atom x y else if t = 2 then L.flip (f w)
  else if t = 3 then L.next (f w) else if t = 4 then L.and (f x) (f y)
  else L.bounded x (f (π₁ y)) (f (π₂ y))

variable {𝔐 : Model} [RCA₀ 𝔐]

/-- One internal traversal for both lowering and the independent horizon calculation. -/
theorem internal (L : Layer 𝔐.N)
    (hd : Model.DefinableFn (𝔐 := 𝔐) (k := 2) fun v => L.atCode (v 0) (znth (v 1))) :
    ∃ f ∈ 𝔐.funs, ∀ c, f c = L.atCode c f := by
  obtain ⟨f,h,hist⟩ := RCA₀.exists_rec_history (𝔐 := 𝔐)
    (g := fun c r => L.atCode c (znth r)) hd
  refine ⟨f,h,fun c => ?_⟩
  obtain ⟨r,_,_,hz,hr⟩ := hist c
  rw [hr]
  unfold Layer.atCode
  dsimp only
  by_cases ht : π₁ c = 0
  · simp [ht]
  have hw := child ht
  have hy := (pi₂_le_self _).trans_lt hw
  rw [hz _ hw,hz _ hy,hz _ ((pi₁_le_self _).trans_lt hw),
      hz _ ((pi₁_le_self _).trans_lt hy),hz _ ((pi₂_le_self _).trans_lt hy)]


noncomputable def lowering (u : V → V) : Layer V :=
  ⟨id,table,neg,step,both,fun n a b => u ⟪⟪a,b⟫,n⟫⟩

variable (U : Unroll 𝔐)

structure Compiler where
  f : 𝔐.N → 𝔐.N
  mem : f ∈ 𝔐.funs
  eq : ∀ c, f c = (lowering U.f).atCode c f

theorem compiler_exists : Nonempty (Compiler U) := by
  have um := U.mem
  obtain ⟨f,h,hf⟩ := internal (𝔐 := 𝔐) (lowering U.f)
    (by simp only [Layer.atCode,lowering,id_eq,table,truth,step,neg,both]; rm_definability)
  exact ⟨f,h,hf⟩

end ReverseMath.Monitor.Rich
