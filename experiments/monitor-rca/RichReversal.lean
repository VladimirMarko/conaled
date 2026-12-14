import Direct
import Countermodel

/-! Transfer the reversal, bounded case and computable counterexample. -/
namespace ReverseMath.Monitor.Rich
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic Expansion

variable {𝔐 : Model} [RCA₀ 𝔐] {U : Unroll 𝔐} {H : Horizon 𝔐} {E : Evaluation 𝔐}
variable (W : Width H) (D : Direct E)

def Finite (F : 𝔐.N → 𝔐.N) : Prop :=
  ∀ m, ∃ s, IsBinarySeq s ∧ ∀ i < m, W.h (F i) < lh s ∧ Reads D.r (F i) s 0

def Shared (F : 𝔐.N → 𝔐.N) (X : Set 𝔐.N) : Prop :=
  ∀ i, ∃ s, IsBinarySeq s ∧ AgreesWith s X ∧ W.h (F i) < lh s ∧ Reads D.r (F i) s 0

def Compact : Prop :=
  ∀ F ∈ 𝔐.funs, Finite W D F → ∃ X ∈ 𝔐.sets, Shared W D F X

theorem finite (C : Compiler U) (F : 𝔐.N → 𝔐.N) :
    Finite W D F ↔ Windows H E (fun i => C.f (F i)) := by
  simp only [Finite,Windows,width C W,agree C D]

theorem shared (C : Compiler U) (F : 𝔐.N → 𝔐.N) (X : Set 𝔐.N) :
    Shared W D F X ↔ Common H E (fun i => C.f (F i)) X := by
  simp only [Shared,Common,width C W,agree C D]

theorem embed (C : Compiler U) (x : 𝔐.N) : C.f ⟪0,x⟫ = x := by
  rw [C.eq]
  simp [Layer.atCode,lowering]

/-- Embedding old codes gives one direction. For the other, compile each row
with an internal function without collecting the range of the sequence. -/
theorem compact_iff : Compact W D ↔ SimpleCompact H E := by
  obtain ⟨U⟩ := unroll_exists 𝔐
  obtain ⟨C⟩ := compiler_exists U
  have cm := C.mem
  constructor
  · intro h F hf hw
    have hm : (fun i => ⟪0,F i⟫) ∈ 𝔐.funs := RCA₀.fun_mem
    obtain ⟨X,hX,hp⟩ := h _ hm ((finite W D C _).mpr (by simpa only [embed] using hw))
    exact ⟨X,hX,by simpa only [embed] using (shared W D C _ _).mp hp⟩
  · intro h F hf hw
    obtain ⟨X,hX,hp⟩ := h _ RCA₀.fun_mem ((finite W D C _).mp hw)
    exact ⟨X,hX,(shared W D C _ _).mpr hp⟩

theorem reversal : Compact W D ↔ WKL 𝔐 :=
  (compact_iff W D).trans (Monitor.reversal H E)

theorem bounded {F : 𝔐.N → 𝔐.N} (hf : F ∈ 𝔐.funs) (b : 𝔐.N)
    (hb : ∀ i, W.h (F i) < b) (hw : Finite W D F) :
    ∃ X ∈ 𝔐.sets, Shared W D F X := by
  obtain ⟨U⟩ := unroll_exists 𝔐
  obtain ⟨C⟩ := compiler_exists U
  have cm := C.mem
  obtain ⟨X,hX,hp⟩ := uniform H E (F := fun i => C.f (F i)) RCA₀.fun_mem b
    (by simpa only [width C W] using hb) ((finite W D C F).mp hw)
  exact ⟨X,hX,(shared W D C F X).mpr hp⟩

open Model (REC)

theorem counterexample {H : Horizon REC} {E : Evaluation REC} (W : Width H) (D : Direct E) :
    ∃ F ∈ REC.funs, Finite W D F ∧ (∀ X ∈ REC.sets, ¬Shared W D F X) ∧
      ∀ b, ∃ i, b ≤ W.h (F i) := by
  have hn : ¬Compact W D := fun h => failure H E ((compact_iff W D).mp h)
  unfold Compact at hn
  push Not at hn
  obtain ⟨F,hf,hw,hx⟩ := hn
  refine ⟨F,hf,hw,hx,fun b => ?_⟩
  by_contra! h
  obtain ⟨X,hm,hc⟩ := bounded W D hf b h hw
  exact hx X hm hc

end ReverseMath.Monitor.Rich
