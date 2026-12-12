import SquareKit.Internal.Cubical.SmoothLocalOperations
import SquareKit.Internal.Cubical.SmoothDecoderRecovery

/-! A code for a specified operation records its actual classifying square.
Substitution pastes this square and transports the chosen operation. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Mixed Mixed.Decoding
universe u
variable {A B V W X Y : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ V} {r : X ⟶ Y}

structure DisplayCode (F : Composition p) {G : Composition q} (hG : G.Lawful) where
  code : W ⟶ V
  map : A ⟶ B
  square : IsPullback map p q code
  recover : Composition.pull hG square = F

structure LocalCode (P : LocalOperations p) (Q : LocalOperations q)
    extends DisplayCode P.comp Q.lawful where
  patches : Q.patch.pull square = P.patch

namespace DisplayCode
variable {F : Composition p} {G : Composition q} {hG : G.Lawful}
    (c : DisplayCode F hG) {m : X ⟶ A} {n : Y ⟶ W} (h : IsPullback m r p n)

include c in
theorem lawful : F.Lawful := c.recover ▸ Composition.pull_lawful hG c.square

def pre : DisplayCode (Composition.pull c.lawful h) hG where
  code := n ≫ c.code
  map := m ≫ c.map
  square := h.paste_horiz c.square
  recover := by
    rw [← Composition.pull_paste hG c.square h]
    cases c
    subst F
    rfl
end DisplayCode

namespace LocalCode
variable {P : LocalOperations p} {Q : LocalOperations q}
    (c : LocalCode P Q) {m : X ⟶ A} {n : Y ⟶ W} (h : IsPullback m r p n)

def pre : LocalCode (P.pull h) Q where
  toDisplayCode := c.toDisplayCode.pre h
  patches := (Q.patch.pull_paste c.square h).symm.trans (congrArg (fun R => Patching.pull R h) c.patches)
end LocalCode

namespace Mixed.Decoding
variable {M D : Ordinary.{u+1}} {π : M ⟶ D}
def decoderOps : LocalOperations localMap.{u} := ⟨_, local_lawful, localPatch⟩

def classifyFilled (s : SmallFibers.{u+1, u} π) {F : Composition π} (hF : F.Lawful) :
    DisplayCode F composition_lawful.{u} :=
  ⟨_, _, filled_large π s hF, recover_large π s hF⟩

def classifyLocal (s : SmallFibers.{u+1, u} π) (P : LocalOperations π) :
    LocalCode P decoderOps :=
  ⟨⟨_, _, local_large π s P.patch P.lawful, recover_local_large π s P.lawful P.patch⟩,
    recover_patch_large π s P.lawful P.patch⟩
end Mixed.Decoding
end SquareKit.Cubical.SmoothModes
