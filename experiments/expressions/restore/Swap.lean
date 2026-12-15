import Extension

namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Representation

variable {A : Type} (f : A → A → A) (d : Ops user_profile A) (s : A) (b : A → A)

def diagonal (x : A) : A × A := (x, user_act A d x)

def pairOp (x y : A × A) := diagonal d (f x.1 y.1)

def pairBody (x : A × A) := diagonal d (b x.1)

def pairOps : Ops user_profile (A × A) :=
  splitBit (fun i => (Fin (user_profile i) → A × A) → A × A)
    (fun _ => diagonal d (d red (fun _ => s)))
    (fun v => (v (0 : Fin 1)).swap)

theorem involutive : user_inverseTag (A × A) (pairOp f d) (pairOps d s) :=
  fun _ => rfl

def decode (x : A × Letter) :=
  byBit (A × A) x.2 (diagonal d x.1) (diagonal d x.1).swap

theorem projects (x : A × Letter) : (decode d x).1 = user_lowerFlag A d x := by
  rcases x with ⟨_, i⟩
  cases i <;> rfl

theorem preserves_ops :
    user_Preserves Letter user_profile (A × Letter) (A × A)
      (user_flagged A d s) (pairOps d s) (decode d) := by
  intro i x y r
  cases i
  · rfl
  · change decode d (user_turn A (x (0 : Fin 1))) = (y (0 : Fin 1)).swap
    rw [← r (0 : Fin 1)]
    generalize x (0 : Fin 1) = z
    rcases z with ⟨_, i⟩
    cases i <;> rfl

def viaPair (h : user_TurnRequest) : Handler user_profile :=
  fun X g e v c =>
    (h (X × X) (pairOp g e) (pairOps e v) (involutive g e v)
      (canonical _ _) (diagonal e v) (pairBody e c)).1

theorem same_result (h : user_TurnRequest)
    (law : user_RespectsRules user_inverseTag user_extensional h) :
    viaPair h = user_repair h := by
  funext X g e v c
  have eq := law (X × Letter) (X × X) (user_binaryFlag X g e) (user_flagged X e v)
    (pairOp g e) (pairOps e v) (user_toggles X g e v) (user_checkedFlag X g e v)
    (involutive g e v) (canonical _ _) (user_plain X v) (user_bodyFlag X e c)
    (pairBody e c) (decode e)
    (fun x y => congrArg (diagonal e) (congrArg₂ g (projects e x).symm (projects e y).symm))
    (preserves_ops e v)
    (fun x => congrArg (diagonal e) (congrArg c (projects e x).symm))
  exact (congrArg Prod.fst eq.symm).trans (projects e _)

theorem same_syntax (h : user_TurnRequest)
    (law : user_RespectsRules user_inverseTag user_extensional h) :
    recover (request (viaPair h)) = selected (user_repaired h law) :=
  congrArg (fun u : Handler user_profile => recover (request u)) (same_result h law)

def identityOps : Ops user_profile Bool :=
  splitBit (fun i => (Fin (user_profile i) → Bool) → Bool)
    (fun _ => false) (fun v => v (0 : Fin 1))

private theorem identityOps_law : user_inverseTag Bool Bool.and identityOps := fun _ => rfl

/-- First projection can restore every preserved request without preserving the tag. -/
private theorem projection_fails : ¬ user_Preserves Letter user_profile (Bool × Bool) Bool (pairOps identityOps false)
    identityOps Prod.fst := by
  intro h
  have e : true = false := h blue (fun _ => (false, true)) (fun _ => false) (fun _ => rfl)
  cases e


def negateOps : Ops user_profile Bool :=
  splitBit (fun i => (Fin (user_profile i) → Bool) → Bool)
    (fun _ => false) (fun v => !(v (0 : Fin 1)))

private theorem negateOps_law : user_inverseTag Bool Bool.and negateOps := by intro x; cases x <;> rfl

/-- Retaining the pending tag across a constant body gives the wrong answer. -/
private theorem pending_tag_changes_result : user_lowerFlag Bool negateOps (false, blue) ≠
    user_lowerFlag Bool negateOps (user_bodyFlag Bool negateOps (fun _ => false) (false, blue)) :=
  Bool.noConfusion

end Capability
