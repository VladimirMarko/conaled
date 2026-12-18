import Applications.AD.WiringKernel
import Applications.AD.PathCoherence
import Examples.ScopedSensitivity
import Examples.OpenSystemWiring

/-! Finite substitutions in two interpretations and an inadmissible
open-system route. -/
namespace Examples.OrderedCompletion
open Applications.AD Applications.AD.Scalar Applications.Containers
open Completion OpenTerm SquareKit.DependentTheoryMaps

def outer : Term Bool := letE (.var false)
  (add (.var (.inl 0)) (mul (.var (.inr true)) (.var (.inr false))))

def middle : Bool → Term Bool
  | false => mul (.var false) (.var true)
  | true => .var true

def inner : Bool → Term Unit
  | false => .var ()
  | true => mul (.var ()) (.var ())

def finalTerm := (outer.subst middle).subst inner

example : ports outer = [false,true,false] := rfl
example : ports (outer.subst middle) = [false,true,true,false,true] := rfl

example : List.length (((universal sig lists).symm (ordered sig)).act finalTerm) = 8 := by
  rw [read_ordered]
  rfl

def indices (p : Triple outer middle inner) : Nat × Nat × Nat :=
  (p.1.val,p.2.1.val,p.2.2.val)

example : ((order (outer.subst middle) inner).map (left outer middle inner)).map indices =
    [(0,0,0),(0,1,0),(0,1,1),(1,0,0),(1,0,1),(2,0,0),(2,1,0),(2,1,1)] := by
  rw [reassociate]
  rfl

example (x : Unit → ℝ) (i : Addr finalTerm) :
    let j := Fin.cast (congrArg (fun z => (ports z).length)
      (Expr.subst_comp middle inner outer)) i
    observation (outer.subst middle) inner x (address _ inner i) =
      observation outer (fun v => (middle v).subst inner) x (address _ _ j) :=
  congrArg Prod.snd (coherent outer middle inner x i)

example (x : Unit → ℝ) :
    ((universal sig functions).symm meaning.restrict).act finalTerm x =
      (consumer finalTerm).primal (x ∘ (ports finalTerm).get) :=
  extension finalTerm x

example : ((universal sig differentiable).symm compiledModel.restrict).act finalTerm =
    compiledModel.act finalTerm := compiled_extension finalTerm

open ScopedSensitivity

theorem arity_obstruction :
    ((universal sig lists).symm (ordered sig)).act shared ≠
      ((universal sig lists).symm (ordered sig)).act expanded ∧
    compile shared = compile expanded := by
  rw [read_ordered,read_ordered]
  exact ⟨fun e => (by decide : (2 : Nat) ≠ 4) (congrArg List.length e),same⟩

example (z : Addr shared ⊕ Addr expanded → ℝ)
    (h : Compatible (Sum.elim (ports shared).get (ports expanded).get) z) :
    (consumer shared).primal (z ∘ Sum.inl) = (consumer expanded).primal (z ∘ Sum.inr) :=
  (joint_kernel _ _ _ _).mp same z h

theorem same_names :
    (∀ z : Fin 3 → ℝ, Compatible (ports ScopedSensitivity.left).get z →
      (consumer ScopedSensitivity.left).primal z = (consumer ScopedSensitivity.right).primal z) ∧
    consumer ScopedSensitivity.left ≠ consumer ScopedSensitivity.right := by
  constructor
  · exact (kernel (ports ScopedSensitivity.left).get _ _).mp agree
  · intro e
    exact separated (congrArg (fun f : DMap (Fin 3 → ℝ) ℝ =>
      f.primal (![1,0,0] : Fin 3 → ℝ)) e)

noncomputable section

def sq : DMap (Unit → ℝ) ℝ :=
  let x : DMap (Unit → ℝ) ℝ := DMap.linear (ContinuousLinearMap.proj ())
  x.mul x

/-- Even agreement on value and all compatible directions at zero
does not imply equality after wiring. -/
example :
    sq.primal 0 = 0 ∧
    (∀ v, Compatible (id : Unit → Unit) v →
      sq.derivative ((0 : Unit → ℝ) ∘ id) v =
        (DMap.constant (0 : ℝ) : DMap (Unit → ℝ) ℝ).derivative ((0 : Unit → ℝ) ∘ id) v) ∧
    tie (id : Unit → Unit) sq ≠ tie id (DMap.constant 0) := by
  refine ⟨by change (0 : ℝ) * 0 = 0; simp,?_,?_⟩
  · apply (tangent_kernel id sq (DMap.constant 0) 0).mp
    rw [tie_id,tie_id]
    change (0 : ℝ) • _ + (0 : ℝ) • _ = (0 : (Unit → ℝ) →L[ℝ] ℝ)
    simp
  · rw [tie_id,tie_id]
    intro h
    have e := congrArg (fun f : DMap (Unit → ℝ) ℝ => f.primal (fun _ => 1)) h
    exact (by norm_num : (1 : ℝ) * 1 ≠ 0) e

open OpenSystemWiring

/-- Arbitrary naming allows a collision that the source diagrams forbid. -/
example : ¬ fanout.Admissible ∧ ¬ Function.Injective (tie fanout.wires) := by
  refine ⟨fanout_rejected,?_⟩
  rw [faithful]
  exact fun h => Sum.inl_ne_inr (h (show fanout.wires (.inl 0) = fanout.wires (.inr 0) from rfl))

end

def pair : Term Bool := mul (.var false) (.var true)

theorem exact_pair : Exact pair := by
  refine ⟨(by decide : [false,true].Nodup),?_⟩
  intro v
  change v ∈ [false,true]
  cases v <;> simp

example (e : Bool ≃ Bool) (a : Bool → Unit) :
    pair.rename a = (pair.rename e).rename a := by
  apply (same_iff _ _ exact_pair (exact_pair.exchange e) a a).mpr
  exact ⟨e,rfl,funext (fun _ => Subsingleton.elim _ _)⟩

example : ((universal sig (terms sig)).symm (identityModel sig).restrict).act finalTerm =
    finalTerm :=
  congrArg (fun m : Completion.Model sig (terms sig) => m.act finalTerm)
    ((universal sig (terms sig)).symm_apply_apply (identityModel sig))

example : ((universal sig functions).symm
    (primalHom.post compiledModel.restrict)).act finalTerm =
      primalHom.act (compiledModel.act finalTerm) :=
  forget_extension finalTerm

def emptySig : Signature := ⟨Unit,fun _ => 0,fun _ _ => 0⟩

def closed : Expr emptySig Bool := .app () (fun i => Fin.elim0 i)

example : ((universal emptySig lists).symm (ordered emptySig)).act closed = [] := by
  rw [read_ordered]
  rfl

/-- Both uses of the same outer name receive a copy of the same
middle term. Reassociation does not require exactness. -/
example : ¬ Exact ScopedSensitivity.product ∧
    (join (J := fun _ : (Σ _ : Unit, Bool) => Unit)
      (join ScopedSensitivity.product (fun _ => pair)) (fun p => inner p.2)).rename
      (Equiv.sigmaAssoc (fun (_ : Unit) (_ : Bool) => Unit)) =
    join ScopedSensitivity.product (fun _ => join pair inner) := by
  refine ⟨fun h => (by decide : ¬ [(),()].Nodup) h.1,?_⟩
  exact join_assoc ScopedSensitivity.product (fun _ => pair) (fun _ => inner)

example : (join (.var ()) (fun _ => ScopedSensitivity.product)).rename Sigma.snd = ScopedSensitivity.product :=
  unit_left ScopedSensitivity.product

example : (join ScopedSensitivity.product (fun _ => .var ())).rename Sigma.fst = ScopedSensitivity.product :=
  unit_right ScopedSensitivity.product

end Examples.OrderedCompletion
