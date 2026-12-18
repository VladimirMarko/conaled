import Applications.AD.Occurrence
import Applications.Containers.Telescope

/-! A two-branch operation binding one local in each branch. The first
client changes a name at one address. The last changes the available names. -/
namespace Examples.OpenContexts
open SquareKit.DependentTheoryMaps Applications.Containers OpenTerm Abstraction
open Applications.AD HoleSensitivity

def fork : Signature := ⟨Unit,fun _ => 2,fun _ _ => 1⟩

def pair {V : Type} (x y : V) : Expr fork V :=
  .app () (fun i => .var (.inr (if i.val = 0 then x else y)))

def repeated := pair false false

def first : Site fork repeated false := .child (0 : Fin 2) (.here _)

example : ports (install (abstractAt first) (.var true)) = [true,false] := by
  rw [install_var]
  rfl

example : ports (repeated.subst (fun _ => .var true)) = [true,true] := rfl

example : ports (install (abstractAt first) (pair true true)) = [true,true,false] := rfl

example (σ τ : Bool → Expr fork Bool) (h : σ false = τ false) :
    repeated.subst σ = repeated.subst τ := by
  apply Positions.subst_congr (fun _ _ => ()) ()
  intro p hp
  change p ∈ [(false,()),(false,())] at hp
  simp at hp
  exact hp.symm ▸ h

example : ¬ Exact repeated := by
  intro h
  exact (by decide : ¬ [false,false].Nodup) h.1

theorem two : Exact (pair (none : Option Unit) (some ())) := by
  constructor
  · exact (by decide : [none,some ()].Nodup)
  · rintro (_ | ⟨⟩)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self

example : Exact (graft (pair (none : Option Unit) (some ())) (pair none (some ()))) :=
  two.graft two

example : ports (graft (pair (none : Option Unit) (some ())) (pair true false)) =
    [.inr true,.inr false,.inl ()] := rfl

example :
    ports ((graft (pair (none : Option Unit) (some ())) (pair true false)).rename
      (Sum.map (Equiv.refl Unit) (Equiv.swap true false))) =
      [.inr false,.inr true,.inl ()] := by
  rw [graft_exchange]
  rfl

example (P Q : Container) (g : Linear P (holes Q 2)) :
    curry P Q 2 ((curry P Q 2).symm g) = g := (curry P Q 2).apply_symm_apply g

example (Q : Container) (x : Q.Obj Bool) : applyAll Q 0 x Fin.elim0 = x := rfl

noncomputable section
def order (e : Fin 2 ≃ Fin 2) : Higher.Frame (Fin 2) Bool 2 :=
  ⟨e.toEmbedding,fun _ => false⟩

def swapped := order (Equiv.swap 0 1)

theorem swap_result (v : Fin 2 → Bool) :
    Telescope.instantiate (pair 0 1) swapped v = pair (v 1) (v 0) := by
  have h : Higher.fill swapped v 0 = v 1 := Higher.selected swapped v 1
  have k : Higher.fill swapped v 1 = v 0 := Higher.selected swapped v 0
  unfold Telescope.instantiate pair
  simp only [Expr.rename]
  congr 1
  funext i
  split <;> simp [h,k]

theorem straight_result (v : Fin 2 → Bool) :
    Telescope.instantiate (pair 0 1) (order (Equiv.refl _)) v = pair (v 0) (v 1) := by
  have h : Higher.fill (order (Equiv.refl _)) v = v := funext (Higher.selected _ v)
  unfold Telescope.instantiate
  rw [h]
  unfold pair
  simp only [Expr.rename]
  congr 1
  funext i
  split <;> rfl

example : Telescope.instantiate (pair 0 1) swapped (fun _ => false) =
    Telescope.instantiate (pair 0 1) (order (Equiv.refl _)) (fun _ => false) := by
  rw [swap_result,straight_result]

example : Telescope.instantiate (pair 0 1) swapped ![false,true] = pair true false :=
  swap_result _

example : ports (Telescope.instantiate (pair 0 1) swapped ![false,true]) ≠
    ports (Telescope.instantiate (pair 0 1) (order (Equiv.refl _)) ![false,true]) := by
  rw [swap_result,straight_result]
  exact (by decide : [true,false] ≠ [false,true])

def multiply : DMap (Fin 2 → ℝ) ℝ :=
  (DMap.linear (ContinuousLinearMap.proj 0)).mul (DMap.linear (ContinuousLinearMap.proj 1))

example (x : Bool → ℝ) (u : ℝ) :
    fderiv ℝ (fun y : Bool → ℝ => y false * y false) x (Pi.single true u) = 0 := by
  refine (Occurrence.selected repeated multiply x true u).trans ?_
  change (∑ i ∈ Finset.univ.filter (fun _ : Fin 2 => false = true), _) = _
  simp

example (x : Bool → ℝ) (u : ℝ) :
    fderiv ℝ (fun y : Bool → ℝ => y false * y false) x (Pi.single false u) =
      x false * u + x false * u := by
  refine (Occurrence.shared multiply (fun _ => false) x (Pi.single false u)).trans ?_
  rw [Fin.sum_univ_two]
  simp only [← DMap.derivative_eq_fderiv,Pi.single_eq_same]
  erw [weight multiply (x ∘ fun _ => false) 0, weight multiply (x ∘ fun _ => false) 1]
  simp [multiply,DMap.mul,DMap.linear,injection]

end

open Telescope

/-- Keep a reference to slot zero with its own validity proof and choose
which side receives an independently checked address. -/
structure Layout where
  side : Fin 2
  origin : Nat
  valid : origin < 1

def layout : Layout := ⟨1,0,by decide⟩

abbrev Request := Σ n : Nat, Fin (n+1)

def build (l : Layout) : Body Request (fun r => Expr fork (Fin (r.1+1))) :=
  fun ⟨n,i⟩ =>
    let base : Fin (n+1) := ⟨l.origin,Nat.le_trans l.valid (Nat.succ_pos n)⟩
    if l.side = 0 then pair i base else pair base i

def atSize (n : Nat) : Fin (n+1) → Expr fork (Fin (n+1)) :=
  Telescope.supply (build layout) n

def before := atSize 2 ⟨2,by decide⟩
def repaired := atSize 1 ⟨1,by decide⟩
def drift := atSize 1 ⟨0,by decide⟩

example (i : Fin 2) : ports (atSize 1 i) = [0,i] := rfl

example : ports before = [0,2] := rfl
example : ¬ 2 < 1+1 := by decide
example : ports repaired = [0,1] := rfl
example : ports drift ≠ ports repaired := by
  exact (by decide : ([0,0] : List (Fin 2)) ≠ [0,1])

/-- Double an open size, then supply the last address in that context. -/
def awaiting : Body (Σ k : Nat, Fin (2*k+1)) (fun p => Expr fork (Fin (2*p.1+1))) :=
  partialApply (build layout) (fun k => 2*k)

example : pull awaiting (fun k => ⟨k,Fin.last (2*k)⟩) =
    pull (build layout) (fun k => ⟨2*k,Fin.last (2*k)⟩) :=
  finish (build layout) (fun k => 2*k) (fun k => Fin.last (2*k))

end Examples.OpenContexts
