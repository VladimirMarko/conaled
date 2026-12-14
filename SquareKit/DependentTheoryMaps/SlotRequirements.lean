import SquareKit.DependentTheoryMaps.Positions
import SquareKit.DependentValueSubstitution

/-! Substitution at a given term can require less than a global value assignment. -/

namespace SquareKit.DependentTheoryMaps
namespace Positions
variable {S : Signature} {V W R : Type}

def Meets (D : Discipline S) (read : R → Prop) (σ : V → Expr S W) (l : List (V × R)) :=
  ∀ p ∈ l, D.Fits (read p.2) (σ p.1)

theorem meets_app (D : Discipline S) (read : R → Prop) (a : Labels S R)
    (σ : V → Expr S W) (r : R) (s : S.Symbol)
    (xs : (i : Fin (S.arity s)) → Expr S (Fin (S.binds s i) ⊕ V)) :
    Meets D read σ (uses a r (.app s xs)) ↔
      ∀ i, Meets D read (Expr.lift σ) (uses a (a s i) (xs i)) := by
  unfold Meets
  rw [uses,collect]
  constructor
  · rintro h i ⟨x|v,c⟩ hp
    · trivial
    · have image : D.Fits (read c) (σ v) := by
        apply h (v,c)
        refine List.mem_flatMap.mpr ⟨i,List.mem_finRange i,?_⟩
        rw [collect_eq]
        exact List.mem_flatMap.mpr ⟨_,hp,List.mem_singleton_self _⟩
      exact image.rename Sum.inr
  · rintro h p hp
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
    rw [collect_eq] at hi
    obtain ⟨⟨x|v,c⟩,hv,hp⟩ := List.mem_flatMap.mp hi
    · contradiction
    · simp only [under,List.mem_singleton] at hp
      subst p
      have e : D.Fits (read c) (Expr.rename (Sum.inr : W → Fin (S.binds s i) ⊕ W) (σ v)) :=
        h i _ hv
      exact e.reflect

theorem exact_subst (D : Discipline S) (a : Labels S R) (read : R → Prop)
    (tracks : ∀ s i, D.requiresValue s i = read (a s i)) (σ : V → Expr S W)
    (r : R) (t : Expr S V) :
    D.Fits (read r) (Expr.subst σ t) ↔ D.Fits (read r) t ∧ Meets D read σ (uses a r t) := by
  induction t generalizing W r with
  | var => simp [Meets,uses,collect,Expr.subst,Discipline.Fits]
  | app s xs ih =>
    rw [Expr.subst,Discipline.Fits,Discipline.Fits,meets_app]
    simp only [tracks,ih,forall_and]
    exact and_assoc.symm

theorem stages {Z : Type} (D : Discipline S) (a : Labels S R) (read : R → Prop)
    (tracks : ∀ s i, D.requiresValue s i = read (a s i)) (σ : V → Expr S W)
    (τ : W → Expr S Z) (r : R) (t : Expr S V) :
    D.Fits (read r) (Expr.subst τ (Expr.subst σ t)) ↔
      D.Fits (read r) t ∧ Meets D read σ (uses a r t) ∧
        Meets D read τ ((uses a r t).flatMap (fun p => uses a p.2 (σ p.1))) := by
  rw [exact_subst D a read tracks,exact_subst D a read tracks,uses_subst,and_assoc]

end Positions
end SquareKit.DependentTheoryMaps

namespace SquareKit.DependentTheoryMaps.Positions

variable {S : Signature} {D : Discipline S} {V W : Type} [DecidableEq V]

def requirement (l : List (V × Bool)) (v : V) : Option Bool :=
  if (v,true) ∈ l then some true
  else if (v,false) ∈ l then some false else none

def Accepts (D : Discipline S) (t : Expr S W) : Option Bool → Prop
  | none => True
  | some true => D.Fits True t
  | some false => D.Fits False t

theorem single (t : Expr S W) (l : List (V × Bool)) (v : V) :
    Accepts D t (requirement l v) ↔ ∀ b, (v,b) ∈ l → D.Fits (b = true) t := by
  unfold requirement
  split
  · rename_i h
    exact ⟨fun g _ _ => Discipline.Fits.relax g,fun g => (g true h).weaken (fun _ => rfl)⟩
  · rename_i no
    split
    · rename_i h
      refine ⟨?_,fun g => (g false h).weaken False.elim⟩
      rintro a (_|_) hx
      · exact Discipline.Fits.weaken a (by simp)
      · exact False.elim (no hx)
    · rename_i absent
      refine ⟨?_,fun _ => trivial⟩
      rintro _ (_|_) hx
      · exact False.elim (absent hx)
      · exact False.elim (no hx)

theorem all_slots (σ : V → Expr S W) (l : List (V × Bool)) :
    Meets D (· = true) σ l ↔ ∀ v, Accepts D (σ v) (requirement l v) := by
  simp only [single]
  exact ⟨fun h v b => h (v,b),fun h p => h p.1 p.2⟩

def replace (v : V) (u : Expr S V) (x : V) : Expr S V := if x = v then u else .var x

theorem replace_iff (a : Labels S Bool) (tracks : ∀ s i, D.requiresValue s i = (a s i = true))
    {b : Bool} {t : Expr S V} (h : D.Fits (b = true) t) (v : V) (u : Expr S V) :
    D.Fits (b = true) (Expr.subst (replace v u) t) ↔ Accepts D u (requirement (uses a b t) v) := by
  rw [exact_subst D a (· = true) tracks, all_slots, and_iff_right h]
  constructor
  · intro f
    simpa [replace] using f v
  · intro f x
    by_cases e : x = v
    · simpa [e,replace] using f
    · rw [single]
      simp [replace,e,Discipline.Fits]

end SquareKit.DependentTheoryMaps.Positions
