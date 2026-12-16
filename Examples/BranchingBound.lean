import Examples.BranchingAgreement
import Examples.BranchingSearch

/-! A common near-unanimity term gives an effective inspection bound. -/
namespace Branching
open SquareKit.Author SquareKit.DependentTheoryMaps
open SquareKit.DependentPairJudgments.Contextual

set_option autoImplicit false
set_option warningAsError true

variable {V A B I X : Type} {k n q : Nat}
variable (a : Model I A) (b : Model I B)

def under (e : X → V → A × B) (x : X × A × B) : Extended 1 V → A × B :=
  Sum.elim (fun _ => x.2) (e x.1)

def lower (e : X → V → A × B) (x : X) : Extended 0 V → A × B :=
  Sum.elim Fin.elim0 (e x)

theorem lower_eq (e : X → V → A × B) (x : X) (t : Term I (Extended 0 V)) :
    sample a b (lower e) t x =
      (a.eval (Sum.elim Fin.elim0 (Prod.fst ∘ e x)) t,
       b.eval (Sum.elim Fin.elim0 (Prod.snd ∘ e x)) t) := by
  apply Prod.ext
  · apply congrArg (fun r => a.eval r t)
    funext i
    cases i with
    | inl j => exact j.elim0
    | inr => rfl
  · apply congrArg (fun r => b.eval r t)
    funext i
    cases i with
    | inl j => exact j.elim0
    | inr => rfl

variable [Fintype A] [Fintype B]

def gap (k q : Nat) (A B : Type) [Fintype A] [Fintype B] :=
  q * (Fintype.card (Fin k × A × B) - k) + 1

end Branching

namespace Branching
open SquareKit.Author SquareKit.DependentTheoryMaps

set_option autoImplicit false
set_option warningAsError true

variable {V A B I : Type} {k q : Nat}
variable (a : Model I A) (b : Model I B)

abbrev Column (k : Nat) (A B : Type) := Fin k → A × B

def rows (e : Fin k → V → A × B) : Set (Column k A B) := Set.range fun x i => e i x

def project (z : Fin k × A × B → A × B) : Column k A B := fun i =>
  (a.inspect fun x => (z (i,x,b.inspect id)).1,
   b.inspect fun y => (z (i,a.inspect id,y)).2)

theorem project_sample (e : Fin k → V → A × B) (t : Term I (Extended 1 V)) :
    project a b (sample a b (under e) t) = sample a b e (bindOne t) := by
  funext i
  apply Prod.ext
  · apply congrArg a.inspect
    funext x
    apply congrArg (fun r => a.eval r t)
    funext v
    cases v <;> rfl
  · apply congrArg b.inspect
    funext y
    apply congrArg (fun r => b.eval r t)
    funext v
    cases v <;> rfl

def expand (s : Set (Column k A B)) (p : Fin k → Fin k × A × B) :=
  Insert.insert (fun i => (p i).2) ((fun r i => r (p i).1) '' s)

theorem expanded (e : Fin k → V → A × B) (p : Fin k → Fin k × A × B) :
    rows (under e ∘ p) = expand (rows e) p := by
  ext c
  constructor
  · rintro ⟨v,rfl⟩
    cases v with
    | inl => exact .inl rfl
    | inr x => exact .inr ⟨_,⟨x,rfl⟩,rfl⟩
  · rintro (rfl | ⟨_,⟨v,rfl⟩,rfl⟩)
    · exact ⟨.inl 0,rfl⟩
    · exact ⟨.inr v,rfl⟩

inductive Generated (k : Nat) : Fact A B k → Prop
  | var {s c} : c ∈ s → Generated k (s,c)
  | change {s c} (j : I) : Generated k (s,c) →
      Generated k (s, fun i => (a.change j (c i).1,b.change j (c i).2))
  | pair {s c f} : Generated k (s,c) → Generated k (s,f) →
      Generated k (s, fun i => (a.combine (c i).1 (f i).1,b.combine (c i).2 (f i).2))
  | bind {s} (z : Fin k × A × B → A × B)
      (tests : ∀ p : Fin k → Fin k × A × B, Generated k (expand s p,z ∘ p)) :
      Generated k (s,project a b z)

theorem rows_lower (e : Fin k → V → A × B) : rows (lower e) = rows e := by
  ext c
  constructor
  · rintro ⟨v,rfl⟩
    cases v with
    | inl j => exact j.elim0
    | inr x => exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨.inr x,rfl⟩

theorem generate (e : Fin k → V → A × B) (t : Term I V) :
    Generated a b k (rows e,sample a b e t) := by
  induction t with
  | var v => exact .var ⟨v,rfl⟩
  | @app V s xs ih =>
    cases s with
    | inspect =>
      let w : Term I (Extended 1 V) := xs (0 : Fin 1)
      change Generated a b k (rows e,sample a b e (bindOne w))
      rw [← project_sample]
      apply Generated.bind
      intro p
      rw [← expanded]
      exact ih (0 : Fin 1) (under e ∘ p)
    | change j =>
      have h := (ih (0 : Fin 1) (lower e)).change j
      erw [rows_lower] at h
      erw [show ∀ u : Term I (Extended 0 V), sample a b (lower e) u = _ from
        fun u => funext fun i => lower_eq a b e i u] at h
      exact h
    | binary =>
      have h := (ih (0 : Fin 2) (lower e)).pair (ih (1 : Fin 2) (lower e))
      erw [rows_lower] at h
      erw [show ∀ u : Term I (Extended 0 V), sample a b (lower e) u = _ from
        fun u => funext fun i => lower_eq a b e i u] at h
      erw [show ∀ u : Term I (Extended 0 V), sample a b (lower e) u = _ from
        fun u => funext fun i => lower_eq a b e i u] at h
      exact h

end Branching

namespace Branching
open SquareKit.Author SquareKit.DependentTheoryMaps
open SquareKit.DependentPairJudgments.Contextual

set_option autoImplicit false
set_option warningAsError true

variable {V A B I : Type} {k q n : Nat}
variable (a : Model I A) (b : Model I B)

theorem sample_change (e : Fin k → V → A × B) (t : Term I V) (j : I) :
    sample a b e (change j t) =
      fun i => (a.change j (sample a b e t i).1,b.change j (sample a b e t i).2) := by
  let g : Env A B (Fin k) (Fin k) V := fun v => (fun i => (e i v).1,fun i => (e i v).2)
  exact congrArg (fun r => fun i => (r.1 i,r.2 i)) (read_change a b g j t)

theorem sample_pair (e : Fin k → V → A × B) (t u : Term I V) :
    sample a b e (branch t u) = fun i =>
      (a.combine (sample a b e t i).1 (sample a b e u i).1,
       b.combine (sample a b e t i).2 (sample a b e u i).2) := by
  let g : Env A B (Fin k) (Fin k) V := fun v => (fun i => (e i v).1,fun i => (e i v).2)
  exact congrArg (fun r => fun i => (r.1 i,r.2 i)) (read_branch a b g t u)

theorem sound [Fintype A] [Fintype B] (hk : 1 ≤ k)
    (m : Term I (Fin (k+1))) (hm : Joint a b m) (depth : Fits q m)
    (stable : facts a b k (n + gap k q A B) ⊆ facts a b k n)
    {z : Fact A B k} (h : Generated a b k z) : z ∈ facts a b k n := by
  induction h with
  | var mem => exact ⟨.var ⟨_,mem⟩,by simp [Fits],rfl⟩
  | change j _ ih =>
    obtain ⟨t,ht,et⟩ := ih
    exact ⟨change j t,fits_change j ht,(sample_change a b _ t j).trans (by rw [et])⟩
  | pair _ _ ih jh =>
    obtain ⟨t,ht,et⟩ := ih
    obtain ⟨u,hu,eu⟩ := jh
    exact ⟨branch t u,fits_branch ht hu,(sample_pair a b _ t u).trans (by rw [et,eu])⟩
  | @bind s z _ ih =>
    let e : Fin k → s → A × B := fun i v => v.val i
    have he : rows e = s := by
      ext c
      exact ⟨by rintro ⟨v,rfl⟩; exact v.property,fun h => ⟨⟨c,h⟩,rfl⟩⟩
    have : Nonempty (Fin k × A × B) := ⟨⟨0,hk⟩,a.inspect id,b.inspect id⟩
    have localize (p : Fin k → Fin k × A × B) :=
      (mem_facts a b (n := n) (under e ∘ p) (z ∘ p)).mp (by
        change (rows (under e ∘ p),_) ∈ _
        rw [expanded,he]
        exact ih p)
    obtain ⟨t,ht,eq⟩ := paste a b m hk hm depth (under e) z localize
    apply stable
    rw [gap,← Nat.add_assoc]
    exact ⟨bindOne t,fits_bind ht,(project_sample a b e t).symm.trans (congrArg _ eq)⟩

end Branching

namespace Branching
set_option autoImplicit false
set_option warningAsError true

variable {A B I : Type} {k q : Nat}
variable (a : Model I A) (b : Model I B)
variable [Fintype A] [Fintype B]

def bound (k q : Nat) (A B : Type) [Fintype A] [Fintype B] :=
  let r := (Fintype.card A * Fintype.card B)^k
  2^r * r * gap k q A B

theorem joint_cutoff (R : A → B → Prop) (hk : 1 ≤ k)
    (m : Term I (Fin (k+1))) (hm : Joint a b m) (depth : Fits q m) :
    Preserves R a b (bound k q A B) ↔ AllDepths R a b := by
  classical
  refine ⟨?_,fun h V ρ τ rel t _ => h V ρ τ rel t⟩
  intro h V ρ τ rel t
  have mono : Monotone (facts a b k) := by
    intro i j le z
    rintro ⟨u,hu,g⟩
    exact ⟨u,weaken hu le,g⟩
  obtain ⟨n,le,stable⟩ := plateau _ mono (gap k q A B)
  have cap : n ≤ bound k q A B := by
    simpa only [Fact,Fintype.card_prod,Fintype.card_set,Fintype.card_fun,
      Fintype.card_fin,bound] using le
  let e : Fin k → V → A × B := fun _ v => (ρ v,τ v)
  obtain ⟨u,hu,eq⟩ := (mem_facts a b e _).mp
    (sound a b hk m hm depth stable (generate a b e t))
  have ok := h V ρ τ rel u (weaken hu cap)
  have out := congrFun eq ⟨0,hk⟩
  change (a.eval ρ u,b.eval τ u) = (a.eval ρ t,b.eval τ t) at out
  exact (congrArg (fun x : A × B => R x.1 x.2) out).mp ok

theorem decision [DecidableEq A] [DecidableEq B] (R : A → B → Prop) [DecidableRel R]
    (hk : 1 ≤ k) (m : Term I (Fin (k+1))) (hm : Joint a b m) (depth : Fits q m)
    (os : List I) (vs : List (Inputs R)) (all : ∀ i, i ∈ os) (hv : ∀ v, v ∈ vs) :
    search R a b os vs (bound k q A B) = none ↔ AllDepths R a b :=
  (pass_iff R a b os vs _ all hv).trans (joint_cutoff a b R hk m hm depth)

end Branching
