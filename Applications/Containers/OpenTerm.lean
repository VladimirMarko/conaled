import SquareKit.DependentTheoryMaps.Site
import SquareKit.DependentTheoryMaps.Support
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-! Named ports for the existing scoped syntax. Bound variables remain local.
An unrestricted substitution may identify or omit ports. -/
namespace Applications.Containers.OpenTerm
open SquareKit.DependentTheoryMaps
variable {S : Signature} {V W Z : Type}

def ports (t : Expr S V) : List V :=
  (Positions.uses (fun _ _ => ()) () t).map Prod.fst

def Exact (t : Expr S V) : Prop := (ports t).Nodup ∧ ∀ v, v ∈ ports t

theorem ports_subst (t : Expr S V) (σ : V → Expr S W) :
    ports (t.subst σ) = (ports t).flatMap (fun v => ports (σ v)) := by
  simp only [ports, Positions.uses_subst, List.map_flatMap, List.flatMap_map]

theorem ports_rename (t : Expr S V) (f : V → W) :
    ports (t.rename f) = (ports t).map f := by
  rw [← Expr.subst_vars, ports_subst]
  change (ports t).flatMap (fun v => [f v]) = _
  induction ports t <;> simp_all

/-- An exact term remains exact when the replacements partition the output
ports. Requiring disjointness also rules out sharing across replacements. -/
theorem Exact.subst {t : Expr S V} (h : Exact t) (σ : V → Expr S W)
    (single : ∀ i, (ports (σ i)).Nodup)
    (apart : ∀ i j, i ≠ j → (ports (σ i)).Disjoint (ports (σ j)))
    (all : ∀ z, ∃ i, z ∈ ports (σ i)) : Exact (t.subst σ) := by
  unfold Exact
  rw [ports_subst]
  refine ⟨List.nodup_flatMap.mpr ⟨fun i _ => single i,?_⟩,?_⟩
  · exact h.1.imp (fun {i j} e => apart i j e)
  · intro z
    obtain ⟨i,hi⟩ := all z
    exact List.mem_flatMap.mpr ⟨i,h.2 i,hi⟩

theorem Exact.exchange {t : Expr S V} (h : Exact t) (e : V ≃ W) : Exact (t.rename e) := by
  unfold Exact
  rw [ports_rename]
  exact ⟨h.1.map e.injective,fun w =>
    List.mem_map.mpr ⟨e.symm w,h.2 _,e.apply_symm_apply _⟩⟩

/-- Give the selected slot its own namespace. The other slots come from V. -/
def branch (u : Expr S W) : Option V → Expr S (V ⊕ W)
  | none => u.rename Sum.inr
  | some x => .var (.inl x)

def graft (t : Expr S (Option V)) (u : Expr S W) := t.subst (branch u)

theorem Exact.graft {t : Expr S (Option V)} {u : Expr S W}
    (h : Exact t) (k : Exact u) : Exact (OpenTerm.graft t u) := by
  apply h.subst
  · rintro (_ | x)
    · rw [branch,ports_rename]
      exact k.1.map Sum.inr_injective
    · exact List.nodup_singleton _
  · rintro (_ | x) (_ | y) e <;> try contradiction
    all_goals
      apply List.disjoint_left.mpr
      intro z
      simp only [branch,ports_rename,List.mem_map]
      simp [ports,Positions.uses,Positions.collect] at e ⊢
      grind
  · rintro (x | y)
    · exact ⟨some x,List.mem_cons_self⟩
    · refine ⟨none,?_⟩
      rw [branch,ports_rename]
      exact List.mem_map.mpr ⟨y,k.2 y,rfl⟩

theorem arity [Fintype V] [Fintype W] :
    Fintype.card (V ⊕ W) = Fintype.card (Option V) + Fintype.card W - 1 := by
  rw [Fintype.card_sum,Fintype.card_option]
  omega

/-- Applying all remaining ports after a graft is nested substitution.
It covers open as well as closed arguments, under binders. -/
theorem apply_graft (t : Expr S (Option V)) (u : Expr S W)
    (f : V → Expr S Z) (g : W → Expr S Z) :
    (graft t u).subst (Sum.elim f g) = t.subst (fun i => i.elim (u.subst g) f) := by
  rw [graft, Expr.subst_comp]
  congr 1
  funext i
  cases i with
  | some => rfl
  | none => rw [branch,Expr.subst_rename]; rfl

theorem graft_unit (t : Expr S (Option V)) :
    (graft t (.var ())).rename (Sum.elim some (fun _ => none)) = t := by
  rw [graft,Expr.rename_subst]
  convert Expr.subst_id t using 2
  funext i
  cases i <;> rfl


theorem unit_graft (u : Expr S W) :
    (graft (.var (none : Option Empty)) u).rename (Sum.elim Empty.elim id) = u := by
  change Expr.rename _ (Expr.rename Sum.inr u) = _
  rw [Expr.rename_comp]
  exact Expr.rename_id u

theorem graft_exchange {U : Type} (t : Expr S (Option V)) (u : Expr S W) (e : V ≃ Z) (d : W ≃ U) :
    (graft t u).rename (Sum.map e d) = graft (t.rename (Option.map e)) (u.rename d) := by
  rw [graft,graft,Expr.rename_subst,Expr.subst_rename]
  congr 1
  funext i
  cases i with
  | some => rfl
  | none => simp only [Function.comp_apply,Option.map_none,branch,Expr.rename_comp]; rfl

/-- Graft into the inner term before or after installing it in the outer
one. Both routes tag the final ports as V ⊕ (W ⊕ Z). -/
theorem graft_assoc (t : Expr S (Option V)) (u : Expr S (Option W)) (v : Expr S Z) :
    (graft t u).subst (Sum.elim (fun i => .var (.inl i))
      (fun j => (branch v j).rename Sum.inr)) = graft t (graft u v) := by
  rw [apply_graft, graft, graft]
  congr 1
  funext i
  cases i with
  | some => rfl
  | none => simp [branch,Expr.rename_subst]

/-- Abstract a specific free occurrence. Other occurrences of x remain
available as ordinary parameters. -/
def abstractAt {t : Expr S V} {x : V} (p : Site S t x) : Expr S (Option V) :=
  (p.rename some).edit none

def install (t : Expr S (Option V)) (u : Expr S V) :=
  t.subst (fun i => i.elim u Expr.var)

private theorem edit_retract {t : Expr S V} {x : V} (p : Site S t x)
    (g : V → W) (f : W → V) (h : ∀ x, f (g x) = x) (z : W) :
    Expr.rename f ((p.rename g).edit z) = p.edit (f z) := by
  induction p generalizing W with
  | here => rfl
  | @child V s xs x i p ih =>
    simp only [Site.rename, Site.edit, Expr.rename]
    congr 1
    funext j
    by_cases e : j = i
    · subst j
      rw [Function.update_self, Function.update_self]
      exact ih (Sum.map id g) (Sum.map id f) (by intro a; cases a <;> simp [h]) (.inr z)
    · rw [Function.update_of_ne e, Function.update_of_ne e, Expr.rename_comp]
      have hh : (Sum.map (id : Fin (S.binds s j) → _) f) ∘ Sum.map id g = id := by
        funext a
        cases a <;> simp [h]
      rw [hh, Expr.rename_id]

theorem install_var {t : Expr S V} {x : V} (p : Site S t x) (y : V) :
    install (abstractAt p) (.var y) = p.edit y := by
  let f := fun i : Option V => i.getD y
  have e : (fun i : Option V => i.elim (Expr.var (S := S) y) Expr.var) =
      fun i => Expr.var (f i) := by funext i; cases i <;> rfl
  rw [install,e,Expr.subst_vars,abstractAt]
  exact edit_retract p some f (fun _ => rfl) none

theorem restore {t : Expr S V} {x : V} (p : Site S t x) :
    install (abstractAt p) (.var x) = t := (install_var p x).trans p.restore

theorem once {t : Expr S V} {x : V} (p : Site S t x) :
    (ports (abstractAt p)).countP Option.isNone = 1 := by
  obtain ⟨l,b,r,h,k⟩ := (p.rename some).uses_edit (fun _ _ => ()) ()
  have a : (ports (t.rename some)).countP Option.isNone = 0 := by
    simp [ports_rename,List.countP_map,Function.comp_def]
  simp [ports,h,List.countP_map] at a
  simp [ports,abstractAt,k,List.countP_map]
  rw [show List.countP (Option.isNone ∘ Prod.fst) l = 0 by simpa using a.1,
    show List.countP (Option.isNone ∘ Prod.fst) r = 0 by simpa using a.2]

/-- Arbitrary installation splices one block of uses at the selected
address. The same prefix and suffix work for every argument. -/
theorem splice {t : Expr S V} {x : V} (p : Site S t x) :
    ∃ l r, ports t = l ++ x :: r ∧
      ∀ u, ports (install (abstractAt p) u) = l ++ ports u ++ r := by
  obtain ⟨l,b,r,h,k⟩ := (p.rename some).uses_edit (fun _ _ => ()) ()
  have a : (ports t).map some = l.map Prod.fst ++ some x :: r.map Prod.fst := by
    rw [← ports_rename]
    simp [ports,h]
  obtain ⟨s,q,eq,hl,hq⟩ := List.map_eq_append_iff.mp a
  cases q with
  | nil => simp at hq
  | cons y q =>
    simp at hq
    obtain ⟨rfl,hr⟩ := hq
    refine ⟨s,q,eq,fun u => ?_⟩
    rw [install,ports_subst]
    have ha : ports (abstractAt p) = s.map some ++ none :: q.map some := by
      simp [ports,abstractAt,k,hl,hr]
    rw [ha,List.flatMap_append,List.flatMap_cons,List.flatMap_map,List.flatMap_map]
    simp [ports,Positions.uses,Positions.collect]

end Applications.Containers.OpenTerm
