import Applications.Matroid.ColumnGeometry

/-! # Reduced binary incidence on individually labelled edges -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Graphic
open Set FieldPlucker
variable {E : Type*} {n : ℕ} (g : E → Fin (n+1) × Fin (n+1))
local notation "V" => Fin (n+1)

/-- Paths in the undirected graph using only the indicated labels. -/
def Reach (S : Set E) : V → V → Prop :=
  Relation.EqvGen (fun u v ↦ (u,v) ∈ g '' S)

def Connected (S : Set E) : Prop := ∀ u v, Reach g S u v

/-- Count trees as inclusion-minimal connected sets of edge IDs. -/
def Tree (S : Set E) : Prop := Minimal (Connected g) S

theorem Reach.lift {S : Set E} {R : V → V → Prop} (hr : Equivalence R)
    (he : ∀ e ∈ S, R (g e).1 (g e).2) {a b} (h : Reach g S a b) : R a b := by
  have := hr.isEquiv
  refine Relation.EqvGen.eqvGen_le ?_ a b h
  rintro u v ⟨e,he',huv⟩
  simpa [huv] using he e he'

theorem equivalence (S : Set E) : Equivalence (Reach g S) :=
  Relation.EqvGen.is_equivalence _

theorem edge {S : Set E} {e : E} (he : e ∈ S) : Reach g S (g e).1 (g e).2 :=
  Relation.EqvGen.rel _ _ ⟨e,he,rfl⟩

theorem tree_iff (S : Set E) : Tree g S ↔ Connected g S ∧
    ∀ e ∈ S, ¬ Reach g (S \ {e}) (g e).1 (g e).2 := by
  have mono : ∀ ⦃A B⦄, Connected g B → B ⊆ A → Connected g A :=
    fun A _ h hs a b ↦ Reach.lift g (equivalence g A) (fun _ he ↦ edge g (hs he)) (h a b)
  rw [Tree,minimal_iff_forall_sdiff_singleton mono]
  apply and_congr_right
  intro h
  refine forall_congr' fun e ↦ forall_congr' fun _ ↦ not_congr ⟨fun hc ↦ hc _ _,?_⟩
  intro he a b
  apply Reach.lift g (equivalence g _) _ (h a b)
  intro f hf
  by_cases hfe : f = e
  · exact hfe.symm ▸ he
  exact edge g ⟨hf,hfe⟩

/-- Delete vertex zero. All other vertices give coordinate vectors. -/
def point (a : V) (i : Fin n) : ZMod 2 := if i.succ = a then 1 else 0

def incidence (e : E) : Fin n → ZMod 2 := point (g e).1 - point (g e).2

private theorem point_zero : point (0 : V) = 0 := by ext; simp [point]

private theorem evaluate (f : V → ZMod 2) (hf : f 0 = 0) (a : V) :
    ∑ i, f i.succ * point a i = f a := by
  cases a using Fin.cases <;> simp [point,hf]

/-- The incidence difference of any two vertices is in the span exactly
when there is a path between them. A separating linear form is the
indicator of a component, shifted to vanish at the deleted vertex. -/
theorem mem_span_iff (S : Set E) (a b : V) :
    point a - point b ∈ Submodule.span (ZMod 2) (incidence g '' S) ↔ Reach g S a b := by
  classical
  let W := Submodule.span (ZMod 2) (incidence g '' S)
  constructor
  · intro h
    let c : V → ZMod 2 := fun v ↦ if Reach g S a v then 1 else 0
    let f := fun v ↦ c v - c 0
    have hf : f 0 = 0 := sub_self _
    have he (e) (he : e ∈ S) : f (g e).1 = f (g e).2 := by
      have hr := equivalence g S
      have hi : Reach g S a (g e).1 ↔ Reach g S a (g e).2 :=
        ⟨fun h' ↦ hr.trans h' (edge g he),fun h' ↦ hr.trans h' (hr.symm (edge g he))⟩
      simp [f,c,hi]
    have hz (x) (hx : x ∈ W) : ∑ i, f i.succ * x i = 0 := by
      induction hx using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨e,he',rfl⟩ := hm
        simp only [incidence,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,evaluate f hf,he e he',sub_self]
      | zero => simp
      | add _ _ _ _ ih ij => simp [mul_add,Finset.sum_add_distrib,ih,ij]
      | smul t x _ ih =>
        simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ t,← Finset.mul_sum,ih,mul_zero]
    have hh := hz _ h
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,evaluate f hf,sub_eq_zero,f,
      sub_left_inj] at hh
    by_contra hn
    simp [c,(equivalence g S).refl a,hn] at hh
  have hr : Equivalence (fun u v : V ↦ point u - point v ∈ W) := by
    refine ⟨fun u ↦ by simp,fun h ↦ ?_,fun h₁ h₂ ↦ ?_⟩
    · simpa using W.neg_mem h
    · simpa using W.add_mem h₁ h₂
  exact Reach.lift g hr fun _ he ↦ Submodule.subset_span (mem_image_of_mem _ he)

theorem span_eq_top_iff (S : Set E) :
    Submodule.span (ZMod 2) (incidence g '' S) = ⊤ ↔ Connected g S := by
  constructor
  · intro h a b
    rw [← mem_span_iff,h]
    trivial
  intro h
  have hp (a : V) : point a ∈ Submodule.span (ZMod 2) (incidence g '' S) := by
    simpa [point_zero] using (mem_span_iff g S a 0).mpr (h a 0)
  apply top_unique
  intro x _
  have he : x = ∑ i : Fin n, x i • point i.succ := by
    ext j
    simp [point,Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hp _)

theorem connected_iff_full [Fintype E] :
    Connected g univ ↔ ∃ b, minor (incidence g) b ≠ 0 := by
  refine ⟨fun h ↦ exists_minor_of_row_independent _ ?_,fun hv ↦ ?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    let c : V → ZMod 2 := Fin.cons 0 f
    have hc : c 0 = 0 := rfl
    have he (e) : c (g e).1 = c (g e).2 := by
      have hh : ∑ j, c j.succ * incidence g e j = 0 := by
        simpa [Finset.sum_apply,c] using congrFun hf e
      simpa only [incidence,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,evaluate c hc,
        sub_eq_zero] using hh
    exact (Reach.lift g (R := fun a b ↦ c a = c b)
      ⟨fun _ ↦ rfl,Eq.symm,Eq.trans⟩ (fun e _ ↦ he e) (h i.succ 0)).trans hc
  rw [← span_eq_top_iff,image_univ,span_columns _ hv]

variable [Fintype E] (hc : Connected g univ)

/-- The column matroid on edge IDs. -/
noncomputable def graphicMatroid :=
  columnMatroid (incidence g) ((connected_iff_full g).mp hc)

theorem spanning_iff (S : Set E) : (graphicMatroid g hc).Spanning S ↔ Connected g S := by
  have hg : (graphicMatroid g hc).E = univ := by simp [graphicMatroid,columnMatroid]
  rw [_root_.Matroid.spanning_iff_closure_eq (by rw [hg]; exact subset_univ _),
    hg,← span_eq_top_iff]
  constructor
  · intro h
    rw [← span_columns _ ((connected_iff_full g).mp hc)]
    refine le_antisymm (Submodule.span_mono (image_subset_range _ _)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨e,rfl⟩
    exact (column_closure _ ((connected_iff_full g).mp hc) S e).mp
      (show e ∈ (graphicMatroid g hc).closure S from h.symm ▸ mem_univ _)
  intro h
  ext e
  rw [graphicMatroid,column_closure,h]
  simp

theorem isBase_iff_tree (S : Set E) : (graphicMatroid g hc).IsBase S ↔ Tree g S := by
  rw [_root_.Matroid.isBase_iff_minimal_spanning,Tree,show
    (graphicMatroid g hc).Spanning = Connected g from funext fun T ↦ propext (spanning_iff g hc T)]

end Applications.Matroid.Graphic
