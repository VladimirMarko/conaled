import Applications.AD.Smooth
import Applications.AD.ScalarTerm
import Applications.AD.Occurrence

/-! Differentiation before and after identifying equal names. -/
namespace Applications.AD.Scalar
open Applications.Containers.OpenTerm HoleSensitivity
noncomputable section
variable {V W E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def realOps : Ops ℝ := ⟨(· + ·),(· * ·),fun x => x * x,fun x f => f x⟩

open scoped ContDiff

abbrev SmoothMap (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {f : DMap E ℝ // ContDiff ℝ ∞ f.primal}

def maps : Ops (SmoothMap E) where
  add f g := ⟨f.1.add g.1,f.2.add g.2⟩
  mul f g := ⟨f.1.mul g.1,f.2.mul g.2⟩
  square f := ⟨f.1.mul f.1,f.2.mul f.2⟩
  bind x f := f x

theorem point (x : E) : Model maps realOps (fun f => f.1.primal x) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

abbrev Addr (t : Term V) := Fin (ports t).length

private def zeroMap : SmoothMap E := ⟨DMap.constant 0,contDiff_const⟩

private def coordinate (t : Term V) (i : Addr t) : SmoothMap (Addr t → ℝ) :=
  ⟨DMap.linear (ContinuousLinearMap.proj i),ContinuousLinearMap.contDiff _⟩

def smoothConsumer (t : Term V) : SmoothMap (Addr t → ℝ) :=
  (eval (stream maps) t (fun _ => next zeroMap) (List.ofFn (coordinate t))).1

def consumer (t : Term V) : DMap (Addr t → ℝ) ℝ := (smoothConsumer t).1

theorem smooth_consumer (t : Term V) : ContDiff ℝ ∞ (consumer t).primal := (smoothConsumer t).2

theorem independent (t : Term V) (z : Addr t → ℝ) :
    (consumer t).primal z =
      (eval (stream realOps) t (fun _ => next 0) (List.ofFn z)).1 := by
  have h := simulate (point z) t (fun _ => next zeroMap) (fun _ => next 0)
    (fun _ xs => by cases xs <;> rfl) (List.ofFn (coordinate t))
  rw [List.map_ofFn] at h
  exact (congrArg Prod.fst h).symm

theorem factor (t : Term V) (x : V → ℝ) :
    (consumer t).primal (x ∘ (ports t).get) = eval realOps t x := by
  have m : Model realOps realOps id :=
    ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  obtain ⟨z,h,e⟩ := read_values m t 0 x []
  rw [independent,← List.map_ofFn,List.ofFn_get]
  rw [List.append_nil] at h
  rw [h]
  exact e

variable [Fintype V] [Fintype W]

def tie {I : Type} [Fintype I] (a : I → V) (f : DMap (I → ℝ) ℝ) : DMap (V → ℝ) ℝ :=
  f.comp (DMap.linear (Occurrence.wire a))

theorem tie_id (f : DMap (V → ℝ) ℝ) : tie id f = f :=
  DMap.ext (fun _ => rfl)

theorem tie_comp {I : Type} [Fintype I] (a : I → V) (b : V → W)
    (f : DMap (I → ℝ) ℝ) : tie b (tie a f) = tie (b ∘ a) f :=
  DMap.ext (fun _ => rfl)

def compile (t : Term V) : DMap (V → ℝ) ℝ :=
  tie (ports t).get (consumer t)

theorem smooth (t : Term V) : ContDiff ℝ ∞ (compile t).primal :=
  (smooth_consumer t).comp (Occurrence.wire (E := ℝ) (ports t).get).contDiff

theorem correct (t : Term V) (x : V → ℝ) :
    (compile t).primal x = eval realOps t x := factor t x

def weightAt (t : Term V) (x : V → ℝ) (i : Addr t) : ℝ :=
  fderiv ℝ (restrictAt (consumer t) (x ∘ (ports t).get) i).primal (x ((ports t).get i)) 1

theorem contributions (t : Term V) (x v : V → ℝ) :
    (compile t).derivative x v = ∑ i, weightAt t x i * v ((ports t).get i) := by
  rw [DMap.derivative_eq_fderiv]
  refine (Occurrence.shared (consumer t) (ports t).get x v).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  unfold weightAt
  rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

theorem fiber [DecidableEq V] (t : Term V) (x : V → ℝ) (z : V) :
    (compile t).derivative x (Pi.single z 1) =
      ∑ i ∈ Finset.univ.filter (fun i => (ports t).get i = z), weightAt t x i := by
  rw [DMap.derivative_eq_fderiv]
  refine (Occurrence.selected t (consumer t) x z 1).trans ?_
  apply Finset.sum_congr rfl
  intro i hi
  unfold weightAt
  rw [(Finset.mem_filter.mp hi).2]

theorem compile_rename (t : Term V) (a : V → W) :
    compile (t.rename a) = tie a (compile t) := by
  apply DMap.ext
  intro x
  rw [correct,rename]
  exact (correct t (x ∘ a)).symm

abbrev Path (t : Term V) (σ : V → Term W) :=
  Σ i : Addr t, Addr (σ ((ports t).get i))

def order (t : Term V) (σ : V → Term W) : List (Path t σ) :=
  (List.ofFn fun i : Addr t =>
    List.ofFn (fun j => (⟨i,j⟩ : Path t σ))).flatten

def label (t : Term V) (σ : V → Term W) (p : Path t σ) : W :=
  (ports (σ ((ports t).get p.1))).get p.2

section
omit [Fintype V] [Fintype W]

theorem labels (t : Term V) (σ : V → Term W) :
    (order t σ).map (label t σ) = ports (t.subst σ) := by
  rw [order,List.map_flatten,List.map_ofFn,ports_subst,List.flatMap_def]
  simp only [Function.comp_def,List.map_ofFn,label,List.ofFn_get]
  exact congrArg List.flatten (List.ofFn_getElem_eq_map (ports t) (fun v => ports (σ v)))

theorem unique (t : Term V) (σ : V → Term W) :
    Function.Bijective (order t σ).get := by
  constructor
  · apply List.nodup_iff_injective_get.mp
    rw [order,List.nodup_flatten]
    constructor
    · intro l h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      rw [List.nodup_ofFn]
      intro j k e
      simpa using e
    · rw [List.pairwise_ofFn]
      intro i j h
      apply List.disjoint_left.mpr
      intro p u v
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp u
      obtain ⟨b,e⟩ := List.mem_ofFn.mp v
      exact (ne_of_lt h) (congrArg Sigma.fst e.symm)
  · rintro ⟨i,j⟩
    apply List.mem_iff_get.mp
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩


def address (t : Term V) (σ : V → Term W) : Addr (t.subst σ) ≃ Path t σ :=
  (finCongr (show (ports (t.subst σ)).length = (order t σ).length by
    rw [← labels,List.length_map])).trans (Equiv.ofBijective _ (unique t σ))

theorem enumerate (t : Term V) (σ : V → Term W) :
    List.ofFn (address t σ) = order t σ := by
  exact (List.ofFn_congr (show (order t σ).length = (ports (t.subst σ)).length by
    rw [← labels,List.length_map]) (order t σ).get).symm.trans (List.ofFn_get _)

theorem name (t : Term V) (σ : V → Term W) :
    label t σ ∘ address t σ = (ports (t.subst σ)).get := by
  apply List.ofFn_injective
  rw [← List.map_ofFn,enumerate,labels,List.ofFn_get]

private theorem scan_blocks (l : List V) (σ : V → Term W)
    (z : (i : Fin l.length) → Addr (σ (l.get i)) → ℝ) (tail : List ℝ) :
    scan (fun v => eval (stream realOps) (σ v) (fun _ => next 0)) l
        ((List.ofFn (fun i => List.ofFn (z i))).flatten ++ tail) =
      (List.ofFn (fun i => (consumer (σ (l.get i))).primal (z i)),tail) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.append_assoc,List.ofFn_succ,scan]
    rw [suffix realOps (σ v) 0 (List.ofFn (z 0)) _ List.length_ofFn]
    simp only [independent]
    have e := ih (fun i => z i.succ)
    simp only [independent] at e
    rw [e]
    rfl

theorem independent_subst (t : Term V) (σ : V → Term W) (z : Path t σ → ℝ) :
    (consumer (t.subst σ)).primal (z ∘ address t σ) =
      (consumer t).primal (fun i =>
        (consumer (σ ((ports t).get i))).primal (fun j => z ⟨i,j⟩)) := by
  rw [independent,← List.map_ofFn,enumerate,order,List.map_flatten,List.map_ofFn]
  simp only [Function.comp_def,List.map_ofFn]
  have e := scan_blocks (ports t) σ (fun i j => z ⟨i,j⟩) []
  rw [List.append_nil] at e
  have h := (fusion_subst realOps t σ 0 ((order t σ).map z)).2 []
  simp only [order,List.map_flatten,List.map_ofFn,Function.comp_def] at h
  rw [e,List.append_nil] at h
  rw [independent]
  exact (congrArg Prod.fst h).symm


open Applications.Containers

section
variable {I K : Type} {J : I → Type} [Fintype I] [Fintype K] [∀ i, Fintype (J i)]

def gather (g : ∀ i, DMap (J i → ℝ) ℝ) (z : (Σ i, J i) → ℝ) (i : I) : ℝ :=
  (g i).primal (fun j => z ⟨i,j⟩)

/-- Restriction along a single address of a substitution is composition
of the two restrictions, at arbitrary off-diagonal values. -/
theorem restrict_comp (e : K ≃ Σ i, J i) (h : DMap (K → ℝ) ℝ)
    (f : DMap (I → ℝ) ℝ) (g : ∀ i, DMap (J i → ℝ) ℝ)
    (law : ∀ z, h.primal (z ∘ e) = f.primal (gather g z))
    (z : (Σ i, J i) → ℝ) (i : I) (j : J i) :
    restrictAt h (z ∘ e) (e.symm ⟨i,j⟩) =
      (restrictAt f (gather g z) i).comp
        (restrictAt (g i) (fun k => z ⟨i,k⟩) j) := by
  apply DMap.ext
  intro u
  let a := (⟨i,j⟩ : Σ i, J i)
  let z' := fill (freeze z a) u
  have changeOne : fill (freeze (z ∘ e) (e.symm a)) u = z' ∘ e := by
    funext k
    by_cases hk : k = e.symm a
    · subst k
      rw [Function.comp_apply,Equiv.apply_symm_apply]
      exact (at_hole _ _).trans (at_hole (freeze z a) u).symm
    · exact (away _ _ k hk).trans
        (away (freeze z a) _ (e k) (fun he => hk (e.eq_symm_apply.mpr he))).symm
  change h.primal (fill (freeze (z ∘ e) (e.symm a)) u) =
    f.primal (fill (freeze (gather g z) i)
      ((g i).primal (fill (freeze (fun k => z ⟨i,k⟩) j) u)))
  rw [changeOne,law]
  congr 1
  funext b
  by_cases hb : b = i
  · subst b
    refine Eq.trans ?_ (at_hole (freeze (gather g z) i) _).symm
    unfold gather
    congr 1
    funext k
    by_cases hk : k = j
    · subst k
      exact (at_hole (freeze z a) _).trans (at_hole _ _).symm
    · exact (away (freeze z a) _ ⟨i,k⟩ (by simpa [a,freeze] using hk)).trans
        (away (freeze (fun k => z ⟨i,k⟩) j) _ k hk).symm
  · refine Eq.trans ?_ (away (freeze (gather g z) i) _ b hb).symm
    change (g b).primal _ = (g b).primal (fun k => z ⟨b,k⟩)
    congr 1
    funext k
    exact away (freeze z a) u ⟨b,k⟩ (fun he => hb (congrArg Sigma.fst he))

def slope (f : DMap (I → ℝ) ℝ) (x : I → ℝ) (i : I) :=
  (restrictAt f x i).derivative (x i) 1

theorem slope_comp (e : K ≃ Σ i, J i) (h : DMap (K → ℝ) ℝ)
    (f : DMap (I → ℝ) ℝ) (g : ∀ i, DMap (J i → ℝ) ℝ)
    (law : ∀ z, h.primal (z ∘ e) = f.primal (gather g z))
    (z : (Σ i, J i) → ℝ) (i : I) (j : J i) :
    slope h (z ∘ e) (e.symm ⟨i,j⟩) =
      slope f (gather g z) i * slope (g i) (fun k => z ⟨i,k⟩) j := by
  unfold slope
  rw [restrict_comp e h f g law z i j,Function.comp_apply,Equiv.apply_symm_apply]
  let y := fun k => z ⟨i,k⟩
  have a : (restrictAt (g i) y j).primal (y j) = gather g z i :=
    congrArg (g i).primal (HoleSensitivity.restore y j)
  change (restrictAt f (gather g z) i).derivative ((restrictAt (g i) y j).primal (y j))
    ((restrictAt (g i) y j).derivative (y j) 1) = _
  rw [a,mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

end

/-- Each independent block may now read from the same environment.
Names can coincide within a block or across different blocks. -/
theorem tie_blocks {n : Nat} {K : Type} {J : Fin n → Type}
    [Fintype K] [∀ i, Fintype (J i)] {A : Type} [Fintype A]
    (e : K ≃ Σ i, J i) (h : DMap (K → ℝ) ℝ)
    (f : DMap (Fin n → ℝ) ℝ) (g : ∀ i, DMap (J i → ℝ) ℝ)
    (law : ∀ z, h.primal (z ∘ e) = f.primal (gather g z))
    (a : (Σ i, J i) → A) :
    tie (a ∘ e) h = f.comp (DMap.tuple (fun i => tie (fun j => a ⟨i,j⟩) (g i))) :=
  DMap.ext (fun x => law (x ∘ a))

theorem weight_subst (t : Term V) (σ : V → Term W) (x : W → ℝ)
    (i : Addr t) (j : Addr (σ ((ports t).get i))) :
    weightAt (t.subst σ) x ((address t σ).symm ⟨i,j⟩) =
      weightAt t (fun v => eval realOps (σ v) x) i * weightAt (σ ((ports t).get i)) x j := by
  let g := fun i => consumer (σ ((ports t).get i))
  let z := x ∘ label t σ
  have h := slope_comp (address t σ) (consumer (t.subst σ)) (consumer t) g
    (independent_subst t σ) z i j
  have a : z ∘ address t σ = x ∘ (ports (t.subst σ)).get := by
    rw [← name]; rfl
  have b : gather g z = (fun v => eval realOps (σ v) x) ∘ (ports t).get :=
    funext (fun _ => factor _ _)
  rw [a,b] at h
  simp only [weightAt,← DMap.derivative_eq_fderiv]
  exact h

end

/- The outer carrier need not be finite. Only its used ports are read. -/
omit [Fintype V] in
theorem compile_subst (t : Term V) (σ : V → Term W) :
    compile (t.subst σ) = (consumer t).comp
      (DMap.tuple (fun i => compile (σ ((ports t).get i)))) := by
  unfold compile
  rw [← name]
  exact tie_blocks (address t σ) _ _ (fun i => consumer (σ ((ports t).get i)))
    (independent_subst t σ) (label t σ)

omit [Fintype V] in
theorem path_sum (t : Term V) (σ : V → Term W) (x v : W → ℝ) :
    (compile (t.subst σ)).derivative x v =
      ∑ i, ∑ j : Addr (σ ((ports t).get i)),
        weightAt t (fun a => eval realOps (σ a) x) i *
          (weightAt (σ ((ports t).get i)) x j * v ((ports (σ ((ports t).get i))).get j)) := by
  rw [contributions,← (address t σ).symm.sum_comp,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [weight_subst,mul_assoc,← name,Function.comp_apply,Equiv.apply_symm_apply]
  rfl


def inlineArg (a : Term V) : Fin 1 ⊕ V → Term V :=
  Sum.elim (fun _ => a) SquareKit.DependentTheoryMaps.Expr.var

theorem beta (a : Term V) (b : Term (Fin 1 ⊕ V)) :
    compile (letE a b) = compile (b.subst (inlineArg a)) := by
  apply DMap.ext
  intro x
  rw [correct,correct,eval_let,subst]
  change eval realOps b (push x (eval realOps a x)) = _
  congr 1
  funext i
  cases i <;> rfl

theorem compile_var (i : V) :
    compile (.var i) = DMap.linear (ContinuousLinearMap.proj i) := by
  apply DMap.ext
  exact fun x => correct (.var i) x

/-- One tangent for the definition, shared by all bound uses. -/
theorem let_rule (a : Term V) (b : Term (Fin 1 ⊕ V)) (x v : V → ℝ) :
    (compile (letE a b)).derivative x v =
      (compile b).derivative (push x (eval realOps a x)) (push v ((compile a).derivative x v)) := by
  rw [beta,compile_subst]
  let args := DMap.tuple (fun i => compile (inlineArg a ((ports b).get i)))
  have p : args.primal x = push x (eval realOps a x) ∘ (ports b).get := by
    funext i
    change (compile (inlineArg a ((ports b).get i))).primal x = _
    rw [correct,Function.comp_apply]
    cases (ports b).get i <;> rfl
  have q : args.derivative x v = push v ((compile a).derivative x v) ∘ (ports b).get := by
    funext i
    change (compile (inlineArg a ((ports b).get i))).derivative x v = _
    rw [Function.comp_apply]
    cases (ports b).get i with
    | inl => rfl
    | inr j =>
      change (compile (.var j)).derivative x v = _
      rw [compile_var]
      rfl
  change (consumer b).derivative (args.primal x) (args.derivative x v) = _
  rw [p,q]
  rfl

end

noncomputable section
variable {I V : Type} [Fintype I] [Fintype V]

/-- Identifying names reflects equality of all independent consumers
precisely when there is no repeated name. Unused names are harmless. -/
theorem faithful (a : I → V) :
    Function.Injective (tie a) ↔ Function.Injective a := by
  classical
  constructor
  · intro h i j e
    let pr := fun k : I => (DMap.linear (ContinuousLinearMap.proj k) : DMap (I → ℝ) ℝ)
    have eq : pr i = pr j := by
      apply h
      apply DMap.ext
      intro x
      exact congrArg x e
    by_contra ne
    have c : (Pi.single i 1 : I → ℝ) i = (Pi.single i 1 : I → ℝ) j :=
      congrArg (fun f : DMap (I → ℝ) ℝ => f.primal (Pi.single i 1)) eq
    simp [Pi.single_eq_of_ne (Ne.symm ne)] at c
  · intro h f g e
    apply DMap.ext
    intro x
    let y := Function.extend a x (fun _ => 0)
    have k : y ∘ a = x := funext (fun i => h.extend_apply x (fun _ => 0) i)
    have z : f.primal (y ∘ a) = g.primal (y ∘ a) :=
      congrArg (fun q : DMap (V → ℝ) ℝ => q.primal y) e
    rwa [k] at z

end

/-- The exact observation retained by a shared first derivative, even
for terms with different address spaces. -/
theorem observe {V : Type} [Fintype V] [DecidableEq V] (t u : Term V) (x : V → ℝ) :
    (compile t).derivative x = (compile u).derivative x ↔
    ∀ z : V,
      (∑ i ∈ Finset.univ.filter (fun i => (ports t).get i = z), weightAt t x i) =
      ∑ i ∈ Finset.univ.filter (fun i => (ports u).get i = z), weightAt u x i := by
  simp_rw [← fiber]
  constructor
  · intro h z
    rw [h]
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    have e : ∑ i, (Pi.single i (v i) : V → ℝ) = v :=
      LinearMap.sum_single_apply (fun _ : V => ℝ) v
    rw [← e]
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have k : (Pi.single i (v i) : V → ℝ) = v i • (Pi.single i 1 : V → ℝ) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [k,map_smul,map_smul,h]

/-- Testing assignments in every shared context adds no distinctions
beyond testing the assigned maps separately. -/
theorem contextual {V W : Type} [Fintype W] (σ τ : V → Term W) :
    (∀ t : Term V, compile (t.subst σ) = compile (t.subst τ)) ↔
      ∀ v, compile (σ v) = compile (τ v) := by
  constructor
  · exact fun h v => h (.var v)
  · intro h t
    rw [compile_subst,compile_subst]
    simp_rw [h]

end Applications.AD.Scalar
