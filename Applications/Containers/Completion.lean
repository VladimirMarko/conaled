import Mathlib.Basic.Finite.Sigma
import Applications.Containers.OpenTerm

/-! Present a scoped expression by an exact operation and an assignment
of its ports. Only the names of the independent ports are arbitrary. -/
namespace Applications.Containers.Completion
open SquareKit.DependentTheoryMaps OpenTerm
variable {S : Signature} {V W A B I : Type}

private theorem split {l : List I} (hl : l.Nodup) (f : W → V) (b : I → List V)
    (u : List W) (h : u.map f = l.flatMap b) :
    ∃ d : I → List W, u = l.flatMap d ∧ ∀ i ∈ l, (d i).map f = b i ∧
      ∀ e : I → List W, u = l.flatMap e → (∀ j ∈ l, (e j).map f = b j) → e i = d i := by
  classical
  induction l generalizing u with
  | nil => exact ⟨fun _ => [],by simpa using h,by simp⟩
  | cons i l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons] at h
    obtain ⟨a,c,rfl,ha,hc⟩ := List.map_eq_append_iff.mp h
    obtain ⟨d,hd,k⟩ := ih nd c hc
    have eq : l.flatMap (Function.update d i a) = l.flatMap d := by
      apply List.flatMap_congr
      intro j hj
      exact Function.update_of_ne (by rintro rfl; contradiction) _ _
    refine ⟨Function.update d i a,by rw [List.flatMap_cons,Function.update_self,eq,hd],?_⟩
    have parts (e : I → List W) (he : a ++ c = (i :: l).flatMap e)
        (p : ∀ j ∈ i :: l, (e j).map f = b j) : e i = a ∧ c = l.flatMap e := by
      rw [List.flatMap_cons] at he
      have len : a.length = (e i).length := by
        simpa using congrArg List.length (ha.trans (p i (by simp)).symm)
      have s := List.append_inj he len
      exact ⟨s.1.symm,s.2⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [Function.update_self]
      exact ⟨ha,fun e he p => (parts e he p).1⟩
    · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact ⟨(k j hj).1,fun e he p => (k j hj).2 e (parts e he p).2
        (fun z hz => p z (List.mem_cons_of_mem _ hz))⟩

private def trace (g : A → List V) (t : Expr S A) :=
  Positions.collect (fun _ _ => ()) (fun i _ => g i) () t

private theorem branch_trace {s : S.Symbol} (xs : (i : Fin (S.arity s)) →
    Expr S (Fin (S.binds s i) ⊕ A)) (g : A → List V) :
    trace g (.app s xs) = (List.finRange _).flatMap
      (fun i => trace (Sum.elim (fun _ => []) g) (xs i)) := by
  unfold trace
  rw [Positions.collect]
  congr 1
  funext i
  congr 1
  funext z _
  cases z <;> rfl

private structure Lifts (f : W → V) (r : B → A) (p : A → List V) (q : B → List W) : Prop where
  natural : ∀ b, (q b).map f = p (r b)
  lift : ∀ a u, u.map f = p a → ∃! b, r b = a ∧ q b = u

private theorem Lifts.under {f : W → V} {r : B → A} {p : A → List V} {q : B → List W}
    (h : Lifts f r p q) (n : Nat) :
    Lifts f (Sum.map (id : Fin n → _) r) (Sum.elim (fun _ => []) p)
      (Sum.elim (fun _ => []) q) where
  natural := by rintro (i|v); · rfl
                exact h.natural v
  lift := by
    rintro (i|v) u e
    · change u.map f = [] at e
      simp at e
      subst u
      exact ⟨.inl i,⟨rfl,rfl⟩,by rintro (j|b) ⟨eq,_⟩ <;> simp_all⟩
    · obtain ⟨b,⟨rfl,rfl⟩,k⟩ := h.lift v u e
      refine ⟨.inr b,⟨rfl,rfl⟩,?_⟩
      rintro (j|c) ⟨eq,ec⟩
      · contradiction
      · exact congrArg Sum.inr (k c ⟨Sum.inr.inj eq,ec⟩)

private theorem lift_trace (t : Expr S A) (f : W → V) (r : B → A)
    (p : A → List V) (q : B → List W) (h : Lifts f r p q) (u : List W)
    (e : u.map f = trace p t) :
    ∃! z : Expr S B, z.rename r = t ∧ trace q z = u := by
  induction t generalizing B u with
  | var v =>
    obtain ⟨b,⟨rfl,rfl⟩,k⟩ := h.lift v u e
    refine ⟨.var b,⟨rfl,rfl⟩,?_⟩
    rintro (j|⟨s,ys⟩) ⟨eq,ec⟩
    · exact congrArg Expr.var (k j ⟨Expr.var.inj eq,ec⟩)
    · contradiction
  | app s xs ih =>
    rw [branch_trace] at e
    obtain ⟨d,hd,k⟩ := split (List.nodup_finRange _) f _ u e
    have a (i : Fin (S.arity s)) := ih i _ _ _ (h.under _) (d i)
      (k i (List.mem_finRange _)).1
    unfold ExistsUnique at a
    choose ys hy uniq using a
    refine ⟨.app s ys,⟨?_,?_⟩,?_⟩
    · rw [Expr.rename]
      exact congrArg (Expr.app s) (funext fun i => (hy i).1)
    · rw [branch_trace,hd]
      simp_rw [fun i => (hy i).2]
    · rintro (j|⟨z,us⟩) ⟨eq,ec⟩
      · contradiction
      rw [Expr.rename] at eq
      obtain ⟨rfl,hr⟩ := Expr.app.inj eq
      have hr' := eq_of_heq hr
      rw [branch_trace] at ec
      congr 1
      funext i
      apply uniq i
      refine ⟨congrFun hr' i,(k i (List.mem_finRange _)).2 _ ec.symm ?_⟩
      intro j _
      rw [← congrFun hr' j]
      unfold trace
      rw [Positions.rename,Positions.collect_eq,Positions.collect_eq,List.map_flatMap]
      simp only [Function.comp_def]
      congr 1
      funext x
      exact (h.under _).natural x.1

private theorem trace_ports (t : Expr S V) :
    trace (fun v => [v]) t = ports t := by
  rw [trace,Positions.collect_eq,ports]
  generalize Positions.uses _ _ t = l
  induction l <;> simp_all

theorem lift_ports (t : Expr S V) (f : W → V) (u : List W)
    (e : u.map f = ports t) : ∃! z : Expr S W, z.rename f = t ∧ ports z = u := by
  have h : Lifts f f (fun v => [v]) (fun w => [w]) := by
    refine ⟨fun _ => rfl,?_⟩
    rintro v (_|⟨w,l⟩) hu
    · contradiction
    simp at hu
    obtain ⟨rfl,rfl⟩ := hu
    exact ⟨w,⟨rfl,rfl⟩,by simp⟩
  simpa only [trace_ports] using lift_trace t f f _ _ h u (e.trans (trace_ports _).symm)

abbrev Index (t : Expr S V) := Fin (ports t).length

noncomputable def independent (t : Expr S V) : Expr S (Index t) :=
  (lift_ports t (ports t).get (List.finRange _) (by simp)).choose

theorem recover (t : Expr S V) : (independent t).rename (ports t).get = t :=
  (lift_ports t (ports t).get (List.finRange _) (by simp)).choose_spec.1.1

theorem numbered (t : Expr S V) : ports (independent t) = List.finRange _ :=
  (lift_ports t (ports t).get (List.finRange _) (by simp)).choose_spec.1.2

theorem exact_independent (t : Expr S V) : Exact (independent t) := by
  unfold Exact
  rw [numbered]
  exact ⟨List.nodup_finRange _,List.mem_finRange⟩

/-- Every exact presentation of t is the canonical one with its
independent ports renamed by a bijection. -/
theorem classify (t : Expr S V) (z : Expr S I) (hz : Exact z)
    (a : I → V) (e : z.rename a = t) :
    ∃ b : Index t ≃ I, (independent t).rename b = z ∧ a ∘ b = (ports t).get := by
  have h : (ports z).map a = ports t := (ports_rename z a).symm.trans (congrArg ports e)
  have len : (ports z).length = (ports t).length := by simpa using congrArg List.length h
  let b := (finCongr len.symm).trans (Equiv.ofBijective (ports z).get
    ⟨List.nodup_iff_injective_get.mp hz.1,fun i => List.mem_iff_get.mp (hz.2 i)⟩)
  have d : List.ofFn b = ports z :=
    (List.ofFn_congr len (ports z).get).symm.trans (List.ofFn_get _)
  have k : a ∘ b = (ports t).get := by
    apply List.ofFn_injective
    rw [← List.map_ofFn,d,h,List.ofFn_get]
  refine ⟨b,?_,k⟩
  apply (lift_ports t a (ports z) h).unique _ ⟨e,rfl⟩
  rw [Expr.rename_comp,k,recover,ports_rename,numbered]
  exact ⟨rfl,List.ofFn_eq_map.symm.trans d⟩

abbrev join {J : I → Type} (t : Expr S I) (u : ∀ i, Expr S (J i)) :=
  t.subst (fun i => (u i).rename (Sigma.mk i))

theorem exact_join {J : I → Type} {t : Expr S I} (ht : Exact t)
    {u : ∀ i, Expr S (J i)} (hu : ∀ i, Exact (u i)) : Exact (join t u) := by
  apply ht.subst
  · intro i
    rw [ports_rename]
    exact (hu i).1.map (fun _ _ h => by simpa using h)
  · intro i j e
    rw [ports_rename,ports_rename]
    apply List.disjoint_left.mpr
    intro z a b
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,h⟩ := List.mem_map.mp b
    exact e (congrArg Sigma.fst h.symm)
  · rintro ⟨i,j⟩
    refine ⟨i,?_⟩
    rw [ports_rename]
    exact List.mem_map.mpr ⟨j,(hu i).2 j,rfl⟩

universe u

/-- Simultaneous substitution with variables as units. Arbitrary
reindexing is the special case of variable-valued assignments. -/
structure Target where
  C : (V : Type) → [Finite V] → Type u
  var : {V : Type} → [Finite V] → V → C V
  sub : {V W : Type} → [Finite V] → [Finite W] → C V → (V → C W) → C W
  left : ∀ {V W} [Finite V] [Finite W] (i : V) (σ : V → C W), sub (var i) σ = σ i
  right : ∀ {V} [Finite V] (t : C V), sub t var = t
  assoc : ∀ {V W A} [Finite V] [Finite W] [Finite A] (t : C V) (σ : V → C W) (τ : W → C A),
    sub (sub t σ) τ = sub t (fun i => sub (σ i) τ)

variable {D : Target.{u}}

def Target.map [Finite V] [Finite W] (D : Target) (a : V → W) (t : D.C V) := D.sub t (D.var ∘ a)

theorem Target.map_comp [Finite V] [Finite W] [Finite A] (D : Target) (a : V → W) (b : W → A) (t : D.C V) :
    D.map b (D.map a t) = D.map (b ∘ a) t := by
  simp only [map,D.assoc,Function.comp_def,D.left]

@[ext] structure LinearModel (S : Signature) (D : Target) where
  act : ∀ {I} [Finite I], (t : Expr S I) → Exact t → D.C I
  unit : act (.var ()) ⟨List.nodup_singleton _,by rintro ⟨⟩; exact List.mem_cons_self⟩ =
    D.var ()
  exchange : ∀ {I A} [Finite I] [Finite A] (t : Expr S I) (h : Exact t) (e : I ≃ A),
    act (t.rename e) (h.exchange e) = D.map e (act t h)
  block : ∀ {I} [Finite I] {J : I → Type} [∀ i, Finite (J i)] (t : Expr S I) (h : Exact t)
    (a : ∀ i, Expr S (J i)) (k : ∀ i, Exact (a i)),
    act (join t a) (exact_join h k) =
      D.sub (act t h) (fun i => D.map (Sigma.mk i) (act (a i) (k i)))

@[ext] structure Model (S : Signature) (D : Target) where
  act : ∀ {V} [Finite V], Expr S V → D.C V
  unit : ∀ {V} [Finite V] (v : V), act (.var v) = D.var v
  sub : ∀ {V W} [Finite V] [Finite W] (t : Expr S V) (σ : V → Expr S W),
    act (t.subst σ) = D.sub (act t) (fun i => act (σ i))

theorem Model.map [Finite V] [Finite W] (M : Model S D) (t : Expr S V) (a : V → W) :
    M.act (t.rename a) = D.map a (M.act t) := by
  rw [← Expr.subst_vars,M.sub]
  simp only [M.unit,Target.map,Function.comp_def]

def Model.restrict (M : Model S D) : LinearModel S D where
  act t _ := M.act t
  unit := M.unit ()
  exchange t _ e := M.map t e
  block t _ a _ := by simp only [join,M.sub,M.map]

noncomputable def LinearModel.read [Finite V] (L : LinearModel S D) (t : Expr S V) : D.C V :=
  D.map (ports t).get (L.act (independent t) (exact_independent t))

theorem LinearModel.present [Finite I] [Finite V] (L : LinearModel S D) (z : Expr S I) (h : Exact z) (a : I → V) :
    L.read (z.rename a) = D.map a (L.act z h) := by
  obtain ⟨e,he,k⟩ := classify _ z h a rfl
  have q := L.exchange _ (exact_independent (z.rename a)) e
  simp only [he] at q
  rw [q,D.map_comp,k]
  rfl

theorem LinearModel.read_sub [Finite V] [Finite W] (L : LinearModel S D) (t : Expr S V) (σ : V → Expr S W) :
    L.read (t.subst σ) = D.sub (L.read t) (fun v => L.read (σ v)) := by
  let a := (ports t).get
  let b := fun i => independent (σ (a i))
  let c : (Σ i, Index (σ (a i))) → W := fun p => (ports (σ (a p.1))).get p.2
  have eq : (join (independent t) b).rename c = t.subst σ := by
    rw [join,Expr.rename_subst]
    have k (i : Index t) : ((b i).rename (Sigma.mk i)).rename c = σ (a i) := by
      rw [Expr.rename_comp]
      exact recover _
    simp_rw [k]
    exact (Expr.subst_rename a σ (independent t)).symm.trans
      (congrArg (Expr.subst σ) (recover t))
  rw [← eq,L.present _ (exact_join (exact_independent t)
    (fun i => exact_independent (σ (a i)))),L.block]
  simp only [read,Target.map,D.assoc,D.left,Function.comp_def]
  rfl

noncomputable def LinearModel.extend (L : LinearModel S D) : Model S D where
  act := L.read
  unit v := by
    have h : Exact (.var () : Expr S Unit) :=
      ⟨List.nodup_singleton _,by rintro ⟨⟩; exact List.mem_cons_self⟩
    have e := L.present (.var ()) h (fun _ => v)
    rw [L.unit,Target.map,D.left] at e
    exact e
  sub := L.read_sub

/-- Restriction to exact operations is an equivalence of interpretations. -/
noncomputable def universal (S : Signature) (D : Target) :
    Model S D ≃ LinearModel S D where
  toFun := Model.restrict
  invFun := LinearModel.extend
  left_inv m := by
    suffices @m.restrict.extend.act = @m.act by
      exact Model.ext this
    funext V _ t
    exact (m.map (independent t) (ports t).get).symm.trans (congrArg m.act (recover t))
  right_inv l := by
    suffices @l.extend.restrict.act = @l.act by
      exact LinearModel.ext this
    funext I _ t h
    have e := l.present t h id
    rw [Expr.rename_id,Target.map] at e
    exact e.trans (D.right _)

/-- Equality of exact presentations is precisely change of port names. -/
theorem same_iff {J : Type} (s : Expr S I) (t : Expr S J)
    (hs : Exact s) (ht : Exact t) (a : I → V) (b : J → V) :
    s.rename a = t.rename b ↔ ∃ e : I ≃ J, s.rename e = t ∧ b ∘ e = a := by
  constructor
  · intro eq
    obtain ⟨l,hl,al⟩ := classify _ s hs a eq
    obtain ⟨r,hr,br⟩ := classify _ t ht b rfl
    refine ⟨l.symm.trans r,?_,?_⟩
    · rw [← hl,Expr.rename_comp]
      have k : (l.symm.trans r) ∘ l = r := by funext i; simp
      rwa [k]
    · funext i
      exact (congrFun br (l.symm i)).trans ((congrFun al (l.symm i)).symm.trans
        (congrArg a (l.apply_symm_apply i)))
  · rintro ⟨e,rfl,rfl⟩
    exact (Expr.rename_comp _ _ _).symm

theorem unit_left (t : Expr S I) :
    (join (.var ()) (fun _ => t)).rename Sigma.snd = t := by
  change (t.rename _).rename _ = _
  rw [Expr.rename_comp]
  exact Expr.rename_id _

theorem unit_right (t : Expr S I) :
    (join t (fun _ => .var ())).rename Sigma.fst = t := by
  rw [join,Expr.rename_subst]
  exact Expr.subst_id _

/-- Associativity in independent namespaces uses explicit reassociation. -/
theorem join_assoc {J : I → Type} {K : ∀ i, J i → Type}
    (t : Expr S I) (a : ∀ i, Expr S (J i)) (b : ∀ i j, Expr S (K i j)) :
    (join (J := fun p : Sigma J => K p.1 p.2) (join t a) (fun p => b p.1 p.2)).rename
      (Equiv.sigmaAssoc K) = join t (fun i => join (a i) (b i)) := by
  simp only [join,Expr.rename_subst,Expr.subst_comp,Expr.subst_rename,Expr.rename_comp]
  congr 1
  funext i
  congr 1
  funext j
  simp only [Function.comp_apply,Expr.rename_comp]
  rfl

def lists : Target where
  C V := List V
  var i := [i]
  sub xs f := xs.flatMap f
  left _ _ := by simp
  right xs := by induction xs <;> simp_all
  assoc _ _ _ := by rw [List.flatMap_assoc]

/-- An interpretation on the exact fragment alone. Read each port
once in syntax order. -/
def ordered (S : Signature) : LinearModel S lists where
  act t _ := ports t
  unit := rfl
  exchange t _ e := by
    rw [ports_rename]
    change _ = (ports t).flatMap (fun i => [e i])
    induction ports t <;> simp_all
  block t _ a k := by
    rw [join,ports_subst]
    change _ = (ports t).flatMap (fun i => (ports (a i)).flatMap (fun j => [Sigma.mk i j]))
    congr 1
    funext i
    rw [ports_rename]
    induction ports (a i) <;> simp_all

theorem read_ordered [Finite V] (t : Expr S V) :
    ((universal S lists).symm (ordered S)).act t = ports t := by
  change (ports (independent t)).flatMap (fun i => [(ports t).get i]) = ports t
  rw [numbered]
  have h : ∀ l : List (Index t), l.flatMap (fun i => [(ports t).get i]) = l.map (ports t).get := by
    intro l
    induction l <;> simp_all
  rw [h,← List.ofFn_eq_map,List.ofFn_get]

universe v

structure Hom (D : Target.{u}) (E : Target.{v}) where
  act : ∀ {V} [Finite V], D.C V → E.C V
  unit : ∀ {V} [Finite V] (i : V), act (D.var i) = E.var i
  sub : ∀ {V W} [Finite V] [Finite W] (x : D.C V) (σ : V → D.C W),
    act (D.sub x σ) = E.sub (act x) (fun i => act (σ i))

variable {E : Target.{v}}

theorem Hom.map (F : Hom D E) [Finite V] [Finite W] (x : D.C V) (a : V → W) :
    F.act (D.map a x) = E.map a (F.act x) := by
  simp only [Target.map,F.sub,Function.comp_def,F.unit]

def Hom.post (F : Hom D E) (M : LinearModel S D) : LinearModel S E where
  act t h := F.act (M.act t h)
  unit := by rw [M.unit,F.unit]
  exchange t h e := by rw [M.exchange,F.map]
  block t h a k := by
    rw [M.block t h a k,F.sub]
    simp only [F.map]

theorem natural (F : Hom D E) (L : LinearModel S D) [Finite V] (t : Expr S V) :
    ((universal S E).symm (F.post L)).act t =
      F.act (((universal S D).symm L).act t) :=
  (F.map (L.act (independent t) (exact_independent t)) (ports t).get).symm

def terms (S : Signature) : Target where
  C V := Expr S V
  var := .var
  sub t σ := t.subst σ
  left _ _ := rfl
  right := Expr.subst_id
  assoc t σ τ := Expr.subst_comp σ τ t

def identityModel (S : Signature) : Model S (terms S) where
  act t := t
  unit _ := rfl
  sub _ _ := rfl

end Applications.Containers.Completion
