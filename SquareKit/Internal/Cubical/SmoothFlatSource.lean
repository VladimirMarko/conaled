import SquareKit.Internal.Cubical.SmoothCrispLine

/-! The two-zone term language of the Flat idempotence equations.
The two variables of the same type have different rules even at a discrete type. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Source
open CategoryTheory IndexedTree Presheaf Points StageFilling
universe u v

inductive Zone where
  | crisp | ordinary

inductive Ty where
  | atom | flat | twice

abbrev Variables := Zone → Ty → Type v

inductive Expr (Γ : Variables.{v}) : Zone → Ty → Type v where
  | var {i a} : Γ i a → Expr Γ i a
  | weaken {a} : Expr Γ .crisp a → Expr Γ .ordinary a
  | box : Expr Γ .crisp .atom → Expr Γ .crisp .flat
  | boxFlat : Expr Γ .crisp .flat → Expr Γ .crisp .twice
  | counit {i} : Expr Γ i .flat → Expr Γ i .atom
  | counitFlat {i} : Expr Γ i .twice → Expr Γ i .flat
  | duplicate {i} : Expr Γ i .flat → Expr Γ i .twice

variable {Γ Δ Θ : Variables.{v}} {i : Zone} {a : Ty}

abbrev Sub (Γ Δ : Variables.{v}) := ∀ {i a}, Γ i a → Expr Δ i a

def Expr.subst (σ : Sub Γ Δ) {i : Zone} {a : Ty} : Expr Γ i a → Expr Δ i a
  | .var x => σ x
  | .weaken t => .weaken (t.subst σ)
  | .box t => .box (t.subst σ)
  | .boxFlat t => .boxFlat (t.subst σ)
  | .counit t => .counit (t.subst σ)
  | .counitFlat t => .counitFlat (t.subst σ)
  | .duplicate t => .duplicate (t.subst σ)

theorem Expr.subst_id (t : Expr Γ i a) : t.subst (fun x => .var x) = t := by
  induction t <;> simp [subst, *]

theorem Expr.subst_comp (t : Expr Γ i a) (σ : Sub Γ Δ) (τ : Sub Δ Θ) :
    (t.subst σ).subst τ = t.subst (fun x => (σ x).subst τ) := by
  induction t <;> simp [subst, *]

/-- Forget the typing derivation, retaining the zone of each free variable. -/
inductive Shape where
  | var (zone : Zone)
  | box (arg : Shape)
  | counit (arg : Shape)
  | duplicate (arg : Shape)

def Expr.shape {i : Zone} {a : Ty} : Expr Γ i a → Shape
  | .var _ => .var i
  | .weaken t => t.shape
  | .box t => .box t.shape
  | .boxFlat t => .box t.shape
  | .counit t => .counit t.shape
  | .counitFlat t => .counit t.shape
  | .duplicate t => .duplicate t.shape

def Shape.legal : Shape → Prop
  | .var i => i = .crisp
  | .box t | .counit t | .duplicate t => t.legal

theorem Expr.crisp_scope (t : Expr Γ i a) (h : i = .crisp) : t.shape.legal := by
  induction t <;> simp_all [shape, Shape.legal]

theorem no_ordinary_box (x : Γ .ordinary .flat) (t : Expr Γ i a) :
    t.shape ≠ .box (Expr.var x).shape := by
  induction t with
  | weaken _ ih => exact ih
  | box t | boxFlat t =>
    intro h
    have k := t.crisp_scope rfl
    rw [show t.shape = .var .ordinary from Shape.box.inj h] at k
    cases k
  | _ => simp [Expr.shape]

variable {K L : Context.{u}} {A X : Ordinary.{u}} {p : A ⟶ δ K}
    (P : LocalOperations p) (σ : L ⟶ K) (ρ : X ⟶ δ L)

def carrier (p : A ⟶ δ K) : Ty → Ordinary.{u}
  | .atom => A
  | .flat => space p
  | .twice => space (display p)

def projection (p : A ⟶ δ K) : (a : Ty) → carrier p a ⟶ δ K
  | .atom => p
  | .flat => display p
  | .twice => display (display p)

def domain {L : Context.{u}} {X : Ordinary.{u}} (_ : X ⟶ δ L) : Zone → Ordinary.{u}
  | .crisp => δ L
  | .ordinary => X

def baseMapAt : (i : Zone) → domain ρ i ⟶ δ K
  | .crisp => delta σ
  | .ordinary => ρ ≫ delta σ

abbrev ValueAt (p : A ⟶ δ K) (σ : L ⟶ K) (ρ : X ⟶ δ L) (i : Zone) (a : Ty) :=
  {x : domain ρ i ⟶ carrier p a // x ≫ projection p a = baseMapAt σ ρ i}

abbrev Env (Γ : Variables.{v}) (p : A ⟶ δ K) (σ : L ⟶ K) (ρ : X ⟶ δ L) :=
  ∀ {i a}, Γ i a → ValueAt p σ ρ i a

theorem box_over {x : δ L ⟶ A} (h : x ≫ p = delta σ) :
    introMap p x ≫ display p = delta σ := by
  erw [introMap, Category.assoc, box, display, leaf_over, ← raw.map_comp, h]
  rfl

variable {σ ρ}

def Expr.eval (P : LocalOperations p) (γ : Env Γ p σ ρ) {i : Zone} {a : Ty} : Expr Γ i a → ValueAt p σ ρ i a
  | .var x => γ x
  | .weaken t => ⟨ρ ≫ (t.eval P γ).val, (Category.assoc _ _ _).trans
      (congrArg (ρ ≫ ·) (t.eval P γ).property)⟩
  | .box t => ⟨introMap p (t.eval P γ).val, box_over σ (t.eval P γ).property⟩
  | .boxFlat t => ⟨introMap (display p) (t.eval P γ).val,
      box_over σ (t.eval P γ).property⟩
  | .counit t => ⟨(t.eval P γ).val ≫ exit P, by
      erw [Category.assoc, exit_over]; exact (t.eval P γ).property⟩
  | .counitFlat t => ⟨(t.eval P γ).val ≫ exit (imageOps (lawful P.lawful)), by
      erw [Category.assoc, exit_over]; exact (t.eval P γ).property⟩
  | .duplicate t => ⟨(t.eval P γ).val ≫ Flat.duplicate (p.app here), by
      erw [Category.assoc, duplicate_over]; exact (t.eval P γ).property⟩

theorem Expr.eval_subst (t : Expr Γ i a) (τ : Sub Γ Δ) (γ : Env Δ p σ ρ) :
    (t.subst τ).eval P γ = t.eval P (fun x => (τ x).eval P γ) := by
  induction t <;> simp [subst, eval, *]

variable (γ : Env Γ p σ ρ)

section
variable {J : Context.{u}} {Y : Ordinary.{u}} {π : Y ⟶ δ J}
    (k : J ⟶ L) (f : Y ⟶ X) (h : f ≫ ρ = π ≫ delta k)

def change (π : Y ⟶ δ J) (ρ : X ⟶ δ L) (k : J ⟶ L) (f : Y ⟶ X) :
    (i : Zone) → domain π i ⟶ domain ρ i
  | .crisp => delta k
  | .ordinary => f

include h in
theorem change_over (i : Zone) :
    change π ρ k f i ≫ baseMapAt σ ρ i = baseMapAt (k ≫ σ) π i := by
  cases i
  · rfl
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ delta σ) h)

def pre (h : f ≫ ρ = π ≫ delta k) : Env Γ p (k ≫ σ) π :=
  fun {i _} x => ⟨change π ρ k f i ≫ (γ x).val, by
    rw [Category.assoc, (γ x).property, change_over k f h]⟩

include h in
theorem Expr.eval_pre (t : Expr Γ i a) :
    (t.eval P (pre γ k f h)).val = change π ρ k f i ≫ (t.eval P γ).val := by
  induction t with
  | var => rfl
  | weaken t ih =>
    change π ≫ (t.eval P (pre γ k f h)).val = f ≫ ρ ≫ (t.eval P γ).val
    erw [ih, ← Category.assoc f, h, Category.assoc]
    rfl
  | box t ih | boxFlat t ih | counit t ih | counitFlat t ih | duplicate t ih =>
    simp only [eval, ih]
    rfl

end

theorem Expr.counit_box (x : Expr Γ .crisp .atom) :
    (counit (box x)).eval P γ = x.eval P γ :=
  Subtype.ext (Flat.beta P.patch P.lawful _)

theorem Expr.counit_boxFlat (x : Expr Γ .crisp .flat) :
    (counitFlat (boxFlat x)).eval P γ = x.eval P γ :=
  Subtype.ext (Flat.beta (imageOps (lawful P.lawful)).patch (imageOps (lawful P.lawful)).lawful _)

theorem Expr.duplicate_box (x : Expr Γ .crisp .atom) :
    (duplicate (box x)).eval P γ = (boxFlat (box x)).eval P γ := by
  apply Subtype.ext
  change (raw.map (x.eval P γ).val ≫ Flat.box p) ≫ Flat.duplicate (p.app here) =
    raw.map (raw.map (x.eval P γ).val ≫ Flat.box p) ≫ Flat.box (display p)
  erw [Category.assoc, Flat.duplicate_box]

section
variable {K L : Context.{u+1}} {A X : Ordinary.{u+1}} {p : A ⟶ δ K}
    {σ : L ⟶ K} {ρ : X ⟶ δ L} (s : SmallFibers.{u+1,u} p) (P : LocalOperations p)
    (γ : Env Γ p σ ρ)

abbrev etaLine := (etaMotive (p.app here)).line (etaArguments s P).term

theorem eta_refl : (etaLine s P).reindex (delta (j (p.app here))) =
    Line.const (delta (j (p.app here)) ≫ Flat.box (display p)) := by
  erw [etaLine, ← Vertical.Along.line_pre, (etaArguments s P).on_box]
  exact (reflexivity (p.app here)).choose_spec.2

def Expr.eta (x : Expr Γ .crisp .flat) :=
  (etaLine s P).reindex (raw.map (x.eval P γ).val)

theorem Expr.eta_ends (x : Expr Γ .crisp .flat) :
    (x.eta s P γ).atEnd false = ((duplicate x).eval P γ).val ∧
    (x.eta s P γ).atEnd true = ((boxFlat x).eval P γ).val := by
  have k (i) : (etaLine s P).atEnd i = etaEnds (p.app here) i := by
    erw [etaLine, Vertical.Along.line_end, (etaArguments s P).over, Category.id_comp]
  have h (i) : (x.eta s P γ).atEnd i = raw.map (x.eval P γ).val ≫ etaEnds (p.app here) i :=
    congrArg (raw.map (x.eval P γ).val ≫ ·) (k i)
  refine ⟨(h false).trans ?_, h true⟩
  exact (Category.assoc _ (Flat.eval (space p)) _).symm.trans
    (congrArg (· ≫ Flat.duplicate (p.app here)) (raw_eval (x.eval P γ).val))

theorem Expr.eta_box (x : Expr Γ .crisp .atom) :
    (box x).eta s P γ = Line.const ((boxFlat (box x)).eval P γ).val := by
  exact congrArg (fun H => Line.reindex H (raw.map (x.eval P γ).val)) (eta_refl s P)

theorem Expr.eta_subst (x : Expr Δ .crisp .flat) (τ : Sub Δ Γ) :
    (x.subst τ).eta s P γ = x.eta s P (fun y => (τ y).eval P γ) :=
  by
    unfold Expr.eta
    rw [eval_subst]

abbrev recovery := (idempotent s P).choose

def Expr.duplicateCounit (y : Expr Γ .ordinary .twice) :=
  (recovery s P).left.reindex (y.eval P γ).val

theorem Expr.duplicateCounit_ends (y : Expr Γ .ordinary .twice) :
    (y.duplicateCounit s P γ).atEnd false = ((duplicate (counitFlat y)).eval P γ).val ∧
    (y.duplicateCounit s P γ).atEnd true = (y.eval P γ).val := by
  have k : (recovery s P).inv = Flat.duplicate (p.app here) :=
    (idempotent s P).choose_spec.choose_spec.2.1
  have h := (recovery s P).left_start
  rw [k] at h
  exact ⟨congrArg ((y.eval P γ).val ≫ ·) h,
    congrArg ((y.eval P γ).val ≫ ·) (recovery s P).left_finish⟩

theorem Expr.duplicateCounit_box (x : Expr Γ .crisp .flat) :
    (weaken (boxFlat x)).duplicateCounit s P γ = (x.eta s P γ).reindex ρ := by
  have h : (recovery s P).left.reindex (Flat.box (display p)) = etaLine s P :=
    (idempotent s P).choose_spec.choose_spec.2.2.1
  exact congrArg (fun H => Line.reindex H (ρ ≫ raw.map (x.eval P γ).val)) h

theorem Expr.duplicateCounit_subst (x : Expr Δ .ordinary .twice) (τ : Sub Δ Γ) :
    (x.subst τ).duplicateCounit s P γ = x.duplicateCounit s P (fun y => (τ y).eval P γ) := by
  unfold Expr.duplicateCounit
  rw [eval_subst]

def Expr.counitDuplicate (x : Expr Γ .ordinary .flat) :=
  (recovery s P).right.reindex (x.eval P γ).val

theorem Expr.counitDuplicate_ends (x : Expr Γ .ordinary .flat) :
    (x.counitDuplicate s P γ).atEnd false = ((counitFlat (duplicate x)).eval P γ).val ∧
    (x.counitDuplicate s P γ).atEnd true = (x.eval P γ).val := by
  have k : (recovery s P).inv = Flat.duplicate (p.app here) :=
    (idempotent s P).choose_spec.choose_spec.2.1
  have h := (recovery s P).right_start
  rw [k] at h
  exact ⟨congrArg ((x.eval P γ).val ≫ ·) h,
    congrArg ((x.eval P γ).val ≫ ·) (recovery s P).right_finish⟩

theorem Expr.counitDuplicate_box (x : Expr Γ .crisp .atom) :
    (weaken (box x)).counitDuplicate s P γ = Line.const ((weaken (box x)).eval P γ).val :=
  congrArg (fun H => Line.reindex H (ρ ≫ raw.map (x.eval P γ).val))
    (idempotent s P).choose_spec.choose_spec.2.2.2

theorem Expr.counitDuplicate_subst (x : Expr Δ .ordinary .flat) (τ : Sub Δ Γ) :
    (x.subst τ).counitDuplicate s P γ = x.counitDuplicate s P (fun y => (τ y).eval P γ) := by
  unfold Expr.counitDuplicate
  rw [eval_subst]

section
variable {J : Context.{u+1}} {Y : Ordinary.{u+1}} {π : Y ⟶ δ J}
    (k : J ⟶ L) (f : Y ⟶ X) (h : f ≫ ρ = π ≫ delta k)

theorem Expr.eta_pre (x : Expr Γ .crisp .flat) :
    x.eta s P (pre γ k f h) = (x.eta s P γ).reindex (delta k) := by
  unfold eta
  erw [eval_pre]
  rfl

theorem Expr.duplicateCounit_pre (x : Expr Γ .ordinary .twice) :
    x.duplicateCounit s P (pre γ k f h) = (x.duplicateCounit s P γ).reindex f := by
  unfold duplicateCounit
  erw [eval_pre]
  rfl

theorem Expr.counitDuplicate_pre (x : Expr Γ .ordinary .flat) :
    x.counitDuplicate s P (pre γ k f h) = (x.counitDuplicate s P γ).reindex f := by
  unfold counitDuplicate
  erw [eval_pre]
  rfl

end

end
end SquareKit.Cubical.SmoothModes.Flat.Source
