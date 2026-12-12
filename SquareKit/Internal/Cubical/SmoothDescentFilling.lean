import SquareKit.Internal.Cubical.HomotopyRetracts
import SquareKit.Internal.Cubical.RepresentedObservation
import SquareKit.Internal.Cubical.SmoothPointDeformation

/-! Fill descent data of a point product by projecting the box to each
weighted chain and real point. Zero deletion agrees already for the
projections, so this does not require a unique filler. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite Presheaf
open Observation (advance advanceHom read_eq read_advance)
universe u
variable {X Y Z W V : Siteᵒᵖ} {I J K : Cubeᵒᵖ}

namespace Chain

theorem subst_id (c : Chain I X Y) : c.subst (𝟙 I) = c := by
  induction c with
  | last r => exact congrArg last (@Category.id_comp Cube _ I.unop ⟨1⟩ r)
  | step r f c ih => exact congrArg₂ (fun s d => step s f d) (@Category.id_comp Cube _ I.unop ⟨1⟩ r) ih

theorem subst_comp (k : I ⟶ J) (l : J ⟶ K) (c : Chain I X Y) :
    (c.subst k).subst l = c.subst (k ≫ l) := by
  induction c with
  | last r => exact congrArg last (Category.assoc l.unop k.unop r).symm
  | step r f c ih =>
    exact congrArg₂ (fun s d => step s f d) (Category.assoc l.unop k.unop r).symm ih

theorem Omit.subst {c : Chain I X Y} {d : Chain I W V}
    {g : X ⟶ W} {h : V ⟶ Y} (e : Omit c d g h) (k : I ⟶ J) :
    Omit (c.subst k) (d.subst k) g h := by
  induction e with
  | first f c =>
    simp only [Chain.subst, Cube.comp_endpoint]
    exact .first _ _
  | final r f =>
    simp only [Chain.subst, Cube.comp_endpoint]
    exact .final _ _
  | later r f e ih => exact .later _ _ ih
end Chain

namespace Descent
variable {S : Sieve X.unop} {B : Context.{u}}

/-- Observe the final point of a weighted chain at every further cube substitution. -/
def probe (B : Context.{u}) (f : X ⟶ Y) (hf : S f.unop)
    (c : Chain I Y Z) (hc : c.Valid) (q : Z ⟶ op point) :
    Observation.At (pointData S B) B I where
  app x := TypeCat.ofHom fun d =>
    coordinates B Z x.obj (d.get (𝟙 x.obj) f hf (c.subst x.val.down.op)
      (Chain.valid_subst _ hc)) q
  naturality x y m := by
    apply ConcreteCategory.hom_ext
    intro d
    have e : x.val.down.op ≫ m.hom = y.val.down.op :=
      congrArg (fun z => z.down.op) m.map_val
    have h := d.natural (𝟙 x.obj) m.hom f hf (c.subst x.val.down.op) (Chain.valid_subst _ hc)
    change coordinates B Z y.obj
      (d.get (m.hom ≫ 𝟙 y.obj) f hf (c.subst y.val.down.op) (Chain.valid_subst _ hc)) q =
      B.map m.hom (coordinates B Z x.obj (d.get (𝟙 x.obj) f hf
        (c.subst x.val.down.op) (Chain.valid_subst _ hc)) q)
    rw [← coord_cube]
    rw [Category.id_comp m.hom] at h
    simpa only [Chain.subst_comp, e, Category.comp_id, Category.id_comp] using
      congrArg (fun a => coordinates B Z y.obj a q) h.symm

theorem probe_restrict (f : X ⟶ Y) (hf : S f.unop)
    (c : Chain I Y Z) (hc : c.Valid) (q : Z ⟶ op point) (k : I ⟶ J) :
    Observation.restrict (probe B f hf c hc q) k =
      probe B f hf (c.subst k) (Chain.valid_subst k hc) q := by
  ext x d
  change coordinates B Z x.obj
      (d.get (𝟙 x.obj) f hf (c.subst (k ≫ x.val.down.op)) (Chain.valid_subst _ hc)) q =
    coordinates B Z x.obj (d.get (𝟙 x.obj) f hf ((c.subst k).subst x.val.down.op)
      (Chain.valid_subst _ (Chain.valid_subst _ hc))) q
  simp only [Chain.subst_comp]

theorem probe_omit (f : X ⟶ Y) (hf : S f.unop)
    {c : Chain I Y Z} {e : Chain I W V} (hc : c.Valid) (he : e.Valid)
    {g : Y ⟶ W} {h : V ⟶ Z} (del : Chain.Omit c e g h) (q : Z ⟶ op point) :
    probe B f hf c hc q = probe B (f ≫ g) (S.downward_closed hf g.unop) e he (h ≫ q) := by
  ext x d
  have eq := d.omit_zero (𝟙 x.obj) f hf (Chain.valid_subst x.val.down.op hc)
    (Chain.valid_subst x.val.down.op he) (del.subst _)
  exact (congrArg (fun v => coordinates B Z x.obj v q) eq).trans (coord_smooth _ h q)

theorem probe_generic (f : X ⟶ Y) (hf : S f.unop)
    (c : Chain I Y Z) (hc : c.Valid) (q : Z ⟶ op point) (d : (pointData S B).obj I) :
    (probe B f hf c hc q).app (representableGeneric I.unop) d =
      coordinates B Z I (d.get (𝟙 I) f hf c hc) q := by
  change coordinates B Z I (d.get (𝟙 I) f hf (c.subst (𝟙 I)) (Chain.valid_subst _ hc)) q = _
  simp only [Chain.subst_id]

variable {Γ Δ : Context.{u}} {φ : Cofibration Γ}
variable (b : Observation.Box (pointData S B) φ) (F : Filling (contextFamily terminal B))
  (hF : F.Lawful)

def assembled (hF : F.Lawful) (x : (total (interval Γ)).Elements) : Descent (pointMode.directImage.obj B) S x.obj where
  get {J} k {_ Z} f hf c hc := (coordinates B Z J).symm fun q =>
    Observation.read b F (advance x k) (probe B f hf c hc q)
  natural {J K} k l {_ Z} f hf c hc := by
    let m : advance x k ⟶ advance x (k ≫ l) := Functor.Elements.homMk l (by
      change (total (interval Γ)).map l ((total (interval Γ)).map k x.val) =
        (total (interval Γ)).map (k ≫ l) x.val
      rw [Functor.map_comp]; rfl)
    apply (coordinates B Z K).injective
    funext q
    rw [coord_cube]
    simp only [Equiv.apply_symm_apply]
    exact (Observation.read_restrict b F hF m (probe B f hf c hc q)).trans
      (congrArg (Observation.read b F (advance x (k ≫ l))) (probe_restrict f hf c hc q l))
  omit_zero {J} k {_ Z _ _} f hf {_ _} hc he {_ h} del := by
    apply (coordinates B Z J).injective
    funext q
    rw [coord_smooth]
    simp only [Equiv.apply_symm_apply, probe_omit f hf hc he del]

def assemble (hF : F.Lawful) : Term (contextFamily (total (interval Γ)) (pointData S B)) where
  val := assembled b F hF
  property {x y} m := by
    change (assembled b F hF x).cube m.hom = assembled b F hF y
    apply Descent.ext
    funext J k Y Z f hf c hc
    apply congrArg (coordinates B Z J).symm
    funext q
    apply read_eq
    rw [Functor.map_comp, types_comp_apply, m.map_val]

/-- A chosen filler on the entire descent object, also for noncovering sieves. -/
def dataFilling (S : Sieve X.unop) (hF : F.Lawful) :
    Filling (contextFamily terminal (pointData S B)) where
  fill _ _ box := assemble box F hF

theorem uniform (σ : Δ ⟶ Γ) :
    assemble (φ := φ.reindex σ) (S := S) (OpenBox.reindex b σ) F hF =
      (assemble b F hF).reindex (liftSub (interval Γ) σ) := by
  apply Term.ext
  intro x
  change assembled (φ := φ.reindex σ) (S := S) (OpenBox.reindex b σ) F hF x =
    assembled b F hF ((liftSub (interval Γ) σ).mapElements.obj x)
  apply Descent.ext
  funext J k Y Z f hf c hc
  apply congrArg (coordinates B Z J).symm
  funext q
  exact read_advance b F σ x k (probe B f hf c hc q)

theorem boundary (x : (total (interval Γ)).Elements) (d : (pointData S B).obj x.obj)
    (hd : ∀ {J} (k : x.obj ⟶ J) (w : Observation.At (pointData S B) B J),
      Observation.read b F (advance x k) w =
        w.app (representableGeneric J.unop) ((pointData S B).map k d)) :
    assembled b F hF x = d := by
  apply Descent.ext
  funext J k Y Z f hf c hc
  apply (coordinates B Z J).injective
  funext q
  simp only [assembled, Equiv.apply_symm_apply, hd, probe_generic]
  change coordinates B Z J (d.get (k ≫ 𝟙 _) f hf c hc) q = _
  rw [Category.comp_id]

theorem fills : OpenBox.Fills b (assemble b F hF) := by
  constructor
  · apply Term.ext
    intro x
    apply boundary b F hF
    intro J k w
    have e := NatTrans.naturality_apply (endpointSub Γ false) k x.val
    refine (read_eq b F e.symm w).trans ?_
    refine (Observation.read_base b F hF (advance x k) w).trans ?_
    exact congrArg (w.app _) (b.base.property (advanceHom x k)).symm
  · intro x hx
    apply boundary b F hF
    intro J k w
    have h := b.tube.property (advanceHom x k) hx
    exact (Observation.read_tube b F hF (advance x k) _ w).trans (congrArg (w.app _) h.symm)

theorem dataFilling_lawful : (dataFilling F S hF).Lawful where
  fills _ _ box := fills box F hF
  uniform _ _ box σ := uniform box F hF σ

/-- Smooth restriction and refinement preserve the chosen filler strictly. -/
theorem assemble_along {T : Sieve Y.unop} (g : X ⟶ Y) (h : T ≤ S.pullback g.unop) :
    let α := Functor.whiskerLeft (Functor.Elements.π (total (interval Γ)))
      (along (pointMode.directImage.obj B) g h)
    Term.map α (assemble b F hF) =
      assemble (S := T) (φ := φ) (OpenBox.map α b) F hF := by
  intro α
  apply Term.ext
  intro x
  apply Descent.ext
  funext J k V W f hf c hc
  rfl

variable {D : Context.{u}}

def homotopy {a b : D ⟶ B} (p : total (interval D) ⟶ B)
    (h : endpointSub D false ≫ p = a) (k : endpointSub D true ≫ p = b) :
    Term (homogeneousPath (contextFamily D B) (transformationTerm a) (transformationTerm b)) :=
  pathLam (B := reindex (contextFamily D B) (projection (interval D))) (transformationTerm p)
    (congrArg transformationTerm h) (congrArg transformationTerm k)

variable (S : Sieve X.unop)

/-- The other inverse law, as a native path on the entire descent object. -/
def reassembly (hs : S ∈ SmoothOpenSite.topology X.unop) (hF : F.Lawful) :
    Term (homogeneousPath (contextFamily (pointData S B) (pointData S B))
      (transformationTerm (𝟙 _)) (transformationTerm (patch S hs B ≫ eta _ S))) :=
  homogeneousConcat ((dataFilling F S hF).reindex (terminalSub _))
    ((dataFilling_lawful F hF).reindex (terminalSub _))
    (homotopy (leg S B false) (leg_start S B) (leg_joint S B))
    (homogeneousReverse (homotopy (leg S B true) (leg_finish S B hs) rfl))

end Descent
end SquareKit.Cubical.SmoothModes
