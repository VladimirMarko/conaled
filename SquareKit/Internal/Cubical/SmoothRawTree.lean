import SquareKit.Internal.Cubical.SmoothChainExtension

/-! Upper approximation for indexed localization, adapting Coquand, Ruch
and Sattler, Appendix B. Each label belongs to the total presheaf. Raw
restriction has identity. Its composition law on hcomp needs compatibility
of the tube when the first substitution makes the face total. -/
set_option warningAsError true

noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite
universe u
variable {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ}

abbrev PatchBranches (P : Siteᵒᵖ → Cubeᵒᵖ → Type u) (S : Sieve X.unop) (I : Cubeᵒᵖ) :=
  ∀ {J : Cubeᵒᵖ}, (I ⟶ J) → ∀ {Y Z : Siteᵒᵖ} (f : X ⟶ Y), S f.unop →
    ∀ c : Chain J Y Z, c.Valid → P Z J

abbrev TubeBranches (P : Siteᵒᵖ → Cubeᵒᵖ → Type u) (X : Siteᵒᵖ) (φ : Face.Carrier I.unop.dimension) :=
  ∀ {J : Cubeᵒᵖ} (k : I ⟶ J), Face.Full (Face.substitute k.unop φ) →
    ∀ {Y : Siteᵒᵖ}, (X ⟶ Y) → Chain.Weight J → P Y J

/-- No matching or base equations are imposed at this stage. -/
inductive Raw (A : Ordinary.{u}) : Siteᵒᵖ → Cubeᵒᵖ → Type u where
  | leaf {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (a : (A.obj X).obj I) : Raw A X I
  | patch {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (S : Sieve X.unop) (hs : S ∈ SmoothOpenSite.topology X.unop)
      (p : PatchBranches (Raw A) S I) : Raw A X I
  | linv {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (S : Sieve X.unop) (hs : S ∈ SmoothOpenSite.topology X.unop)
      (a : Raw A X I) (r : Chain.Weight I) (h0 : r ≠ Cube.endpoint _ false)
      (h1 : r ≠ Cube.endpoint _ true) : Raw A X I
  | hcomp {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (φ : Face.Carrier I.unop.dimension) (h : ¬ Face.Full φ)
      (cap : Raw A X I) (tube : TubeBranches (Raw A) X (I := I) φ) : Raw A X I

namespace Raw
open Classical
variable {A : Ordinary.{u}}

abbrev Action (A : Ordinary.{u}) (X : Siteᵒᵖ) (I : Cubeᵒᵖ) :=
  ∀ {Y : Siteᵒᵖ} {J : Cubeᵒᵖ}, (X ⟶ Y) → (I ⟶ J) → Raw A Y J

/-- At zero, build each patch branch by restricting the original child
once along the composite. Recursive calls are on strict subtrees. -/
def act (t : Raw A X I) : Action A X I :=
  Raw.rec (motive := fun U L _ => Action A U L)
    (fun {_ _} a {_ _} f k => leaf (((A.obj _).map k) ((A.map f).app _ a)))
    (fun {_ _} S hs p _ {_ _} f k =>
      patch (S.pullback f.unop) (SmoothOpenSite.topology.pullback_stable f.unop hs)
        (fun {_} l {_ _} g hg c hc => p (k ≫ l) (f ≫ g) hg c hc))
    (fun {_ _} S hs _ r _ _ ih {_ _} f k =>
      let s := Cube.comp k.unop r
      if h0 : s = Cube.endpoint _ false then
        patch (S.pullback f.unop) (SmoothOpenSite.topology.pullback_stable f.unop hs)
          (fun {_} l {_ _} g _ c _ => ih (f ≫ g ≫ c.path) (k ≫ l))
      else if h1 : s = Cube.endpoint _ true then ih f k
      else linv (S.pullback f.unop) (SmoothOpenSite.topology.pullback_stable f.unop hs)
        (ih f k) s h0 h1)
    (fun {_ _} φ _ _ tube cap _ {_ _} f k =>
      if h : Face.Full (Face.substitute k.unop φ) then tube k h f (Cube.endpoint _ true)
      else hcomp (Face.substitute k.unop φ) h (cap f k)
        (fun {_} l hl {_} g s =>
          tube (k ≫ l) (by rw [Face.substitute_comp] at hl; exact hl) (f ≫ g) s))
    t

theorem patch_ext {S T : Sieve X.unop} {hs ht} {p : PatchBranches (Raw A) S I}
    {q : PatchBranches (Raw A) T I} (e : S = T)
    (he : ∀ {J} (k : I ⟶ J) {Y Z : Siteᵒᵖ} (f : X ⟶ Y) (hf hg) (c : Chain J Y Z) (hc : c.Valid),
      p k f hf c hc = q k f hg c hc) :
    patch S hs p = patch T ht q := by
  subst T
  apply congrArg (patch S hs)
  funext J k Y Z f hf c hc
  exact he k f hf hf c hc

theorem act_id (t : Raw A X I) : act t (𝟙 X) (𝟙 I) = t := by
  induction t with
  | @leaf X I a =>
    change leaf (((A.obj _).map (𝟙 _)) ((A.map (𝟙 _)).app _ a)) = _
    rw [A.map_id, (A.obj X).map_id]
    rfl
  | @patch X I S hs p ih =>
    change patch _ _ _ = _
    apply patch_ext Sieve.pullback_id
    intros
    simp only [Category.id_comp]
  | @linv X I S hs a r h0 h1 ih =>
    unfold act
    have idr : Cube.comp (𝟙 I).unop r = r := @Category.id_comp Cube _ I.unop ⟨1⟩ r
    dsimp only
    rw [dite_eq_right (fun e => h0 (idr.symm.trans e)), dite_eq_right (fun e => h1 (idr.symm.trans e))]
    have eq : S.pullback (𝟙 X).unop = S := Sieve.pullback_id
    simp only [eq, idr]
    exact congrArg (fun b => linv S hs b r h0 h1) ih
  | @hcomp X I φ h a tube ih _ =>
    unfold act
    have idφ : Face.substitute (𝟙 I).unop φ = φ := rfl
    simp only [idφ, h, ↓reduceDIte, Category.id_comp]
    exact congrArg (fun b => hcomp φ h b tube) ih

def Composes (a : Raw A X I) : Prop :=
  ∀ {Y Z : Siteᵒᵖ} {J K : Cubeᵒᵖ} (f : X ⟶ Y) (k : I ⟶ J) (g : Y ⟶ Z) (l : J ⟶ K),
    (a.act f k).act g l = a.act (f ≫ g) (k ≫ l)

theorem comp_leaf (a : (A.obj X).obj I) : (leaf (A := A) a).Composes := by
  intro Y Z J K f k g l
  change (leaf (((A.obj Z).map l) ((A.map g).app _ (((A.obj Y).map k) ((A.map f).app _ a)))) :
    Raw A Z K) = leaf (((A.obj Z).map (k ≫ l)) ((A.map (f ≫ g)).app _ a))
  rw [A.map_comp, NatTrans.comp_app, (A.obj Z).map_comp, types_comp_apply, types_comp_apply,
    NatTrans.naturality_apply]

theorem comp_patch {S : Sieve X.unop} {hs} (p : PatchBranches (Raw A) S I) :
    (patch S hs p).Composes := by
  intro Y Z J K f k g l
  change patch _ _ _ = patch _ _ _
  apply patch_ext (Sieve.pullback_comp S).symm
  intros
  simp only [Category.assoc]

theorem linv_zero {S : Sieve X.unop} {hs} (a : Raw A X I) {r h0 h1}
    (f : X ⟶ Y) (k : I ⟶ J) (e : Cube.comp k.unop r = Cube.endpoint _ false) :
    (linv S hs a r h0 h1).act f k =
      patch (S.pullback f.unop) (SmoothOpenSite.topology.pullback_stable f.unop hs)
        (fun {_} l {_ _} g _ c _ => a.act (f ≫ g ≫ c.path) (k ≫ l)) := by
  unfold act
  dsimp only
  rw [dite_eq_left e]

theorem endpoint_ne (I : Cubeᵒᵖ) : Cube.endpoint I.unop true ≠ Cube.endpoint _ false := by
  intro eq
  have bad := PartialDimension.sound (fun _ => none) (Quotient.exact eq 0)
  cases bad

theorem linv_one {S : Sieve X.unop} {hs} (a : Raw A X I) {r h0 h1}
    (f : X ⟶ Y) (k : I ⟶ J) (e : Cube.comp k.unop r = Cube.endpoint _ true) :
    (linv S hs a r h0 h1).act f k = a.act f k := by
  have ne : Cube.comp k.unop r ≠ Cube.endpoint _ false := fun h => endpoint_ne J (e.symm.trans h)
  unfold act
  dsimp only
  rw [dite_eq_right ne, dite_eq_left e]

theorem linv_inner {S : Sieve X.unop} {hs} (a : Raw A X I) {r h0 h1}
    (f : X ⟶ Y) (k : I ⟶ J) (e0 : Cube.comp k.unop r ≠ Cube.endpoint _ false)
    (e1 : Cube.comp k.unop r ≠ Cube.endpoint _ true) :
    (linv S hs a r h0 h1).act f k = linv (S.pullback f.unop)
      (SmoothOpenSite.topology.pullback_stable f.unop hs) (a.act f k) (Cube.comp k.unop r) e0 e1 := by
  unfold act
  dsimp only
  rw [dite_eq_right e0, dite_eq_right e1]

theorem comp_linv {S : Sieve X.unop} {hs} {a : Raw A X I} {r h0 h1} (ha : a.Composes) :
    (linv S hs a r h0 h1).Composes := by
  intro Y Z J K f k g l
  have assoc : Cube.comp (k ≫ l).unop r = Cube.comp l.unop (Cube.comp k.unop r) :=
    Category.assoc l.unop k.unop r
  by_cases z : Cube.comp k.unop r = Cube.endpoint _ false
  · rw [linv_zero a f k z, linv_zero a (f ≫ g) (k ≫ l) (by rw [assoc, z, Cube.comp_endpoint])]
    apply patch_ext (Sieve.pullback_comp S).symm
    intros
    simp only [Category.assoc]
  by_cases o : Cube.comp k.unop r = Cube.endpoint _ true
  · rw [linv_one a f k o, linv_one a (f ≫ g) (k ≫ l) (by rw [assoc, o, Cube.comp_endpoint])]
    exact ha f k g l
  rw [linv_inner a f k z o]
  by_cases z' : Cube.comp l.unop (Cube.comp k.unop r) = Cube.endpoint _ false
  · rw [linv_zero _ g l z', linv_zero a (f ≫ g) (k ≫ l) (assoc.trans z')]
    apply patch_ext (Sieve.pullback_comp S).symm
    intros
    simp only [ha _ _ _ _, Category.assoc]
  by_cases o' : Cube.comp l.unop (Cube.comp k.unop r) = Cube.endpoint _ true
  · rw [linv_one _ g l o', linv_one a (f ≫ g) (k ≫ l) (assoc.trans o')]
    exact ha f k g l
  rw [linv_inner _ g l z' o', linv_inner a (f ≫ g) (k ≫ l)
    (fun e => z' (assoc.symm.trans e)) (fun e => o' (assoc.symm.trans e))]
  have e : S.pullback (f ≫ g).unop = (S.pullback f.unop).pullback g.unop := Sieve.pullback_comp S
  simp only [ha f k g l, assoc, e]

variable {φ : Face.Carrier I.unop.dimension}

theorem comp_full {h} (a : Raw A X I) (t : TubeBranches (Raw A) X (I := I) φ)
    (f : X ⟶ Y) (k : I ⟶ J) (e : Face.Full (Face.substitute k.unop φ)) :
    (hcomp φ h a t).act f k = t k e f (Cube.endpoint _ true) := by
  unfold act
  dsimp only
  rw [dite_eq_left e]

theorem comp_partial {h} (a : Raw A X I) (t : TubeBranches (Raw A) X (I := I) φ)
    (f : X ⟶ Y) (k : I ⟶ J) (e : ¬ Face.Full (Face.substitute k.unop φ)) :
    (hcomp φ h a t).act f k = hcomp (Face.substitute k.unop φ) e (a.act f k)
      (fun {_} l hl {_} g s => t (k ≫ l) (by rw [Face.substitute_comp] at hl; exact hl) (f ≫ g) s) := by
  unfold act
  dsimp only
  rw [dite_eq_right e]

def Compatible (t : TubeBranches (Raw A) X (I := I) φ) : Prop :=
  ∀ {Y Z : Siteᵒᵖ} {J K : Cubeᵒᵖ} (f : X ⟶ Y) (k : I ⟶ J) (hk) (r : Chain.Weight J)
    (g : Y ⟶ Z) (l : J ⟶ K) (hl),
    (t k hk f r).act g l = t (k ≫ l) hl (f ≫ g) (Cube.comp l.unop r)

theorem hcomp_ext {ψ : Face.Carrier I.unop.dimension} {h h'} {a b : Raw A X I}
    {t : TubeBranches (Raw A) X (I := I) φ} {s : TubeBranches (Raw A) X (I := I) ψ}
    (e : φ = ψ) (ea : a = b)
    (et : ∀ {J} (k : I ⟶ J) (hk hl) {Y : Siteᵒᵖ} (f : X ⟶ Y) (r : Chain.Weight J),
      t k hk f r = s k hl f r) : hcomp φ h a t = hcomp ψ h' b s := by
  subst ψ b
  apply congrArg (hcomp φ h a)
  funext J k hk Y f r
  exact et k hk hk f r

theorem comp_hcomp {h} {a : Raw A X I} {t : TubeBranches (Raw A) X (I := I) φ}
    (ha : a.Composes) (ht : Compatible t) : (hcomp φ h a t).Composes := by
  intro Y Z J K f k g l
  have eq : Face.substitute l.unop (Face.substitute k.unop φ) = Face.substitute (k ≫ l).unop φ :=
    Face.substitute_comp _ _ _
  by_cases e : Face.Full (Face.substitute k.unop φ)
  · have e' := Face.full_substitute l.unop _ e
    rw [eq] at e'
    rw [comp_full a t f k e, comp_full a t (f ≫ g) (k ≫ l) e', ht f k e _ g l e', Cube.comp_endpoint]
  rw [comp_partial a t f k e]
  by_cases e' : Face.Full (Face.substitute (k ≫ l).unop φ)
  · rw [comp_full _ _ g l (eq.symm ▸ e'), comp_full a t (f ≫ g) (k ≫ l) e']
  rw [comp_partial _ _ g l (fun p => e' (eq ▸ p)), comp_partial a t (f ≫ g) (k ≫ l) e']
  apply hcomp_ext eq (ha f k g l)
  intros
  simp only [Category.assoc]

end Raw
end SquareKit.Cubical.SmoothModes
