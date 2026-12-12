import SquareKit.Internal.Cubical.SmoothVerticalComposition
import SquareKit.Internal.Cubical.SmoothVerticalNative
import SquareKit.Internal.Cubical.SmoothPatchInput

/-! The pointwise patch need only have the right ends up to a path.
Correct it using the two inverse paths there. An extra face, available
on unit data, recovers the entire original path up to homotopy. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes.Vertical
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Box PathStart
universe u
variable {X Y Z : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {A W P Q : Ordinary.{u}} {q : A ⟶ W} {a : Bool → (W ⟶ A)}

def observe (x : PatchInput (proj q a) X I) (r : Chain.Weight I) : PatchInput q X I where
  sieve := x.sieve
  covers := x.covers
  base := x.base
  data := {
    get {_} k {_ _} f hf c hc := (x.data.get k f hf c hc).eval (Cube.comp k.unop r)
    natural {J K} k l {_ Z} f hf c hc := by
      let d : Path q a Z J := x.data.get k f hf c hc
      have e := d.eval_move (Cube.comp k.unop r) (𝟙 Z) l
      rw [move_cube, move_cube (A := paths q a) d _] at e
      unfold d at e
      rw [x.data.natural] at e
      exact e.trans (congrArg (Path.eval _) (Category.assoc l.unop k.unop r).symm)
    omit_zero {J} k {_ Z _ V} f hf {c b} hc hb {g h} e := by
      let d : Path q a V J := x.data.get k (f ≫ g) (x.sieve.downward_closed hf g.unop) b hb
      have t := d.eval_move (Cube.comp k.unop r) h (𝟙 J)
      have m : Cube.comp (𝟙 J).unop (Cube.comp k.unop r) = Cube.comp k.unop r :=
        @Category.id_comp Cube _ J.unop ⟨1⟩ _
      rw [m] at t
      simp only [move, (A.obj Z).map_id, ((paths q a).obj Z).map_id, types_id_apply] at t
      rw [x.data.omit_zero k f hf hc hb e]
      exact t.symm }
  over := by
    intro J k Y Z f hf c hc
    exact ((x.data.get k f hf c hc).eval_over _).trans (x.over k f hf c hc)

theorem observe_act (x : PatchInput (proj q a) X I) (r : Chain.Weight I) (f : X ⟶ Y) (k : I ⟶ J) :
    (observe x r).act f k = observe (x.act f k) (Cube.comp k.unop r) := by
  refine PatchInput.ext rfl rfl ?_
  intro K l U V g hg hg' c hc
  exact congrArg (Path.eval (q := q) (a := a) (x.data.get (k ≫ l) (f ≫ g) hg c hc))
    (Category.assoc l.unop k.unop r)

theorem observe_unit (x : Covered (paths q a) X I) (r : Chain.Weight I) :
    observe (Covered.unit (proj q a) x) r = Covered.unit q ⟨_,x.covers,x.val.eval r⟩ := by
  refine PatchInput.ext rfl (x.val.eval_over r).symm ?_
  intro J k Y Z f hf hg c hc
  exact (x.val.eval_move r (f ≫ c.path) k).symm

theorem observe_end (ha : ∀ b, a b ≫ q = 𝟙 W) (x : PatchInput (proj q a) X I) (i : Bool) :
    observe x (Cube.endpoint _ i) = Covered.unit q ⟨_,x.covers,atLabel (a i) x.base⟩ := by
  refine PatchInput.ext rfl (congrArg (fun z => atLabel z x.base) (ha i)).symm ?_
  intro J k Y Z f hf hg c hc
  change Path.eval (q := q) (a := a) (x.data.get k f hf c hc) (Cube.comp k.unop (Cube.endpoint _ i)) =
    move (atLabel (a i) x.base) (f ≫ c.path) k
  rw [Cube.comp_endpoint, ← label_move]
  exact ((x.data.get k f hf c hc).boundary i).trans (congrArg (atLabel (a i)) (x.over k f hf c hc))

abbrev inputs (q : A ⟶ W) (a : Bool → (W ⟶ A)) := PatchInput.all (proj q a)

def observeLine (q : A ⟶ W) (a : Bool → (W ⟶ A)) : Line (inputs q a) (PatchInput.all q) where
  val x r := observe x r
  natural x r f k := by
    refine (PatchInput.move_eq _ _ _).trans ((observe_act _ _ _ _).trans ?_)
    exact congrArg (fun y => observe y _) (PatchInput.move_eq x f k).symm

variable (R : Patching (Projection.ofMap q))

def inputBase (q : A ⟶ W) (a : Bool → (W ⟶ A)) : inputs q a ⟶ W :=
  transformation (P := inputs q a) (W := W) (fun x => x.base)
    (fun x f k => congrArg PatchInput.base (PatchInput.move_eq x f k).symm)

def cap (R : Patching (Projection.ofMap q)) (a : Bool → (W ⟶ A)) : cylinder (inputs q a) ⟶ A :=
  (observeLine q a).traceMap ≫ PatchInput.apply R

open Classical in
def wallValue (R : Patching (Projection.ofMap q)) (z : Value (cylinder (inputs q a)) X I)
    (s : Chain.Weight I) : Value A X I :=
  R.inverse _ z.x.covers (atLabel (a (if z.r = Cube.endpoint _ false then false else true)) z.x.base) s

theorem wallValue_end (z : Value (cylinder (inputs q a)) X I) (s : Chain.Weight I)
    (i : Bool) (e : z.r = Cube.endpoint _ i) :
    wallValue R z s = R.inverse _ z.x.covers (atLabel (a i) z.x.base) s := by
  unfold wallValue
  cases i
  · rw [ite_eq_left e]
  · rw [ite_eq_right (fun h => Raw.endpoint_ne _ (e.symm.trans h))]

theorem edge_cases (z : Value (cylinder P) X I) (h : Face.Full ((edge P).val z)) :
    ∃ i, z.r = Cube.endpoint _ i := by
  rcases cases_edge z h with e | e
  · exact ⟨false,e⟩
  · exact ⟨true,e⟩

variable (ha : ∀ i, a i ≫ q = 𝟙 W)
def patchBox (ha : ∀ i, a i ≫ q = 𝟙 W) :
    Box q (Line.const (parameter (Extent.top (inputs q a)) ≫ inputBase q a)) (edge (inputs q a)) where
  cap := cap R a
  start := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro z
    exact R.patch_over z.x.covers z.x.base (observe z.x z.r).data (observe z.x z.r).over
  tube z _ s := wallValue R z s
  over z h s := by
    obtain ⟨i,e⟩ := edge_cases z h
    rw [wallValue_end R z s i e]
    exact (R.inverse_over _ _ _ _).trans (congrArg (fun d => atLabel d z.x.base) (ha i))
  bottom z h := by
    obtain ⟨i,e⟩ := edge_cases z h
    rw [wallValue_end R z _ i e, R.zero]
    change _ = atLabel (PatchInput.apply R) (observe z.x z.r)
    rw [e]
    exact congrArg (atLabel (PatchInput.apply R)) (observe_end ha z.x i).symm
  natural z h s f k _ := by
    obtain ⟨i,e⟩ := edge_cases z h
    have d : (Side.restrict z f k).r = Cube.endpoint _ i := by
      change Cube.comp k.unop z.r = _
      rw [e, Cube.comp_endpoint]
    rw [Side.move_eq (φ := Extent.top _) z f k, wallValue_end R z s i e,
      wallValue_end R _ _ i d, R.inverse_move, ← label_move]
    simp only [Side.restrict]
    exact congrArg (fun y : PatchInput (proj q a) _ _ => R.inverse _ y.covers
      (atLabel (a i) y.base) (Cube.comp k.unop s)) (PatchInput.move_eq z.x f k).symm

variable {F : HomogeneousOp q} (hF : F.Lawful)

def patched (F : HomogeneousOp q) : Line (inputs q a) A :=
  Line.fromTrace (F.run _ _ (patchBox R ha))

theorem patched_over (hF : F.Lawful) :
    (patched R ha F).Above q (Line.const (inputBase q a)) := by
  intro X I x r
  exact congrArg (fun d : cylinder (inputs q a) ⟶ W => atLabel d (X := X) (I := I) ⟨x,rfl,r⟩)
    (hF.over _ _ (patchBox R ha))

theorem patched_end (hF : F.Lawful) (i : Bool) :
    (patched R ha F).atEnd i = inputBase q a ≫ a i := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  let z : Value (cylinder (inputs q a)) X I := ⟨x,rfl,Cube.endpoint _ i⟩
  exact (hF.full _ _ (patchBox R ha) z (edge_end x i)).trans
    ((wallValue_end R z _ i rfl).trans (R.one _ _ _))

def patchMap (hF : F.Lawful) : inputs q a ⟶ paths q a :=
  abstractPath (inputBase q a) _ (patched_over R ha hF) (patched_end R ha hF)

abbrev units (q : A ⟶ W) (a : Bool → (W ⟶ A)) := Covered.all (paths q a)

def observeCovered (q : A ⟶ W) (a : Bool → (W ⟶ A)) :
    cylinder (units q a) ⟶ Covered.all A :=
  transformation (P := cylinder (units q a)) (W := Covered.all A)
    (fun z => ⟨_,z.x.covers,z.x.val.eval z.r⟩) (by
      intro X Y I J z f k
      rw [Covered.move_eq, Side.move_eq (φ := Extent.top (units q a)) z f k]
      refine Eq.trans ?_ (congrArg (fun x : Covered (paths q a) Y J =>
        (⟨_,x.covers,x.val.eval (Cube.comp k.unop z.r)⟩ : Covered A Y J)) (Covered.move_eq z.x f k).symm)
      simp only [Covered.act]
      rw [Path.eval_move z.x.val z.r f k])

abbrev params (q : A ⟶ W) (a : Bool → (W ⟶ A)) := cylinder (units q a)
abbrev forgetStep (q : A ⟶ W) (a : Bool → (W ⟶ A)) : params q a ⟶ units q a :=
  parameter (Extent.top (units q a))

def extra (q : A ⟶ W) (a : Bool → (W ⟶ A)) : Extent (cylinder (params q a)) :=
  (edge (params q a)).join (((axis (Extent.top (units q a))).reindex
    (parameter (Extent.top (params q a)))).wall true)

abbrev forgetInput (q : A ⟶ W) (a : Bool → (W ⟶ A)) :=
  forgetStep q a ≫ Covered.unitMap (proj q a)

def extraBox (R : Patching (Projection.ofMap q)) (ha : ∀ i, a i ≫ q = 𝟙 W) :
    Box q (Line.const (parameter (Extent.top (params q a)) ≫ forgetInput q a ≫ inputBase q a))
      (extra q a) where
  cap := sideChange (Extent.top (inputs q a)) (forgetInput q a) ≫ cap R a
  start := ((patchBox R ha).reindex (sideChange (Extent.top (inputs q a)) (forgetInput q a))).start
  tube z _ s := R.inverse _ z.x.x.covers (z.x.x.val.eval z.r) s
  over z _ s := (R.inverse_over _ _ _ _).trans (z.x.x.val.eval_over _)
  bottom z _ := by
    rw [R.zero]
    exact congrArg (atLabel (PatchInput.apply R)) (observe_unit z.x.x z.r).symm
  natural z _ s f k _ := by
    let m := sideChange (Extent.top (units q a)) (forgetStep q a) ≫ observeCovered q a
    exact ((Covered.inverseLine (𝟙 A) R).reindex m).natural z s f k

def adjusted (F : HomogeneousOp q) : Line (params q a) A :=
  Line.fromTrace (F.run _ _ (extraBox R ha))

theorem adjusted_over (hF : F.Lawful) :
    (adjusted R ha F).Above q (Line.const (forgetInput q a ≫ inputBase q a)) := by
  intro X I x r
  exact congrArg (fun d : cylinder (params q a) ⟶ W => atLabel d (X := X) (I := I) ⟨x,rfl,r⟩)
    (hF.over _ _ (extraBox R ha))

theorem adjusted_full (hF : F.Lawful) (z : Value (cylinder (params q a)) X I)
    (h : Face.Full ((extra q a).val z)) :
    (adjusted R ha F).val z.x z.r = z.x.x.val.eval z.r :=
  (hF.full _ _ (extraBox R ha) z h).trans (R.one _ _ _)

theorem adjusted_end (hF : F.Lawful) (i : Bool) :
    (adjusted R ha F).atEnd i = (forgetInput q a ≫ inputBase q a) ≫ a i := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  let z : Value (cylinder (params q a)) X I := ⟨x,rfl,Cube.endpoint _ i⟩
  exact (adjusted_full R ha hF z ((Face.full_join _ _).mpr (.inl (edge_end x i)))).trans
    (x.x.val.boundary i)

def inverse (hF : F.Lawful) : Line (units q a) (paths q a) :=
  Line.fromTrace (abstractPath _ _ (adjusted_over R ha hF) (adjusted_end R ha hF))

def insert (P : Ordinary.{u}) (i : Bool) : P ⟶ cylinder P :=
  sectionOn (Extent.top P) (𝟙 P) (fun _ => rfl) (.endpt P i)

theorem extra_zero (q : A ⟶ W) (a : Bool → (W ⟶ A)) :
    (extra q a).reindex (sideChange (Extent.top (params q a)) (insert (units q a) false)) =
      (edge (inputs q a)).reindex (sideChange (Extent.top (inputs q a)) (Covered.unitMap (proj q a))) := by
  unfold Extent.reindex
  congr 1
  funext X I x
  apply Face.Carrier.ext
  intro ρ
  change (_ || false) = _
  exact Bool.or_false _

theorem adjusted_zero (hF : F.Lawful) :
    (adjusted R ha F).reindex (insert (units q a) false) =
      (patched R ha F).reindex (Covered.unitMap (proj q a)) := by
  let m := sideChange (Extent.top (params q a)) (insert (units q a) false)
  let n := sideChange (Extent.top (inputs q a)) (Covered.unitMap (proj q a))
  have e : m ≫ F.run _ _ (extraBox R ha) = n ≫ F.run _ _ (patchBox R ha) := by
    rw [hF.uniform, hF.uniform]
    refine F.run_congr _ rfl (extra_zero q a) rfl ?_
    intro X I z hx hy s
    obtain ⟨i,d⟩ := edge_cases (atLabel n z) hy
    refine Eq.trans ?_ (wallValue_end R (atLabel n z) s i d).symm
    change z.r = Cube.endpoint _ i at d
    exact congrArg (fun y => R.inverse _ z.x.covers y s)
      ((congrArg z.x.val.eval d).trans (z.x.val.boundary i))
  apply Line.ext
  intro X I x r
  exact congrArg (fun d : cylinder (units q a) ⟶ A => atLabel d (X := X) (I := I) ⟨x,rfl,r⟩) e

theorem inverse_eval (hF : F.Lawful) (i : Bool) :
    eval ((inverse R ha hF).atEnd i) = (adjusted R ha F).reindex (insert (units q a) i) := by
  exact congrArg (fun L => Line.reindex L (insert (units q a) i))
    (eval_abstractPath _ _ (adjusted_over R ha hF) (adjusted_end R ha hF))

theorem paths_ext {t u : P ⟶ paths q a} (b : t ≫ proj q a = u ≫ proj q a)
    (e : eval t = eval u) : t = u := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  refine Path.ext (congrArg (fun m => atLabel m x) b) ?_
  have d (v : P ⟶ paths q a) :
      (eval v).val (move x (𝟙 X) (Presheaf.dropOpp I)) (Cube.fresh I.unop) = (atLabel v x).body := by
    change (atLabel v _).eval _ = _
    rw [label_move]
    exact recover_body _
  rw [← d t, ← d u, e]

theorem inverse_zero (hF : F.Lawful) :
    (inverse R ha hF).atEnd false = Covered.unitMap (proj q a) ≫ patchMap R ha hF := by
  refine paths_ext ?_ ?_
  · rfl
  rw [inverse_eval, adjusted_zero R ha hF, eval_reindex, patchMap, eval_abstractPath]

theorem inverse_one (hF : F.Lawful) :
    (inverse R ha hF).atEnd true = Covered.forget (paths q a) := by
  refine paths_ext ?_ ?_
  · rfl
  rw [inverse_eval]
  apply Line.ext
  intro X I x r
  let z : Value (cylinder (params q a)) X I := ⟨⟨x,rfl,Cube.endpoint _ true⟩,rfl,r⟩
  exact adjusted_full R ha hF z ((Face.full_join _ _).mpr
    (.inr ((Face.full_endpoint_iff _ _).mpr rfl)))

def patching (hF : F.Lawful) : Patching (Projection.ofMap (proj q a)) where
  patch hs w d hd := atLabel (patchMap R ha hF) ⟨_,hs,w,d,hd⟩
  patch_over _ _ _ _ := rfl
  patch_move hs w d hd f k := by
    let x : PatchInput (proj q a) _ _ := ⟨_,hs,w,d,hd⟩
    exact (label_move (patchMap R ha hF) x f k).symm.trans
      (congrArg (atLabel (patchMap R ha hF)) (PatchInput.move_eq x f k))
  inverse S hs x s := (inverse R ha hF).val ⟨S,hs,x⟩ s
  inverse_over _ _ _ _ := rfl
  zero S hs x := congrArg (fun d : units q a ⟶ paths q a => atLabel d ⟨S,hs,x⟩)
    (inverse_zero R ha hF)
  one S hs x := congrArg (fun d : units q a ⟶ paths q a => atLabel d ⟨S,hs,x⟩)
    (inverse_one R ha hF)
  inverse_move S hs x s f k := by
    let z : Covered (paths q a) _ _ := ⟨S,hs,x⟩
    exact ((inverse R ha hF).natural z s f k).trans
      (congrArg (fun y => (inverse R ha hF).val y _) (Covered.move_eq z f k))

end SquareKit.Cubical.SmoothModes.Vertical
