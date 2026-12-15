import Applications.Containers.Path
import Applications.Parallel.ScanSearch

/-! Scan plan continuations are paths through the recursive layer of the recipe. -/
namespace Applications.Parallel.ScanDerivative
open Applications.Containers

inductive Tag where
  | empty | leaf | prod | comp

@[reducible] def Child : Tag → Type
  | .empty | .leaf => Empty
  | .prod | .comp => Bool

abbrev recipe : Container := ⟨Tag,Child⟩

def roll : recipe.Obj ScanPlan ≃ ScanPlan where
  toFun
    | ⟨.empty,_⟩ => .empty
    | ⟨.leaf,_⟩ => .leaf
    | ⟨.prod,y⟩ => .prod (y false) (y true)
    | ⟨.comp,y⟩ => .comp (y false) (y true)
  invFun
    | .empty => ⟨.empty,Empty.elim⟩
    | .leaf => ⟨.leaf,Empty.elim⟩
    | .prod p q => ⟨.prod,fun b => if b then q else p⟩
    | .comp p q => ⟨.comp,fun b => if b then q else p⟩
  left_inv := by
    rintro ⟨s,y⟩
    cases s <;> refine Sigma.ext rfl (heq_of_eq ?_) <;> funext b <;> cases b <;> rfl
  right_inv p := by cases p <;> rfl

abbrev Frame := Path.Frame recipe ScanPlan

def encode : ScanSearch.Frame → Frame
  | .prodLeft q => ⟨⟨.prod,false⟩,fun _ => q⟩
  | .prodRight q => ⟨⟨.prod,true⟩,fun _ => q⟩
  | .compOuter q => ⟨⟨.comp,false⟩,fun _ => q⟩
  | .compInner q => ⟨⟨.comp,true⟩,fun _ => q⟩

def frames : ScanSearch.Frame ≃ Frame where
  toFun := encode
  invFun
    | ⟨⟨.empty,p⟩,_⟩ => nomatch p
    | ⟨⟨.leaf,p⟩,_⟩ => nomatch p
    | ⟨⟨.prod,false⟩,y⟩ => .prodLeft (y ⟨true,by decide⟩)
    | ⟨⟨.prod,true⟩,y⟩ => .prodRight (y ⟨false,by decide⟩)
    | ⟨⟨.comp,false⟩,y⟩ => .compOuter (y ⟨true,by decide⟩)
    | ⟨⟨.comp,true⟩,y⟩ => .compInner (y ⟨false,by decide⟩)
  left_inv f := by cases f <;> rfl
  right_inv := by
    rintro ⟨⟨s,p⟩,k⟩
    cases s <;> cases p <;> refine Sigma.ext rfl (heq_of_eq ?_) <;>
      funext j <;> rcases j with ⟨b,e⟩ <;> cases b <;> first | rfl | exact (e rfl).elim

theorem apply_frame (f : ScanSearch.Frame) (p : ScanPlan) :
    roll (Path.layer (frames f) p) = f.apply p := by
  have l (q : ScanPlan) : (fill (I := Bool) ⟨false,fun _ => q⟩ p false,
      fill (I := Bool) ⟨false,fun _ => q⟩ p true) = (p,q) :=
    Prod.ext (at_hole _ _) (away _ _ true (by simp))
  have r (q : ScanPlan) : (fill (I := Bool) ⟨true,fun _ => q⟩ p false,
      fill (I := Bool) ⟨true,fun _ => q⟩ p true) = (q,p) :=
    Prod.ext (away _ _ false (by simp)) (at_hole _ _)
  cases f with
  | prodLeft q => exact congrArg (Function.uncurry ScanPlan.prod) (l q)
  | prodRight q => exact congrArg (Function.uncurry ScanPlan.prod) (r q)
  | compOuter q => exact congrArg (Function.uncurry ScanPlan.comp) (l q)
  | compInner q => exact congrArg (Function.uncurry ScanPlan.comp) (r q)

theorem plug_path (fs : List ScanSearch.Frame) (p : ScanPlan) :
    Path.rebuild roll (fs.map frames) p = ScanSearch.plug fs p := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change roll (Path.layer (frames f) (Path.rebuild roll (fs.map frames) p)) = _
    rw [ih,apply_frame]
    rfl

theorem plug_append (fs gs : List ScanSearch.Frame) (p : ScanPlan) :
    ScanSearch.plug (fs ++ gs) p = ScanSearch.plug fs (ScanSearch.plug gs p) := by
  rw [← plug_path, List.map_append, Path.rebuild_append, plug_path, plug_path]

theorem bounded (alphabet fs : List ScanSearch.Frame) (n : ℕ) :
    fs ∈ ScanSearch.contexts alphabet n ↔
      (fs.map frames).length ≤ n ∧ ∀ f ∈ fs.map frames, f ∈ alphabet.map frames := by
  rw [ScanSearch.mem_contexts,List.length_map]
  apply and_congr_right
  intro _
  constructor
  · intro h f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    exact List.mem_map.mpr ⟨a,h a ha,rfl⟩
  · intro h f hf
    obtain ⟨a,ha,e⟩ := List.mem_map.mp (h (frames f) (List.mem_map.mpr ⟨f,hf,rfl⟩))
    exact frames.injective e ▸ ha

noncomputable def positions : List ScanSearch.Frame × ScanPlan ≃
    {z : ScanPlan × List recipe.Idx // Path.Valid roll z.1 z.2} :=
  (Equiv.prodCongr (Equiv.listEquivOfEquiv frames) (Equiv.refl _)).trans
    (Path.locations roll)

theorem positions_plan (fs : List ScanSearch.Frame) (p : ScanPlan) :
    (positions (fs,p)).1 = (ScanSearch.plug fs p,fs.map (Path.address ∘ frames)) := by
  rw [← plug_path,← List.map_map]
  rfl

def shapeLayer : recipe.Obj Shape → Shape
  | ⟨.empty,_⟩ => .empty
  | ⟨.leaf,_⟩ => .leaf
  | ⟨.prod,y⟩ => .prod (y false) (y true)
  | ⟨.comp,y⟩ => (y false).subst (y true)

theorem reuse_shapes (fs : List ScanSearch.Frame) (p : ScanPlan)
    (cache : List (Path.Frame recipe Shape))
    (ok : cache = (fs.map frames).map ((D recipe).map ScanPlan.shape)) :
    (ScanSearch.plug fs p).shape = Path.rebuild shapeLayer cache p.shape := by
  rw [← plug_path]
  apply Path.reuse roll shapeLayer ScanPlan.shape _ _ _ ok
  rintro ⟨s,y⟩
  cases s <;> rfl

end Applications.Parallel.ScanDerivative
