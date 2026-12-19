import SquareKit.Internal.Cubical.SmoothFlatCodes
import SquareKit.Internal.Cubical.SmoothBasedDecode

/-! Apply the generic Flat name to a classified input. Use this
choice for Flat of Path, on the terms as well as the types. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Types
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Decoding Flat
universe u
variable {K : Context.{u+1}} {A : Ordinary.{u+1}} {p : A ⟶ δ K}
    {P : LocalOperations p} (N : LocalCode P decoderOps.{u})

def flatten := flatName.pre (Flat.square (classified N))

theorem flattened : (flatten N).code = delta (N.code.app here ≫ nextType) ≫ Flat.eval PatchCode.V := by
  change delta (N.code.app here) ≫ flatName.code = _
  have a := (raw_eval flatName.code).symm
  exact (congrArg (delta (N.code.app here) ≫ ·) a).trans (Category.assoc _ _ _).symm

theorem flattened_map : (flatten N).map = flatMap (classified N) ≫ pullback.fst _ _ := by
  change Flat.change (classified N) ≫ flatName.map = _
  have e : nextMap.{u} ≫ pullback.fst _ _ = flatName.map := square.lift_fst _ _ _
  erw [flatMap, Category.assoc, e]

theorem flattened_box {X : Context.{u+1}} (x : δ X ⟶ A) :
    introMap p x ≫ (flatten N).map =
      introMap family (x ≫ classifying N) ≫ nextMap ≫ pullback.fst _ _ := by
  erw [flattened_map, introMap, Category.assoc, ← Category.assoc (box p), Types.box_pre (classified N),
    introMap, raw.map_comp]
  simp only [Category.assoc]

variable {a : Bool → (δ K ⟶ A)} (ha : ∀ j, a j ≫ p = 𝟙 _) (s : SmallFibers.{u+1,u} p)
    (Q : LocalOperations p)
def pathName := classifyLocal (Vertical.small_fibers s) (Flat.pathOps ha Q)

variable {J : Context.{u+1}} {B : Ordinary.{u+1}} {q : B ⟶ δ J} {m : B ⟶ A} {k : J ⟶ K}
    (h : IsPullback m q p (delta k))

theorem flatten_pre :
    (flatten (N.pre h)).code = delta k ≫ (flatten N).code ∧
    (flatten (N.pre h)).map = Flat.change h ≫ (flatten N).map := by
  constructor
  · erw [flattened, flattened, ← Category.assoc]
    rfl
  · erw [flattened_map, flattened_map, ← Category.assoc]
    apply congrArg (· ≫ pullback.fst _ _)
    refine Eq.trans ?_ (flat_pre h (classified N))
    exact congrArg (· ≫ nextMap)
      (Flat.change_eq (classified (N.pre h)) (Flat.composite h (classified N)) (classifying_pre N h))

abbrev term {t : J ⟶ K} (x : δ J ⟶ A) (e : x ≫ p = delta t) :
    FlatCodes.Value flatCodes.{u} (delta (t ≫ N.code.app here)) :=
  ⟨x ≫ classifying N, by erw [Category.assoc, (classified N).w, ← Category.assoc, e]; rfl⟩

theorem compositional_box {t : J ⟶ K} (x : δ J ⟶ A) (e : x ≫ p = delta t) :
    introMap p x ≫ (flatten N).map = (term N x e).box.val ≫ pullback.fst _ _ :=
  (flattened_box N x).trans (Category.assoc _ _ _).symm


section
variable {A B C : Ordinary.{u+1}} {p : A ⟶ δ K} {q : B ⟶ δ (A.obj here)}
    {m : B ⟶ A} (h : IsPullback m q p (delta (p.app here)))
    {t : C ⟶ δ (B.obj here)} {j : C ⟶ B} {x : δ (A.obj here) ⟶ B}
    {a : Bool → (δ (B.obj here) ⟶ C)} (M : Marked q x t j a)
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
abbrev path := pathName M.over (SmallFibers.pull (SmallFibers.pull s h) M.square)
  ((P.pull h).pull M.square)
variable (D : NamedCode h (flatten (path h M P s)))

theorem at_code :
    (box q ≫ D.first) ≫ D.outerCode.code =
      delta ((path h M P s).code.app here ≫ nextType) ≫ Flat.eval PatchCode.V :=
  D.branch.trans (flattened _)

theorem at_term {t' : J ⟶ B.obj here} (w : δ J ⟶ Vertical.paths t a)
    (e : w ≫ Vertical.proj t a = delta t') :
    (introMap (Vertical.proj t a) w ≫ D.innerCode.unit ≫ D.outerCode.unit) ≫ D.outerCode.front =
      (term (path h M P s) w e).box.val ≫ pullback.fst _ _ := by
  erw [Category.assoc, D.restrict.map]
  exact compositional_box (path h M P s) w e
end

def own : LocalCode operations.{u} decoderOps.{u} :=
  ⟨⟨_, _, square, rfl⟩, rfl⟩

theorem own_identity : classifying own.{u} = 𝟙 _ := by
  apply square.hom_ext
  · erw [classifying, IsPullback.lift_fst, Category.id_comp]
    rfl
  · erw [(classified _).w, Category.id_comp]
    exact (congrArg (pullback.snd _ _ ≫ ·) (Flat.raw_eval_id PatchCode.V)).trans (Category.comp_id _)
end SquareKit.Cubical.SmoothModes.Crisp.Types
