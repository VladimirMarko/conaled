import SquareKit.Internal.Cubical.SmoothEquivBoundary

/-! Families at the two ends of a cylinder. A point on the full
boundary has exactly one endpoint tag, stable under substitution. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Ends
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree Box PathStart
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
    {A W B : Ordinary.{u}} {T U : Bool → Ordinary.{u}}

abbrev Points (T : Bool → Ordinary.{u}) (X : Siteᵒᵖ) (I : Cubeᵒᵖ) := Σ i : Bool, Value (T i) X I

def pair (T : Bool → Ordinary.{u}) : Ordinary.{u} :=
  Functor.curry.obj ({
    obj x := Points T x.1 x.2
    map f := TypeCat.ofHom fun x => ⟨x.1, move x.2 f.1 f.2⟩
    map_id _ := ConcreteCategory.hom_ext _ _ fun x =>
      congrArg (fun a => (⟨x.1, a⟩ : Points T _ _)) (move_id x.2)
    map_comp f g := ConcreteCategory.hom_ext _ _ fun x =>
      congrArg (fun a => (⟨x.1, a⟩ : Points T _ _)) (move_move x.2 f.1 f.2 g.1 g.2).symm
  } : Siteᵒᵖ × Cubeᵒᵖ ⥤ Type u)

theorem pair_move (x : Points T X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (W := pair T) x f k = ⟨x.1, move x.2 f k⟩ := by
  refine congrArg (fun a => (⟨x.1, a⟩ : Points T _ _)) ?_
  change move (move x.2 f (𝟙 I)) (𝟙 Y) k = _
  rw [move_move, Category.comp_id, Category.id_comp]

def inj (T : Bool → Ordinary.{u}) (i : Bool) : T i ⟶ pair T :=
  transformation (P := T i) (W := pair T) (fun x => ⟨i, x⟩) (fun x f k => pair_move (T := T) ⟨i, x⟩ f k)

def join (f : ∀ i, T i ⟶ A) : pair T ⟶ A :=
  transformation (P := pair T) (W := A) (fun x => atLabel (f x.1) x.2) (by
    intro X Y I J x g k
    erw [pair_move]
    exact (label_move (f x.1) x.2 g k).symm)

def insert (W : Ordinary.{u}) (i : Bool) : W ⟶ (edge W).part :=
  (edge W).into (Vertical.insert W i) (fun x => Vertical.edge_end x i)

def boundary (W : Ordinary.{u}) : pair (fun _ => W) ⟶ (edge W).part :=
  join (T := fun _ => W) (insert W)

instance (W : Ordinary.{u}) : IsIso (boundary W) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro X
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro I
  apply (isIso_iff_bijective _).mpr
  constructor
  · intro x y h
    have j : Cube.endpoint I.unop x.1 = Cube.endpoint I.unop y.1 :=
      congrArg (fun z : Extent.Part (edge W) X I => z.val.r) h
    have k : x.2 = y.2 := congrArg (fun z : Extent.Part (edge W) X I => z.val.x) h
    have e : x.1 = y.1 := by
      cases a : x.1 <;> cases b : y.1 <;> rw [a, b] at j
      · exact False.elim (Raw.endpoint_ne _ j.symm)
      · exact False.elim (Raw.endpoint_ne _ j)
    exact Sigma.ext e (heq_of_eq k)
  · intro z
    rcases cases_edge z.val z.property with h | h
    · exact ⟨⟨false, z.val.x⟩, Subtype.ext (Side.ext rfl h.symm)⟩
    · exact ⟨⟨true, z.val.x⟩, Subtype.ext (Side.ext rfl h.symm)⟩

def atEnds (c : Bool → (W ⟶ A)) : (edge W).part ⟶ A :=
  inv (boundary W) ≫ join (T := fun _ => W) c

theorem insert_atEnds (c : Bool → (W ⟶ A)) (i : Bool) :
    insert W i ≫ atEnds c = c i := by
  change (inj (fun _ => W) i ≫ boundary W) ≫ _ = _
  rw [Category.assoc, atEnds, IsIso.hom_inv_id_assoc]
  rfl

abbrev display (t : ∀ i, T i ⟶ W) := join (fun i => t i ≫ insert W i)

theorem square {a : A ⟶ B} (t : ∀ i, T i ⟶ W) (c : Bool → (W ⟶ B))
    (b : ∀ i, T i ⟶ A) (q : ∀ i, IsPullback (b i) (t i) a (c i)) :
    IsPullback (join b) (display t) a (atEnds c) := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply IsPullback.of_forall_isPullback_app
  intro I
  rw [Types.isPullback_iff]
  constructor
  · ext x
    exact (Patching.square (q x.1).w x.2).trans
      (congrArg (fun m => atLabel m (atLabel (t x.1) x.2)) (insert_atEnds c x.1).symm)
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have r : (⟨i, atLabel (t i) x⟩ : Points (fun _ => W) X I) = ⟨j, atLabel (t j) y⟩ :=
      (mono_iff_injective (atLabel (boundary W) (X := X) (I := I))).mp (by infer_instance) h.2
    have u : i = j := congrArg Sigma.fst r
    subst j
    exact congrArg (fun z => (⟨i, z⟩ : Points T X I))
      (Types.ext_of_isPullback (((q i).app X).app I) h.1 (Sigma.mk.inj r).2.eq)
  · intro x z h
    obtain ⟨⟨i, w⟩, rfl⟩ := (epi_iff_surjective (atLabel (boundary W) (X := X) (I := I))).mp
      (by infer_instance) z
    obtain ⟨y, r, s⟩ := Types.exists_of_isPullback (((q i).app X).app I) x w
      (h.trans (congrArg (fun m => atLabel m w) (insert_atEnds c i)))
    exact ⟨⟨i, y⟩, r, congrArg (atLabel (insert W i)) s⟩

theorem side_square (a : A ⟶ W) :
    IsPullback (join (T := fun _ => A) (Vertical.insert A)) (display (T := fun _ => A) (fun _ => a))
      (cylinderMap a) (edge W).incl := by
  have q : IsPullback (boundary A) (display (T := fun _ => A) (fun _ => a))
      ((edge W).along (cylinderMap a)) (𝟙 _) := IsPullback.of_horiz_isIso ⟨rfl⟩
  exact q.paste_horiz ((edge W).along_square (cylinderMap a)).flip

abbrev map (f : ∀ i, T i ⟶ U i) := join (fun i => f i ≫ inj U i)

def lines (L : ∀ i, Line (T i) (T i)) : Line (pair T) (pair T) where
  val x r := ⟨x.1, (L x.1).val x.2 r⟩
  natural x r f k := by
    erw [pair_move, pair_move]
    exact congrArg (fun z => (⟨x.1, z⟩ : Points T _ _)) ((L x.1).natural x.2 r f k)

theorem hom_ext {g h : pair T ⟶ A} (e : ∀ i, inj T i ≫ g = inj T i ≫ h) : g = h := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg (fun m => atLabel m x.2) (e x.1)

def inverse {t : ∀ i, T i ⟶ W} {a : ∀ i, U i ⟶ W} {e : ∀ i, T i ⟶ U i}
    (v : ∀ i, VerticalInverse (t i) (a i) (e i)) :
    VerticalInverse (display t) (display a) (map e) where
  over := hom_ext fun i => congrArg (· ≫ insert W i) (v i).over
  inv := map (fun i => (v i).inv)
  inv_over := hom_ext fun i => congrArg (· ≫ insert W i) (v i).inv_over
  left := lines (fun i => (v i).left)
  left_over x r := congrArg (atLabel (insert W x.1)) ((v x.1).left_over x.2 r)
  left_start := hom_ext fun i => congrArg (· ≫ inj T i) (v i).left_start
  left_finish := hom_ext fun i => congrArg (· ≫ inj T i) (v i).left_finish
  right := lines (fun i => (v i).right)
  right_over x r := congrArg (atLabel (insert W x.1)) ((v x.1).right_over x.2 r)
  right_start := hom_ext fun i => congrArg (· ≫ inj U i) (v i).right_start
  right_finish := hom_ext fun i => congrArg (· ≫ inj U i) (v i).right_finish

end SquareKit.Cubical.SmoothModes.Ends
