import Applications.Orbifolds.VerticalAction

/-! Change the parameter of the vertical diagram, including its comparison arrow. -/
noncomputable section
namespace Orbifolds.CircleChange
open CategoryTheory Limits SquareKit SmoothAlgebra TangentStages VerticalAction FormalCircle
open SourceLifts
attribute [local instance] DualExtension.smoothStructure

variable {A B C : Alg}
abbrev scalar (f : A ⟶ B) := (hom f).toAlgHom.toRingHom
abbrev thick (f : A ⟶ B) := scalar (D.map f)
abbrev Raw (R : Type) [CommRing R] :=
  CategoricalPullback (project (DualNumber R)).toFunctor (zero R).toFunctor
abbrev normal (R : Type) [CommRing R] :=
  VerticalStack.comparison (project (DualNumber R)).toFunctor (splitZero R)

variable (f : A ⟶ B)

theorem constant (x : A.Carrier) :
    thick f (constants _ x) = constants _ (scalar f x) :=
  TrivSqZeroExt.ext rfl (scalar f).map_zero

private theorem zero_label (g : Rot A.Carrier) :
    FormalCircle.map (thick f) ((zero _).labels g) =
      (zero _).labels (FormalCircle.map (scalar f) g) :=
  Rot.ext (constant f _) (constant f _)

private def cell (x : Raw A.Carrier) :
    (project (DualNumber B.Carrier)).toFunctor.obj ((changeOne (thick f)).toFunctor.obj x.fst) ≅
    (zero B.Carrier).toFunctor.obj ((changeBase (scalar f)).toFunctor.obj x.snd) :=
  (changeBase (thick f)).toFunctor.mapIso x.iso ≪≫
    eqToIso (SourceLifts.Point.ext (Prod.ext (constant f _) (constant f _)))

private theorem transport_label {R : Type} [CommRing R] {a b : SourceLifts.Point (ordinary R)}
    (e : a = b) : (eqToHom e).label = 1 := by subst b; rfl

private theorem cell_label (x : Raw A.Carrier) :
    (cell f x).hom.label = FormalCircle.map (thick f) x.iso.hom.label := by
  have aux {a b c : SourceLifts.Point (ordinary (DualNumber B.Carrier))} (i : a ≅ b) (e : b = c) :
      (i ≪≫ eqToIso e).hom.label = i.hom.label := by
    change (eqToHom e).label * i.hom.label = _
    rw [transport_label,one_mul]
  exact aux ((changeBase (thick f)).toFunctor.mapIso x.iso) _

def raw (f : A ⟶ B) : Raw A.Carrier ⥤ Raw B.Carrier where
  obj x := ⟨(changeOne (thick f)).toFunctor.obj x.fst,
    (changeBase (scalar f)).toFunctor.obj x.snd,cell f x⟩
  map {x y} g := ⟨(changeOne (thick f)).toFunctor.map g.fst,
    (changeBase (scalar f)).toFunctor.map g.snd,by
      apply SourceLifts.Arrow.ext
      change (cell f y).hom.label * FormalCircle.map (thick f) g.fst.label.1 =
        (zero _).labels (FormalCircle.map (scalar f) g.snd.label) * (cell f x).hom.label
      rw [cell_label,cell_label,← zero_label]
      refine (FormalCircle.map_mul (thick f) _ _).symm.trans (Eq.trans ?_ (FormalCircle.map_mul (thick f) _ _))
      exact congrArg (FormalCircle.map (thick f)) (congrArg SourceLifts.Arrow.label g.w)⟩
  map_id _ := CategoricalPullback.hom_ext ((changeOne _).toFunctor.map_id _)
    ((changeBase _).toFunctor.map_id _)
  map_comp _ _ := CategoricalPullback.hom_ext ((changeOne _).toFunctor.map_comp _ _)
    ((changeBase _).toFunctor.map_comp _ _)

private theorem velocity_transport {R : Type} [CommRing R] {a b : SourceLifts.Point (lifted R)}
    (e : a = b) : (eqToHom e).label = 1 := by subst b; rfl

private theorem mix_point (x : SourceLifts.Point (pairs A.Carrier)) :
    (((vertical_square _).compare ⋙ raw f).obj x).fst =
      (((changePairs (scalar f)).toFunctor ⋙ (vertical_square _).compare).obj x).fst :=
  SourceLifts.Point.ext (mix_change A B f 1 x.val).1.symm

def rawSquare :
    (vertical_square _).compare ⋙ raw f ≅
      (changePairs (scalar f)).toFunctor ⋙ (vertical_square _).compare :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (eqToIso (mix_point f x))
    (Iso.refl ((changeBase (scalar f)).toFunctor.obj ((VerticalAction.base A.Carrier).toFunctor.obj x))) (by
      apply SourceLifts.Arrow.ext
      change 1 * (eqToHom (mix_point f x)).label.1 =
        (zero B.Carrier).labels 1 * (cell f ((vertical_square _).compare.obj x)).hom.label
      rw [velocity_transport,cell_label,map_one]
      exact congrArg (fun g : Rot (DualNumber B.Carrier) => 1*g) (map_unit (thick f)).symm))
    (by
      intro x y g
      apply CategoricalPullback.hom_ext <;> apply SourceLifts.Arrow.ext
      · change (eqToHom (mix_point f y)).label *
            (changeOne (thick f)).labels ((mix _).labels g.label) =
          (mix _).labels ((changePairs (scalar f)).labels g.label) * (eqToHom (mix_point f x)).label
        rw [velocity_transport,velocity_transport,one_mul,mul_one]
        exact (mix_change A B f g.label x.val).2.symm
      · exact (one_mul _).trans (mul_one _).symm)

def normalized : NormalTarget A.Carrier ⥤ NormalTarget B.Carrier :=
  (normal _).functor ⋙ raw f ⋙ (normal _).inverse

def normalSquare :
    (vertical_square _).compare ⋙ (normal _).inverse ⋙ normalized f ≅
      (changePairs (scalar f)).toFunctor ⋙ (vertical_square _).compare ⋙ (normal _).inverse :=
  Functor.isoWhiskerLeft (vertical_square _).compare
    (Functor.isoWhiskerRight (normal _).counitIso (raw f ⋙ (normal _).inverse)) ≪≫
    Functor.isoWhiskerRight (rawSquare f) (normal _).inverse

/-- Unit and composition on the vertical pullback before normalization. -/
def rawUnit (A : Alg) : raw (𝟙 A) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl x.fst)
    (Iso.refl x.snd) (by
      apply SourceLifts.Arrow.ext
      change x.iso.hom.label * 1 = (zero _).labels 1 * (cell (𝟙 A) x).hom.label
      rw [cell_label,map_one,one_mul,mul_one]
      rfl)) (by
      intro x y g
      apply CategoricalPullback.hom_ext <;> apply SourceLifts.Arrow.ext <;>
        exact (one_mul _).trans (mul_one _).symm)

def rawComp (g : B ⟶ C) : raw f ⋙ raw g ≅ raw (f ≫ g) :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (Iso.refl ((raw (f ≫ g)).obj x).fst) (Iso.refl ((raw (f ≫ g)).obj x).snd) (by
      apply SourceLifts.Arrow.ext
      change (cell (f ≫ g) x).hom.label * 1 =
        (zero _).labels 1 * (cell g ((raw f).obj x)).hom.label
      rw [cell_label,cell_label,map_one,one_mul,mul_one]
      change _ = FormalCircle.map (thick g) (cell f x).hom.label
      rw [cell_label]
      rfl)) (by
      intro x y h
      apply CategoricalPullback.hom_ext <;> apply SourceLifts.Arrow.ext <;>
        exact (one_mul _).trans (mul_one _).symm)

theorem square_id (A : Alg) :
    rawSquare (𝟙 A) = Functor.isoWhiskerLeft (vertical_square _).compare (rawUnit A) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  apply CategoricalPullback.hom_ext <;> apply SourceLifts.Arrow.ext
  · exact velocity_transport (mix_point (𝟙 A) x)
  · rfl

theorem square_comp (g : B ⟶ C) :
    Functor.isoWhiskerLeft (vertical_square _).compare (rawComp f g) ≪≫ rawSquare (f ≫ g) =
      Functor.isoWhiskerRight (rawSquare f) (raw g) ≪≫
        Functor.isoWhiskerLeft (changePairs (scalar f)).toFunctor (rawSquare g) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  apply CategoricalPullback.hom_ext <;> apply SourceLifts.Arrow.ext
  · change (eqToHom (mix_point (f ≫ g) x)).label * 1 =
      (eqToHom (mix_point g ((changePairs (scalar f)).toFunctor.obj x))).label *
        (changeOne (thick g)).labels (eqToHom (mix_point f x)).label
    rw [velocity_transport,velocity_transport,velocity_transport,map_one]
  · exact congrArg (fun z : Rot C.Carrier => 1*z) (map_unit (scalar g)).symm

theorem sum_id (A : Alg) :
    sumSquare (scalar (𝟙 A)) = Iso.refl (add A.Carrier).toFunctor := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  apply SourceLifts.Arrow.ext
  exact velocity_transport (SourceLifts.Point.ext (sum_change (scalar (𝟙 A)) 1 x.val).1)

theorem sum_comp (g : B ⟶ C) :
    sumSquare (scalar (f ≫ g)) =
      Functor.isoWhiskerLeft (changePairs (scalar f)).toFunctor (sumSquare (scalar g)) ≪≫
      Functor.isoWhiskerRight (sumSquare (scalar f)) (changeOne (scalar g)).toFunctor := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  apply SourceLifts.Arrow.ext
  have step {S T : Type} [CommRing S] [CommRing T] (k : S →+* T)
      (p : SourceLifts.Point (pairs S)) : ((sumSquare k).hom.app p).label = 1 :=
    velocity_transport (SourceLifts.Point.ext (sum_change k 1 p.val).1)
  change ((sumSquare _).hom.app x).label =
    (changeOne (scalar g)).labels (((sumSquare (scalar f)).hom.app x).label) *
      ((sumSquare (scalar g)).hom.app ((changePairs (scalar f)).toFunctor.obj x)).label
  rw [step,step,step,map_one,one_mul]

section
variable {X Y Z P Q R : Type} [Category X] [Category Y] [Category Z]
  [Category P] [Category Q] [Category R]
variable {a : X ≌ P} {b : Y ≌ Q} {c : Z ≌ R}
  {F : X ⥤ Y} {G : Y ⥤ Z} {U : P ⥤ Q} {V : Q ⥤ R}

/-- Move a comparison across the chosen quasi-inverses at its endpoints.
Use the inverse counit at the source and inverse unit at the target. -/
def transfer (a : X ≌ P) (b : Y ≌ Q) (F : X ⥤ Y) (U : P ⥤ Q)
    (i : a.functor ⋙ U ≅ F ⋙ b.functor) :
    U ⋙ b.inverse ≅ a.inverse ⋙ F :=
  Functor.isoWhiskerRight a.counitIso.symm (U ⋙ b.inverse) ≪≫
  Functor.isoWhiskerLeft a.inverse (Functor.isoWhiskerRight i b.inverse ≪≫
    Functor.isoWhiskerLeft F b.unitIso.symm)

theorem transfer_id (a : X ≌ P) :
    transfer a a (𝟭 X) (𝟭 P) (Iso.refl _) = Iso.refl _ := by
  ext
  simp [transfer]

theorem transfer_comp (i : a.functor ⋙ U ≅ F ⋙ b.functor)
    (j : b.functor ⋙ V ≅ G ⋙ c.functor) :
    transfer a c (F ⋙ G) (U ⋙ V)
      (Functor.isoWhiskerRight i V ≪≫ Functor.isoWhiskerLeft F j) =
    Functor.isoWhiskerLeft U (transfer b c G V j) ≪≫
      Functor.isoWhiskerRight (transfer a b F U i) G := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp [transfer]

  let l := Functor.isoWhiskerRight j c.inverse ≪≫ Functor.isoWhiskerLeft G c.unitIso.symm
  have t := l.hom.naturality ((transfer a b F U i).hom.app x)
  simp [l,transfer] at t
  rw [← t]
  rw [← Category.assoc (c.inverse.map (V.map (b.counitIso.inv.app _))),
    ← Functor.map_comp,← Functor.map_comp]
  simp

/-- Compose two changes of coordinates whose middle action is shared. -/
def joinSquare (K : P ⥤ X) (L : Q ⥤ Y) (U : P ⥤ Q) (F : X ⥤ Y)
    (i : U ⋙ L ≅ K ⋙ F)
    {D E : Type} [Category D] [Category E] (S : X ⥤ D) (T : Y ⥤ E) (W : D ⥤ E)
    (j : F ⋙ T ≅ S ⋙ W) : U ⋙ L ⋙ T ≅ (K ⋙ S) ⋙ W :=
  Functor.isoWhiskerRight i T ≪≫ Functor.isoWhiskerLeft K j

theorem transfer_join {D E : Type} [Category D] [Category E]
    (a : X ≌ P) (b : Y ≌ Q) (F : X ⥤ Y) (U : P ⥤ Q)
    (i : a.functor ⋙ U ≅ F ⋙ b.functor)
    (S : X ⥤ D) (T : Y ⥤ E) (W : D ⥤ E) (j : F ⋙ T ≅ S ⋙ W) :
    Functor.isoWhiskerRight a.counitIso.symm (U ⋙ b.inverse ⋙ T) ≪≫
      Functor.isoWhiskerLeft a.inverse
        (Functor.isoWhiskerRight i (b.inverse ⋙ T) ≪≫
          Functor.isoWhiskerLeft F (Functor.isoWhiskerRight b.unitIso.symm T) ≪≫ j) =
    joinSquare a.inverse b.inverse U F (transfer a b F U i) S T W j := by
  ext x
  simp [joinSquare,transfer]

theorem join_comp {K : P ⥤ X} {L : Q ⥤ Y} {M : R ⥤ Z}
    (i : U ⋙ L ≅ K ⋙ F) (i' : V ⋙ M ≅ L ⋙ G)
    {D E H : Type} [Category D] [Category E] [Category H]
    {S : X ⥤ D} {T : Y ⥤ E} {N : Z ⥤ H} {W : D ⥤ E} {W' : E ⥤ H}
    (j : F ⋙ T ≅ S ⋙ W) (j' : G ⋙ N ≅ T ⋙ W') :
    joinSquare K M (U ⋙ V) (F ⋙ G)
      (Functor.isoWhiskerLeft U i' ≪≫ Functor.isoWhiskerRight i G) S N (W ⋙ W')
      (Functor.isoWhiskerLeft F j' ≪≫ Functor.isoWhiskerRight j W') =
    Functor.isoWhiskerLeft U (joinSquare L M V G i' T N W' j') ≪≫
      Functor.isoWhiskerRight (joinSquare K L U F i S T W j) W' := by
  ext x
  simp [joinSquare]
  have e := j'.hom.naturality (i.hom.app x)
  dsimp at e
  rw [← Category.assoc _ (j'.hom.app _),e]

  simp

/-- Act on the original objects, then return to normalized coordinates. -/
def normalizeStep (a : X ≌ P) (b : Y ≌ Q) (U : P ⥤ Q) :=
  a.functor ⋙ U ⋙ b.inverse

def normalizeComp (a : X ≌ P) (b : Y ≌ Q) (c : Z ≌ R) (U : P ⥤ Q) (V : Q ⥤ R)
    {T : P ⥤ R} (k : U ⋙ V ≅ T) :
    normalizeStep a b U ⋙ normalizeStep b c V ≅ normalizeStep a c T :=
  Functor.isoWhiskerLeft (a.functor ⋙ U)
    (Functor.isoWhiskerRight b.counitIso (V ⋙ c.inverse)) ≪≫
    Functor.isoWhiskerLeft a.functor (Functor.isoWhiskerRight k c.inverse)

variable {D E H : Type} [Category D] [Category E] [Category H]
    {K : D ⥤ P} {L : E ⥤ Q} {M : H ⥤ R} {I : D ⥤ E} {J : E ⥤ H}

def convertSquare (a : X ≌ P) (b : Y ≌ Q) (K : D ⥤ P) (L : E ⥤ Q)
    (U : P ⥤ Q) (I : D ⥤ E) (i : K ⋙ U ≅ I ⋙ L) :
    K ⋙ a.inverse ⋙ normalizeStep a b U ≅ I ⋙ L ⋙ b.inverse :=
  Functor.isoWhiskerLeft K (Functor.isoWhiskerRight a.counitIso (U ⋙ b.inverse)) ≪≫
    Functor.isoWhiskerRight i b.inverse

theorem convert_comp (a : X ≌ P) (b : Y ≌ Q) (c : Z ≌ R)
    {T : P ⥤ R} (k : U ⋙ V ≅ T)
    (i : K ⋙ U ≅ I ⋙ L) (j : L ⋙ V ≅ J ⋙ M) :
    Functor.isoWhiskerLeft (K ⋙ a.inverse) (normalizeComp a b c U V k) ≪≫
      convertSquare a c K M T (I ⋙ J)
        ((Functor.isoWhiskerLeft K k).symm ≪≫
          Functor.isoWhiskerRight i V ≪≫ Functor.isoWhiskerLeft I j) =
    Functor.isoWhiskerRight (convertSquare a b K L U I i) (normalizeStep b c V) ≪≫
      Functor.isoWhiskerLeft I (convertSquare b c L M V J j) := by
  ext x
  simp [convertSquare,normalizeStep,normalizeComp]

def normalizeUnit (a : X ≌ P) (U : P ⥤ P) (k : U ≅ 𝟭 _) :
    normalizeStep a a U ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft a.functor (Functor.isoWhiskerRight k a.inverse) ≪≫ a.unitIso.symm

theorem convert_id (a : X ≌ P) (K : D ⥤ P) {U : P ⥤ P} (k : U ≅ 𝟭 _) :
    convertSquare a a K K U (𝟭 D) (Functor.isoWhiskerLeft K k) =
      Functor.isoWhiskerLeft (K ⋙ a.inverse) (normalizeUnit a U k) := by
  ext x
  change a.inverse.map (U.map (a.counitIso.hom.app (K.obj x))) ≫ a.inverse.map (k.hom.app _) =
    a.inverse.map (k.hom.app _) ≫ a.unitIso.inv.app _
  rw [← Functor.map_comp,k.hom.naturality]
  simp
  exact congrArg (fun t => a.inverse.map (k.hom.app _) ≫ t) (a.unitInv_app_inverse _).symm
end

theorem join_adjust {D E X Y P Q : Type} [Category D] [Category E]
    [Category X] [Category Y] [Category P] [Category Q]
    {K : P ⥤ X} {L : Q ⥤ Y} {F : X ⥤ Y} {U : P ⥤ Q}
    {S : X ⥤ D} {T : Y ⥤ E} {W W' : D ⥤ E}
    (i : U ⋙ L ≅ K ⋙ F) (j : F ⋙ T ≅ S ⋙ W) (k : W ≅ W') :
    joinSquare K L U F i S T W j ≪≫ Functor.isoWhiskerLeft (K ⋙ S) k =
      joinSquare K L U F i S T W' (j ≪≫ Functor.isoWhiskerLeft S k) := by
  ext x
  simp [joinSquare]

section
variable {X Y Z P Q R : Type} [Category X] [Category Y] [Category Z]
  [Category P] [Category Q] [Category R]
  {F : X ⥤ Y} {G : Y ⥤ Z} {U : P ⥤ Q} {V : Q ⥤ R}

/-- Paste two changes when the outer functors compose up to a specified
isomorphism. The inner comparisons must respect that isomorphism. -/
theorem adjust_comp {K : P ⥤ X} {L : Q ⥤ Y} {M : R ⥤ Z}
    (i : U ⋙ L ≅ K ⋙ F) (i' : V ⋙ M ≅ L ⋙ G)
    {D E H : Type} [Category D] [Category E] [Category H]
    {S : X ⥤ D} {T : Y ⥤ E} {N : Z ⥤ H} {W : D ⥤ E} {W' : E ⥤ H}
    {W'' : D ⥤ H} (k : W ⋙ W' ≅ W'')
    (j : S ⋙ W ≅ F ⋙ T) (j' : T ⋙ W' ≅ G ⋙ N) (l : S ⋙ W'' ≅ (F ⋙ G) ⋙ N)
    (h : Functor.isoWhiskerLeft S k ≪≫ l =
      Functor.isoWhiskerRight j W' ≪≫ Functor.isoWhiskerLeft F j') :
    joinSquare K M (U ⋙ V) (F ⋙ G)
      (Functor.isoWhiskerLeft U i' ≪≫ Functor.isoWhiskerRight i G) S N W'' l.symm =
    Functor.isoWhiskerLeft U (joinSquare L M V G i' T N W' j'.symm) ≪≫
      Functor.isoWhiskerRight (joinSquare K L U F i S T W j.symm) W' ≪≫
        Functor.isoWhiskerLeft (K ⋙ S) k := by
  have e := congrArg Iso.symm h
  simp only [Iso.trans_symm] at e
  rw [← Iso.trans_assoc,← join_comp,join_adjust]
  have e' := congrArg (fun z => z ≪≫ Functor.isoWhiskerLeft S k) e
  rw [Iso.trans_assoc,Iso.symm_self_id,Iso.trans_refl] at e'
  exact congrArg (joinSquare K M (U ⋙ V) (F ⋙ G) _ S N W'') e'
end

abbrev strict (A : Alg) := (pair_square A.Carrier).comparison (lifts _)
abbrev direct (f : A ⟶ B) := reindex (scalar f)
abbrev strictMap (f : A ⟶ B) := (changePairs (scalar f)).toFunctor
abbrev inverseChange (f : A ⟶ B) :=
  transfer (strict A) (strict B) (strictMap f) (direct f) (reindexSquare (scalar f))

theorem inverse_id (A : Alg) : inverseChange (𝟙 A) = Iso.refl (strict A).inverse := by
  have h : reindexSquare (scalar (𝟙 A)) = Iso.refl (pair_square A.Carrier).compare := by
    apply Iso.ext
    apply NatTrans.ext
    funext x
    rfl
  unfold inverseChange
  rw [h]
  exact transfer_id (strict A)

theorem inverse_comp (g : B ⟶ C) :
    inverseChange (f ≫ g) = Functor.isoWhiskerLeft (direct f) (inverseChange g) ≪≫
      Functor.isoWhiskerRight (inverseChange f) (strictMap g) := by
  have e : reindexSquare (scalar (f ≫ g)) =
      Functor.isoWhiskerRight (reindexSquare (scalar f)) (direct g) ≪≫
      Functor.isoWhiskerLeft (strictMap f) (reindexSquare (scalar g)) := by
    apply Iso.ext
    apply NatTrans.ext
    funext x
    apply CategoricalPullback.hom_ext <;> apply SourceLifts.Arrow.ext <;>
      change (1 : Jet C.Carrier) = 1 * (changeOne (scalar g)).labels 1 <;>
      rw [map_one,one_mul]
  unfold inverseChange
  rw [e]
  exact transfer_comp (a := strict A) (b := strict B) (c := strict C)
    (F := strictMap f) (G := strictMap g) (U := direct f) (V := direct g) _ _

theorem sum_transfer :
    reindexSum (scalar f) = joinSquare (strict A).inverse (strict B).inverse
      (direct f) (strictMap f) (inverseChange f) (add _).toFunctor (add _).toFunctor
      (changeOne (scalar f)).toFunctor (sumSquare (scalar f)) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  let y := (strict A).inverse.obj x
  let T := (add B.Carrier).toFunctor
  let q := (strict B).inverse
  let u := (direct f).map ((strict A).counitIso.inv.app x)
  let v := (reindexSquare (scalar f)).hom.app y
  let w := (strict B).unitIso.inv.app ((strictMap f).obj y)
  let z := (sumSquare (scalar f)).hom.app y
  change T.map (q.map (u ≫ v)) ≫ T.map w ≫ z = T.map (q.map u ≫ q.map v ≫ w) ≫ z
  erw [q.map_comp u v,T.map_comp (q.map u) (q.map v)]
  simp only [Functor.map_comp,Category.assoc]
  erw [T.map_comp (q.map v) w]
  erw [Category.assoc (T.map (q.map v))]
  rfl

abbrev model (A : Alg) :=
  (vertical_square A.Carrier).compare ⋙ (normal A.Carrier).inverse

/-- Factor the comparison through the inverse pair equivalence. The
pasting is the one of verticalChange by transfer_join. -/
def natural :
    reindex (scalar f) ⋙ (vertical _).functor ≅ (vertical _).functor ⋙ normalized f :=
  joinSquare (strict A).inverse (strict B).inverse (direct f)
    (strictMap f) (inverseChange f) (model A) (model B) (normalized f)
    (normalSquare f).symm

def normUnit (A : Alg) : normalized (𝟙 A) ≅ 𝟭 _ :=
  normalizeUnit (normal _) _ (rawUnit A)

def normComp (g : B ⟶ C) : normalized f ⋙ normalized g ≅ normalized (f ≫ g) :=
  normalizeComp (normal _) (normal _) (normal _) _ _ (rawComp f g)

theorem normal_id (A : Alg) :
    normalSquare (𝟙 A) = Functor.isoWhiskerLeft (model A) (normUnit A) := by
  unfold normalSquare
  rw [square_id]
  exact convert_id (normal _) _ (rawUnit A)

theorem normal_comp (g : B ⟶ C) :
    Functor.isoWhiskerLeft (model A) (normComp f g) ≪≫ normalSquare (f ≫ g) =
      Functor.isoWhiskerRight (normalSquare f) (normalized g) ≪≫
        Functor.isoWhiskerLeft (strictMap f) (normalSquare g) := by
  have h := square_comp f g
  have he := congrArg (fun t => (Functor.isoWhiskerLeft (vertical_square A.Carrier).compare (rawComp f g)).symm ≪≫ t) h
  rw [← Iso.trans_assoc,Iso.symm_self_id,Iso.refl_trans] at he
  unfold normalSquare
  rw [he]
  exact convert_comp (normal _) (normal _) (normal _) (K := (vertical_square A.Carrier).compare)
    (L := (vertical_square B.Carrier).compare) (M := (vertical_square C.Carrier).compare)
    (I := strictMap f) (J := strictMap g) (rawComp f g) (rawSquare f) (rawSquare g)

end Orbifolds.CircleChange

/- Coherence after passing through both equivalences. -/
namespace Orbifolds.CircleChange
open CategoryTheory VerticalAction TangentStages
variable {A B C : Alg} (f : A ⟶ B) (g : B ⟶ C)

theorem add_id (A : Alg) : reindexSum (scalar (𝟙 A)) = Iso.refl _ := by
  rw [sum_transfer,inverse_id,sum_id]
  apply Iso.ext
  apply NatTrans.ext
  funext x
  change (add A.Carrier).toFunctor.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
  simp

theorem add_comp :
    reindexSum (scalar (f ≫ g)) =
      Functor.isoWhiskerLeft (direct f) (reindexSum (scalar g)) ≪≫
        Functor.isoWhiskerRight (reindexSum (scalar f)) (changeOne (scalar g)).toFunctor := by
  rw [sum_transfer,sum_transfer,sum_transfer,inverse_comp,sum_comp]
  exact join_comp (inverseChange f) (inverseChange g)
    (S := (add _).toFunctor) (T := (add _).toFunctor) (N := (add _).toFunctor)
    (W := (changeOne (scalar f)).toFunctor) (W' := (changeOne (scalar g)).toFunctor)
    (sumSquare _) (sumSquare _)

theorem natural_id (A : Alg) :
    natural (𝟙 A) ≪≫ Functor.isoWhiskerLeft (vertical A.Carrier).functor (normUnit A) =
      Iso.refl _ := by
  unfold natural
  rw [inverse_id,normal_id]
  apply Iso.ext
  apply NatTrans.ext
  funext x
  let y := (strict A).inverse.obj x
  let i := (normUnit A).app ((model A).obj y)
  change ((model A).map (𝟙 y) ≫ i.inv) ≫ i.hom = 𝟙 _
  rw [(model A).map_id,Category.id_comp,i.inv_hom_id]
  rfl

-- Comparing the expanded functors through both quasi-inverses exceeds the default.
set_option maxHeartbeats 520000 in
theorem natural_comp :
    natural (f ≫ g) =
    Functor.isoWhiskerLeft (direct f) (natural g) ≪≫
      Functor.isoWhiskerRight (natural f) (normalized g) ≪≫
      Functor.isoWhiskerLeft (vertical A.Carrier).functor (normComp f g) := by
  unfold natural
  rw [inverse_comp]
  exact adjust_comp (inverseChange f) (inverseChange g) (S := model A) (T := model B)
    (N := model C) (W := normalized f) (W' := normalized g) (W'' := normalized (f ≫ g)) (normComp f g)
    (normalSquare f) (normalSquare g) (normalSquare (f ≫ g)) (normal_comp f g)
end Orbifolds.CircleChange
