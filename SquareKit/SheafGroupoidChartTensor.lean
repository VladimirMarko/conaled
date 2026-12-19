import SquareKit.SheafGroupoidBibundleAssociator
import SquareKit.SheafGroupoidAtlasPresentation

/-! Mixed principal bibundles from full charts with sectionwise surjective
anchors. The tensor calculation uses the ambient regular action. -/
noncomputable section
namespace SquareKit.SheafGroupoid.Corner
open CategoryTheory Opposite SquareKit SheafGroupoid Bundle Bibundle BalancedProduct BalancedFactorization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
    {G : Operations J} [G.Laws] {S T : Sheaf J Type} {p : S ⟶ G.objects}
    {q : T ⟶ G.objects} (A : Chart G p p) (B : Chart G q q)
    {U V : Cᵒᵖ}

def down (x : A.atlasOperations.Section U) : G.Section U := ⟨p.hom.app U x.val⟩

omit [G.Laws] in
theorem rep (x : A.atlasOperations.Section U) :
    ((down A x).represent G).map = (x.represent _).map ≫ p := by
  apply sectionEquiv.injective
  rw [sectionEquiv_comp]
  simp [Operations.Section.represent,down]
  rfl

variable {x y z : A.atlasOperations.Section U}
def lower (g : x ⟶ y) : down A x ⟶ down A y where
  map := g.map ≫ A.assembly
  source := by rw [Category.assoc,A.assembly_source,← Category.assoc,rep]; exact congrArg (· ≫ p) g.source
  target := by rw [Category.assoc,A.assembly_target,← Category.assoc,rep]; exact congrArg (· ≫ p) g.target

def full (x y : A.atlasOperations.Section U) : (x ⟶ y) ≃ (down A x ⟶ down A y) where
  toFun := lower A
  invFun g := (A.atlasArrowEquiv _ _).symm ((A.arrowEquiv _ _).symm
    ⟨g.map,g.source.trans (rep A x),g.target.trans (rep A y)⟩)
  left_inv g := by
    change (A.atlasArrowEquiv _ _).symm ((A.arrowEquiv _ _).symm
      (A.arrowEquiv _ _ (A.atlasArrowEquiv _ _ g))) = _
    simp
  right_inv g := by
    apply Operations.Arrow.ext
    have e := congrArg Operations.Arrow.map ((A.arrowEquiv (x.represent _).map
      (y.represent _).map).apply_symm_apply
      ⟨g.map,g.source.trans (rep A x),g.target.trans (rep A y)⟩)
    exact e

theorem ident (x : A.atlasOperations.Section U) : lower A (𝟙 x) = 𝟙 _ := by
  apply Operations.Arrow.ext
  have e := congrArg Operations.Arrow.map ((A.atlasToChart ⋙ A.toGroupoid).map_id (x.represent _))
  change _ = ((down A x).represent G).map ≫ G.unit
  rw [rep]
  exact e

theorem comp (f : x ⟶ y) (g : y ⟶ z) :
    lower A (f ≫ g) = lower A f ≫ lower A g := by
  apply Operations.Arrow.ext
  have e := congrArg Operations.Arrow.map
    ((A.atlasToChart ⋙ A.toGroupoid).map_comp (X := x.represent _) (Y := y.represent _)
      (Z := z.represent _) f g)
  exact e

theorem natural (k : U ⟶ V) (f : x ⟶ y) :
    (lower A ((A.atlasOperations.sectionRestriction k).map f)).map =
      ((G.sectionRestriction k).map (lower A f)).map := by
  change (Operations.SectionArrow.restrict _ k f).map ≫ A.assembly =
    (Operations.SectionArrow.restrict G k (lower A f)).map
  rw [Operations.SectionArrow.restrict_map, Operations.SectionArrow.restrict_map, Category.assoc]
  rfl


abbrev fam := SplitSheaf.tySub (identity G).right.family
  (SheafRelation.lift (SheafRelation.fst S T ≫ p) (SheafRelation.snd S T ≫ q))


theorem move_right {s t : G.objects.obj.Elements} (r : s ⟶ t)
    {m n : G.Section s.obj} {m' n' : G.Section t.obj}
    (f : m ⟶ n) (g : m' ⟶ n') (em : m.restrict G r.hom = m')
    (en : n.restrict G r.hom = n')
    (e : ((G.sectionRestriction r.hom).map f).map = g.map)
    (a : point G G.objects s m ⟶ point G G.objects t m')
    (b : point G G.objects s n ⟶ point G G.objects t n')
    (ha : a.hom = r.hom) (hb : b.hom = r.hom)
    (v : Fiber G G.objects (identity G).right.family s n) :
    (identity G).right.family.family.map a ((identity G).right.act s f v) =
    (identity G).right.act t g ((identity G).right.family.family.map b v) := by
  subst m' n'
  have eg : (G.sectionRestriction r.hom).map f = g := by apply Operations.Arrow.ext; exact e
  subst g
  have ea : a = pointArrow G G.objects r m := by ext; exact congrArg Quiver.Hom.unop ha
  have eb : b = pointArrow G G.objects r n := by ext; exact congrArg Quiver.Hom.unop hb
  rw [ea,eb]
  exact (identity G).right.natural r f v

omit [G.Laws] in
theorem commute_map (k : U ⟶ V) (v : B.atlasOperations.Section U) :
    G.objects.obj.map k (down B v).val = (down B (v.restrict _ k)).val := by
  have e := NatTrans.naturality_apply q.hom k v.val
  exact e.symm

theorem transfer {L M : Type} (e : L ≃ M) (P : M → Prop) (h : ∃! m, P m) :
    ∃! l, P (e l) := by
  obtain ⟨m,r,t⟩ := h
  refine ⟨e.symm m,by simpa,fun l hl => e.injective ?_⟩
  rw [Equiv.apply_symm_apply,t _ hl]

def right : Bundle.Action B.atlasOperations A.atlasOperations.objects where
  family := fam (p := p) (q := q)
  act s {_ _} g v := (identity G).right.act (p.hom.mapElements.obj s) (lower B g) v
  act_id s m v := by erw [ident B m]; exact (identity G).right.act_id _ _ _
  act_comp s {_ _ _} g h v := by erw [comp B g h]; exact (identity G).right.act_comp _ _ _ _
  natural {s t} r {m n} g v := by
    refine move_right (G := G) (p.hom.mapElements.map r) (lower B g)
      (lower B ((B.atlasOperations.sectionRestriction r.hom).map g))
      ?_ ?_ (natural B _ g).symm
      (⟨r.hom,Prod.ext (p.hom.mapElements.map r).map_val (commute_map B r.hom m)⟩)
      (⟨r.hom,Prod.ext (p.hom.mapElements.map r).map_val (commute_map B r.hom n)⟩) rfl rfl v
    · exact congrArg Operations.Section.mk (commute_map B r.hom m)
    · exact congrArg Operations.Section.mk (commute_map B r.hom n)

def principal (lift : ∀ U, Function.Surjective (q.hom.app U)) :
    Principal B.atlasOperations A.atlasOperations.objects where
  toAction := right A B
  principal s m n u v := by
    exact transfer (full B n m) (fun g => (identity G).right.act (p.hom.mapElements.obj s) g u = v)
      ((identity G).right.principal (p.hom.mapElements.obj s) (down B m) (down B n) u v)
  isLocallySurjective := by
    apply Presheaf.isLocallySurjective_of_surjective
    intro U s
    obtain ⟨m,e⟩ := lift U (p.hom.app U s)
    have v : Nonempty (Fiber G G.objects (identity G).right.family
        (atSection (⟨p.hom.app U s⟩ : G.Section U)) (⟨q.hom.app U m⟩ : G.Section U)) := by
      rw [e]
      exact ⟨identityPoint _⟩
    exact ⟨⟨(s,m),v.some⟩,rfl⟩

theorem move_left (k : U ⟶ V)
    {m n s : G.Section U} {m' n' s' : G.Section V}
    (f : m ⟶ n) (g : m' ⟶ n') (em : m.restrict G k = m')
    (en : n.restrict G k = n') (es : s.restrict G k = s')
    (e : ((G.sectionRestriction k).map f).map = g.map)
    (a : point G G.objects (atSection m) s ⟶ point G G.objects (atSection m') s')
    (b : point G G.objects (atSection n) s ⟶ point G G.objects (atSection n') s')
    (ha : a.hom = k) (hb : b.hom = k)
    (v : Fiber G G.objects (identity G).right.family (atSection m) s) :
    (identity G).right.family.family.map b ((identity G).left.act f s v) =
    (identity G).left.act g s' ((identity G).right.family.family.map a v) := by
  subst m' n' s'
  have eg : (G.sectionRestriction k).map f = g := by apply Operations.Arrow.ext; exact e
  subst g
  have ea : a = pointArrow G G.objects (ElementFamilies.along G.objects.obj k m.val) s := by
    ext; exact congrArg Quiver.Hom.unop ha
  have eb : b = pointArrow G G.objects (ElementFamilies.along G.objects.obj k n.val) s := by
    ext; exact congrArg Quiver.Hom.unop hb
  rw [ea,eb]
  exact (identity G).left.natural k f s v

variable (lift : ∀ U, Function.Surjective (q.hom.app U))

/-- Restrict the regular bibundle in both endpoints. -/
def mixed : Bibundle A.atlasOperations B.atlasOperations where
  right := principal A B lift
  left := {
    act := fun g s v => (identity G).left.act (lower A g) (down B s) v
    identity := by
      intro U m s v
      erw [ident A m]
      exact (identity G).left.identity _ _ _
    comp := by
      intro U x y z g h s v
      erw [comp A g h]
      exact (identity G).left.comp _ _ _ _
    natural := by
      intro U V k m n g s v
      refine move_left (G := G) k (s := down B s) (s' := down B (s.restrict _ k))
        (lower A g) (lower A ((A.atlasOperations.sectionRestriction k).map g))
        (congrArg Operations.Section.mk (commute_map A k m))
        (congrArg Operations.Section.mk (commute_map A k n))
        (congrArg Operations.Section.mk (commute_map B k s)) (natural A k g).symm
        ⟨k,Prod.ext (commute_map A k m) (commute_map B k s)⟩
        ⟨k,Prod.ext (commute_map A k n) (commute_map B k s)⟩ rfl rfl v
    commute := by
      intro U x y g k l h v
      exact (identity G).left.commute (lower A g) (lower B h) v }


abbrev Leg {H K : Operations J} [H.Laws] [K.Laws] (P : Bibundle H K)
    (x : H.Section U) (y : K.Section U) :=
  Fiber K H.objects P.right.family (atSection x) y

variable {R W : Sheaf J Type} {r : R ⟶ G.objects} {w : W ⟶ G.objects}
    (D : Chart G r r) (F : Chart G w w)
    (lr : ∀ U, Function.Surjective (r.hom.app U))
    (lw : ∀ U, Function.Surjective (w.hom.app U))

def express {m n : G.Section U} (g : n ⟶ m) : Leg (identity G) m n :=
  (identity G).right.act (atSection m) g (identityPoint m)

theorem post {m n s : G.Section U} (f : n ⟶ m) (g : s ⟶ n) :
    (identity G).left.act f s (express g) = express (g ≫ f) := by
  unfold express
  rw [LeftAction.commute,identityPoint_commute,(identity G).right.act_comp]

def chosen (m : G.Section U) : B.atlasOperations.Section U := ⟨(lift U m.val).choose⟩
omit [G.Laws] in
theorem chosen_down (m : G.Section U) : down B (chosen B lift m) = m :=
  congrArg Operations.Section.mk (lift U m.val).choose_spec

def pair {H K L : Operations J} [H.Laws] [K.Laws] [L.Laws]
    (P : Bibundle H K) (Q : Bibundle K L)
    {s : H.Section U} {t : K.Section U} {u : L.Section U}
    (f : Leg P s t) (g : Leg Q t u) : Leg (tensor P Q) s u :=
  tensorPoint P.right Q.right Q.left (atSection s) t f u g

def insert (x : A.atlasOperations.Section U) (z : D.atlasOperations.Section U)
    (h : down D z ⟶ down A x) :
    Leg (tensor (mixed A B lift) (mixed B D lr)) x z :=
  pair (mixed A B lift) (mixed B D lr) (t := chosen B lift (down A x))
    (express (eqToHom (chosen_down B lift (down A x))))
    (express (h ≫ eqToHom (chosen_down B lift (down A x)).symm))

theorem product (x : A.atlasOperations.Section U) (y : B.atlasOperations.Section U)
    (z : D.atlasOperations.Section U)
    (f : down B y ⟶ down A x) (g : down D z ⟶ down B y) :
    pair (mixed A B lift) (mixed B D lr) (s := x) (t := y) (u := z)
      (express f) (express g) = insert A B lift D lr x z (g ≫ f) := by
  let m := chosen B lift (down A x)
  let e : down B m = down A x := chosen_down B lift _
  let h := (full B y m).symm (f ≫ eqToHom e.symm)
  have he : lower B h = f ≫ eqToHom e.symm := (full B y m).apply_symm_apply _
  have a : (mixed A B lift).right.act (atSection x) h (express (eqToHom e)) = express f := by
    change (identity G).right.act (atSection (down A x)) (lower B h) (express (m := down A x) (n := down B m) (eqToHom e)) = express f
    unfold express
    erw [← (identity G).right.act_comp,he]
    simp
  have b : (mixed B D lr).left.act h z (express g) =
      express ((g ≫ f) ≫ eqToHom e.symm) := by
    change (identity G).left.act (lower B h) (down D z) _ = _
    rw [post,he,Category.assoc]
  exact (congrArg (fun t => pair (mixed A B lift) (mixed B D lr)
    (s := x) (t := y) (u := z) t (express g)) a.symm).trans
    ((tensorPoint_balancing (mixed A B lift).right (mixed B D lr).right
      (mixed B D lr).left (atSection x) h (express (eqToHom e)) z (express g)).trans
      (congrArg (pair (mixed A B lift) (mixed B D lr) (s := x) (t := m) (u := z)
        (express (eqToHom e))) b))

theorem triple (x : A.atlasOperations.Section U) (y : B.atlasOperations.Section U)
    (z : D.atlasOperations.Section U) (v : F.atlasOperations.Section U)
    (f : down B y ⟶ down A x) (g : down D z ⟶ down B y) (h : down F v ⟶ down D z) :
    (associator (mixed A B lift) (mixed B D lr) (mixed D F lw)).hom.hom.app
      (point F.atlasOperations A.atlasOperations.objects (atSection x) v)
      (pair (tensor (mixed A B lift) (mixed B D lr)) (mixed D F lw)
        (s := x) (t := z) (u := v) (insert A B lift D lr x z (g ≫ f)) (express h)) =
    pair (mixed A B lift) (tensor (mixed B D lr) (mixed D F lw))
      (s := x) (t := y) (u := v) (express f) (insert B D lr F lw y v (h ≫ g)) := by
  rw [← product A B lift D lr x y z f g,← product B D lr F lw y z v g h]
  exact associator_tensorPoint _ _ _ _ _ _ _ _ _ _

def regular (m n : G.Section U) : (n ⟶ m) ≃ Leg (identity G) m n :=
  Equiv.ofBijective express ⟨fun _ _ e => ((identity G).right.principal (atSection m) m n
    (identityPoint m) _).unique e rfl,fun t => ((identity G).right.principal (atSection m) m n
    (identityPoint m) t).exists⟩

def retarget {i j : G.Section U} (m : G.Section U) (e : i = j) : (m ⟶ i) ≃ (m ⟶ j) where
  toFun f := f ≫ eqToHom e
  invFun f := f ≫ eqToHom e.symm
  left_inv f := by simp
  right_inv f := by simp

def evaluate {H K L : Operations J} [H.Laws] [K.Laws] [L.Laws]
    (P : Bibundle H K) (Q : Bibundle K L)
    {s : H.Section U} {t : K.Section U} (u : L.Section U) (f : Leg P s t) :
    Leg Q t u ≃ Leg (tensor P Q) s u :=
  (Descent.evaluationEquiv (compositionDatum P.right Q.right Q.left)
    (atSection s) ⟨⟨(s.val,t.val),f⟩,rfl⟩ u).symm

/-- Recover the whole tensor fibre by evaluation at a chosen middle lift.
The product formula removes that choice on every representative. -/
def balanced (x : A.atlasOperations.Section U) (z : D.atlasOperations.Section U) :
    (down D z ⟶ down A x) ≃ Leg (tensor (mixed A B lift) (mixed B D lr)) x z :=
  let m := chosen B lift (down A x)
  let e := chosen_down B lift (down A x)
  (retarget (down D z) e.symm).trans
    ((regular (down B m) (down D z)).trans
      (evaluate (mixed A B lift) (mixed B D lr) (s := x) (t := m) z (express (eqToHom e))))

theorem balanced_apply (x : A.atlasOperations.Section U) (z : D.atlasOperations.Section U)
    (f : down D z ⟶ down A x) :
    balanced A B lift D lr x z f = insert A B lift D lr x z f := by
  rfl

theorem balanced_triple (x : A.atlasOperations.Section U) (y : B.atlasOperations.Section U)
    (z : D.atlasOperations.Section U) (v : F.atlasOperations.Section U)
    (f : down B y ⟶ down A x) (g : down D z ⟶ down B y) (h : down F v ⟶ down D z)
    (k : down D z ⟶ down A x) (j : down F v ⟶ down B y)
    (hk : k = g ≫ f) (hj : j = h ≫ g) :
    (associator (mixed A B lift) (mixed B D lr) (mixed D F lw)).hom.hom.app
      (point F.atlasOperations A.atlasOperations.objects (atSection x) v)
      (pair (tensor (mixed A B lift) (mixed B D lr)) (mixed D F lw)
        (s := x) (t := z) (u := v) (balanced A B lift D lr x z k) (express h)) =
    pair (mixed A B lift) (tensor (mixed B D lr) (mixed D F lw))
      (s := x) (t := y) (u := v) (express f) (balanced B D lr F lw y v j) := by
  rw [balanced_apply,balanced_apply,hk,hj]
  exact triple A B lift D F lr lw x y z v f g h
end SquareKit.SheafGroupoid.Corner
