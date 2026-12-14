import SquareKit.Internal.Cubical.SmoothFilledUnivalence
import SquareKit.Internal.Cubical.SmoothInverseChange
import Examples.SmoothTransportFiberExample
import SquareKit.Internal.Cubical.SmoothConstantPatch
import SquareKit.SmoothRealPointCovers

/-! The involution x ↦ 1 - x on the smooth scalar sheaf is detected by
transport around an actual loop of local codes. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothUnivalence
open CategoryTheory Limits Opposite SquareKit SquareKit.Cubical SmoothModes
open SmoothPresentationSite IndexedTree Mixed Decoding PatchCode
local notation "R" => SmoothOpenSite.scalar
abbrev scalar := ConstantCube.lift R
abbrev display := toUnit scalar
abbrev π := raise.{0,1}.map display
abbrev data := ofLocal display (ConstantCube.localPatch R) (ConstantCube.compose_lawful (R).obj)
abbrev code := raise.{0,1}.map (presentation.counitIso.app unitContext).inv ≫
  presentation.functor.map (localSystem.code data)
abbrev encode := raise.{0,1}.map (totalIso display).inv ≫
  presentation.functor.map (classify (forgetPatch ≫ underlying) data)

theorem square : IsPullback encode π localMap code :=
  local_pullback display (ConstantCube.localPatch R) (ConstantCube.compose_lawful (R).obj)

def flip : scalar ⟶ scalar :=
  transformation (P := scalar) (W := scalar) (fun {X _} x => (1 : Carrier X.unop.unop) - (show Carrier X.unop.unop from x)) (by
    intro X Y I J x f k
    change Carrier X.unop.unop at x
    change (smoothMap f.unop.unop).toAlgHom (1 - x) = 1 - (smoothMap f.unop.unop).toAlgHom x
    rw [map_sub, map_one])

abbrev swap := raise.{0,1}.map flip

theorem twice : swap ≫ swap = 𝟙 _ := by
  have h : flip ≫ flip = 𝟙 _ := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact sub_sub_cancel (1 : Carrier X.unop.unop) (show Carrier X.unop.unop from x)
  unfold swap
  rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id]

theorem moves_zero : swap ≠ 𝟙 _ := by
  intro h
  let x : Carrier (free 0) := 0
  have k : 1 - x = x := congrArg (fun m : raise.{0,1}.obj scalar ⟶ raise.obj scalar =>
    (atLabel m (X := op (op (free 0))) (I := op ⟨0⟩) (ULift.up x)).down) h
  have e := congrArg SmoothOpenSite.realEvaluation.toAlgHom k
  simp [x] at e

def inverse : VerticalInverse π π swap where
  over := rfl
  inv := swap
  inv_over := rfl
  left := Line.const (𝟙 _)
  left_over _ _ := rfl
  left_start := twice.symm
  left_finish := rfl
  right := Line.const (𝟙 _)
  right_over _ _ := rfl
  right_start := twice.symm
  right_finish := rfl

theorem discrete (H : Line (raise.{0,1}.obj scalar) (raise.obj scalar)) :
    H.atEnd false = H.atEnd true := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  apply ULift.ext
  have h := ConstantCube.fixed (I := I) (T := (R).obj.obj X)
    (fun k r => H.lower.val (move x.down (𝟙 X) k) r) (by
      intro J K k l r
      have a := H.lower.natural (move x.down (𝟙 X) k) r (𝟙 X) l
      rw [ConstantCube.move_id_cube, move_move, Category.id_comp] at a
      exact a)
  simpa only [move_id] using! h (Cube.endpoint _ false) (Cube.endpoint _ true)

theorem monodromy :
    ∃ (L : Line (raise.{0,1}.obj unitContext) V) (z : L.atEnd false = code)
      (o : L.atEnd true = code),
      LineTransport.map L local_lawful (z.symm ▸ square) (o.symm ▸ square) = swap ∧
        swap ≠ 𝟙 _ := by
  obtain ⟨L, z, o, H, _, e, u⟩ := local_transport square square inverse
  exact ⟨L, z, o, u.symm.trans ((discrete H).symm.trans e), moves_zero⟩


/-- Endpoint equality alone would also allow this loop, which computes
the wrong function for the involution. -/
theorem stationary :
    LineTransport.map (Line.const code) local_lawful square square = 𝟙 _ := by
  let L := Line.const code
  let K := LineTransport.forward L Decoding.localComposition square
  have k : K.Above localMap (Line.const (π ≫ code)) := Composition.followLine_over _ local_lawful _
  obtain ⟨H, m, n⟩ := Line.pullback square K (Line.const π) (Line.ext k)
  have e (i) : H.atEnd i ≫ encode = K.atEnd i := congrArg (fun J => Line.atEnd J i) m
  have v (i) : H.atEnd i ≫ π = π := congrArg (fun J => Line.atEnd J i) n
  have z : H.atEnd false = 𝟙 _ := square.hom_ext
    ((e false).trans ((Composition.followLine_start _ local_lawful _).trans (Category.id_comp _).symm))
    ((v false).trans (Category.id_comp _).symm)
  exact (square.hom_ext ((LineTransport.label local_lawful L square square).trans (e true).symm)
    ((LineTransport.over local_lawful L square square).trans (v true).symm)).trans
      ((discrete H).symm.trans z)

open LineTransport
abbrev ends : Bool → (raise.{0,1}.obj unitContext ⟶ V) := fun _ => code

abbrev forward := pathToEquiv local_lawful ends square square
def equivalence := (Decoding.univalence ends square square).some

/-- Restrict both inverse homotopies, including the complete equivalence
endpoint, along two smooth arrows and two cube maps. -/
theorem smooth_substitution {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : I ⟶ J) (l : J ⟶ K)
    (x : probe.{0} X I ⟶ (paths ends).total) (y : probe.{0} X I ⟶ EquivalenceSpace.total π π) :
    let σ := Decoding.pre.{0} f k
    let τ := Decoding.pre.{0} g l
    ((equivalence.left.reindex (σ ≫ x)).reindex τ).atEnd false =
      ((τ ≫ σ) ≫ x) ≫ forward ≫ equivalence.inv ∧
    ((equivalence.left.reindex (σ ≫ x)).reindex τ).atEnd true = (τ ≫ σ) ≫ x ∧
    ((equivalence.right.reindex (σ ≫ y)).reindex τ).atEnd false =
      ((τ ≫ σ) ≫ y) ≫ equivalence.inv ≫ forward ∧
    ((equivalence.right.reindex (σ ≫ y)).reindex τ).atEnd true = (τ ≫ σ) ≫ y := by
  intro σ τ
  exact ⟨congrArg (((τ ≫ σ) ≫ x) ≫ ·) equivalence.left_start,
    (congrArg (((τ ≫ σ) ≫ x) ≫ ·) equivalence.left_finish).trans (Category.comp_id _),
    congrArg (((τ ≫ σ) ≫ y) ≫ ·) equivalence.right_start,
    (congrArg (((τ ≫ σ) ≫ y) ≫ ·) equivalence.right_finish).trans (Category.comp_id _)⟩

/-- The entire chosen inverse restricts uniquely through pasted squares. -/
theorem pasted {P Q X Y A B : Ordinary.{1}} {r : X ⟶ P} {s : Y ⟶ P}
    {p : A ⟶ Q} {q : B ⟶ Q} {σ : P ⟶ raise.{0,1}.obj unitContext} {τ : Q ⟶ P}
    {a : X ⟶ (paths ends).total} {b : Y ⟶ EquivalenceSpace.total π π}
    {c : A ⟶ X} {d : B ⟶ Y} (h : IsPullback a r (paths ends).display σ)
    (j : IsPullback b s (EquivalenceSpace.display π π) σ)
    (m : IsPullback c p r τ) (n : IsPullback d q s τ) :
    ∃ (g : X ⟶ Y) (v : VerticalInverse r s g) (f : A ⟶ B) (w : VerticalInverse p q f),
      equivalence.Restricts v a b ∧ v.Restricts w c d ∧
      equivalence.Restricts w (c ≫ a) (d ≫ b) ∧
      ∀ {f' : A ⟶ B} (w' : VerticalInverse p q f'),
        equivalence.Restricts w' (c ≫ a) (d ≫ b) → f = f' ∧ HEq w w' := by
  obtain ⟨g, v, l⟩ := VerticalInverse.restrict_exists h j equivalence
  obtain ⟨f, w, t⟩ := VerticalInverse.restrict_exists m n v
  exact ⟨g, v, f, w, l, t, l.paste t, fun _ u =>
    VerticalInverse.Restricts.unique (m.paste_horiz h) (n.paste_horiz j) (l.paste t) u⟩

open SmoothTransportFiber DisplayedFiber
abbrev treeId := VerticalInverse.refl (baseMap (𝟙 SmoothTransportFiber.base))

/-- At the fiber element carrying the return path, even the contraction
of an identity equivalence has distinct endpoints. -/
theorem moving_contraction :
    ∃ (c : _ ⟶ total treeId.over) (H : Line (total treeId.over) (total treeId.over)),
      c ≫ target treeId.over = 𝟙 _ ∧ H.atEnd false = target treeId.over ≫ c ∧
      H.atEnd true = 𝟙 _ ∧
      H.Above (target treeId.over) (Line.const (target treeId.over)) ∧
      H.atEnd false ≠ H.atEnd true := by
  obtain ⟨c, s, t, _⟩ := treeId.fiber_center
  obtain ⟨H, h, z, o⟩ := contract treeId.over (treeId.lawful lawful lawful) t
  obtain ⟨x, a, b, _⟩ := realize treeId.over (problem.p.atEnd false) wall problem.p
    problem.above (Category.comp_id _).symm problem.finish
  refine ⟨c, H, t, z, o, h, fun e => nonconstant ?_⟩
  have v := congrArg (fun m => x ≫ m ≫ source treeId.over) e
  rw [z, o, Category.assoc, s, Category.id_comp, a] at v
  change x ≫ target treeId.over ≫ 𝟙 _ = _ at v
  rw [Category.comp_id, b] at v
  exact v.symm.trans problem.finish.symm

/-- Restrict the inverse, the complete forward witness and the comparison
twice. The endpoint equation only holds after forgetting contractions. -/
theorem twice_substitution {P Q : Ordinary.{1}}
    (σ : P ⟶ EquivalenceSpace.total π π) (τ : Q ⟶ P) :
    ∃ (u : EquivalenceSpace.total π π ⟶ (paths ends).total)
      (H : Line (EquivalenceSpace.total π π) (EquivalenceSpace.total π π)),
      u ≫ (paths ends).display = EquivalenceSpace.display π π ∧
      (((paths ends).line u).reindex σ).reindex τ = (paths ends).line ((τ ≫ σ) ≫ u) ∧
      ((H.reindex σ).reindex τ).atEnd false =
        ((τ ≫ σ) ≫ u) ≫ pathToEquiv local_lawful ends square square ∧
      ((H.reindex σ).reindex τ).atEnd true ≫ EquivalenceSpace.forget π π =
        (τ ≫ σ) ≫ EquivalenceSpace.forget π π := by
  obtain ⟨u, w, H, _, z, o⟩ := local_beta ends square square
  refine ⟨u, H, w, ((paths ends).line_pre u (τ ≫ σ)).symm, ?_, ?_⟩
  · change (τ ≫ σ) ≫ H.atEnd false = _
    rw [z, Category.assoc (τ ≫ σ)]
  · change ((τ ≫ σ) ≫ H.atEnd true) ≫ _ = _
    rw [Category.assoc, o]

/-- The projected loop still acts by the nonidentity involution. -/
theorem filled_monodromy :
    ∃ (L : Line (raise.{0,1}.obj unitContext) V) (z : L.atEnd false = code)
      (o : L.atEnd true = code),
      LineTransport.map (L.post drop) composition_lawful
        ((show IsPullback encode π localMap (L.atEnd false) from z.symm ▸ square).paste_horiz forget_square)
        ((show IsPullback encode π localMap (L.atEnd true) from o.symm ▸ square).paste_horiz forget_square)
        = swap ∧ swap ≠ 𝟙 _ := by
  obtain ⟨L, z, o, h, n⟩ := monodromy
  exact ⟨L, z, o, (forget_transport L (z.symm ▸ square) (o.symm ▸ square)).symm.trans h, n⟩

universe u
variable {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ}

private theorem probe_comp (f : X ⟶ Y) (g : Y ⟶ Z) (k : I ⟶ J) (l : J ⟶ K) :
    Decoding.pre.{u} g l ≫ Decoding.pre f k = Decoding.pre (f ≫ g) (k ≫ l) := by
  unfold Decoding.pre
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 2
  apply NatTrans.ext
  funext P
  apply ConcreteCategory.hom_ext
  intro x
  apply ULift.ext
  exact Prod.ext (Category.assoc x.down.1 g.unop f.unop) (Category.assoc x.down.2 l.unop k.unop)

/-- Compare the two restricted homotopies with direct restriction along
both composite arrows, for arbitrary filled codes. -/
theorem filled_substitution {W T A : Ordinary.{u+1}} {t : T ⟶ W} {a : A ⟶ W}
    {α : T ⟶ Realign.codeSpace} {β : A ⟶ Realign.codeSpace}
    (c : Bool → (W ⟶ baseCodes)) (s : IsPullback α t decoderMap (c false))
    (q : IsPullback β a decoderMap (c true))
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : I ⟶ J) (l : J ⟶ K)
    (x : probe X I ⟶ (paths c).total) (y : probe X I ⟶ EquivalenceSpace.total t a) :
    let v := (filled_univalence c s q).some
    let σ := Decoding.pre.{u} f k
    let τ := Decoding.pre.{u} g l
    let δ := Decoding.pre.{u} (f ≫ g) (k ≫ l)
    (v.left.reindex (σ ≫ x)).reindex τ = v.left.reindex (δ ≫ x) ∧
    (v.right.reindex (σ ≫ y)).reindex τ = v.right.reindex (δ ≫ y) ∧
    ((paths c).line (σ ≫ y ≫ v.inv)).reindex τ = (paths c).line (δ ≫ y ≫ v.inv) := by
  intro v σ τ δ
  have e : τ ≫ σ = δ := probe_comp f g k l
  rw [← e]
  exact ⟨rfl, rfl, ((paths c).line_pre (σ ≫ y ≫ v.inv) τ).symm⟩

/-- Restrict the chosen section, its strict projection law and the relative
homotopy along successive site and cube maps. -/
theorem patch_substitution {W : Ordinary.{u+1}} (c : Bool → (W ⟶ V))
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : I ⟶ J) (l : J ⟶ K)
    (x : probe X I ⟶ (paths c).total) (y : probe X I ⟶ (paths (dropped c)).total) :
    let v := (path_equivalence c).choose
    let σ := Decoding.pre.{u} f k
    let τ := Decoding.pre.{u} g l
    let δ := Decoding.pre.{u} (f ≫ g) (k ≫ l)
    ((paths c).line (σ ≫ y ≫ v.inv)).reindex τ = (paths c).line (δ ≫ y ≫ v.inv) ∧
    (((paths c).line (σ ≫ y ≫ v.inv)).reindex τ).post drop =
      (paths (dropped c)).line (δ ≫ y) ∧
    (v.left.reindex (σ ≫ x)).reindex τ = v.left.reindex (δ ≫ x) ∧
    ((v.left.reindex (σ ≫ x)).reindex τ).atEnd false =
      (δ ≫ x) ≫ pathProjection c ≫ v.inv ∧
    ((v.left.reindex (σ ≫ x)).reindex τ).atEnd true = δ ≫ x := by
  intro v σ τ δ
  have e : τ ≫ σ = δ := probe_comp f g k l
  have h : v.inv ≫ pathProjection c = 𝟙 _ := (path_equivalence c).choose_spec
  rw [← e]
  have a : ((paths c).line (σ ≫ y ≫ v.inv)).reindex τ =
      (paths c).line ((τ ≫ σ) ≫ y ≫ v.inv) :=
    ((paths c).line_pre (σ ≫ y ≫ v.inv) τ).symm
  refine ⟨a, ?_, rfl, congrArg (((τ ≫ σ) ≫ x) ≫ ·) v.left_start,
    (congrArg (((τ ≫ σ) ≫ x) ≫ ·) v.left_finish).trans (Category.comp_id _)⟩
  rw [a, ← PatchCode.project, Category.assoc, Category.assoc y, h, Category.comp_id]

end Examples.SmoothUnivalence
