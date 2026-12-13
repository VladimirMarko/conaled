import SquareKit.Internal.Cubical.SmoothPathToEquiv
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

end Examples.SmoothUnivalence
