import SquareKit.Internal.Cubical.SmoothEquivCorrection

/-! Complete the square relative to its prescribed restriction,
obtaining an extension of a point together with its entire witness. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.VerticalInverse
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree Box PathStart
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
    {P Q A T W : Ordinary.{u}} {φ : Extent P} {a : A ⟶ W} {t : T ⟶ W} {e : T ⟶ A}
    (v : VerticalInverse t a e) (d : PartialFiber a e φ) {F : Composition a} (hF : F.Lawful)
    {G : Composition t} (hG : G.Lawful)

def square (hF : F.Lawful) (hG : G.Lawful) : SquareTube φ A where
  wall i := if i then v.back d hF else (v.forward d hF G).post e
  inner := v.correction d (F := F)
  agree i := by
    apply Line.ext
    intro X I x s
    cases i
    · let y : Value (cylinder φ.part) X I := ⟨x, rfl, s⟩
      exact (congrArg (fun m => atLabel m y) (F.fill_start (v.firstBox d) hF)).trans
        (congrArg (atLabel e) (G.fill_tube (v.forwardBox d hF) hG x.val x.property s)).symm
    · exact (F.backwards_tube (v.backBox d hF) hF x.val x.property s).symm

include hF hG

theorem wall_over (i : Bool) :
    ((v.square d hF hG).wall i).Above a (Line.const (d.b ≫ a)) := by
  cases i
  · intro X I x s
    exact (congrArg (fun m => atLabel m ((v.forward d hF G).val x s)) v.over).trans
      (G.fill_over (v.forwardBox d hF) hG x s)
  · exact F.backwards_over (v.backBox d hF) hF

theorem wall_start (i : Bool) :
    ((v.square d hF hG).wall i).atEnd false = v.center d hF ≫ v.right.atEnd i := by
  cases i
  · rw [v.right_start, ← Category.assoc]
    exact congrArg (· ≫ e) (G.fill_start (v.forwardBox d hF) hG)
  · rw [v.right_finish, Category.comp_id]
    rfl

def finalBox (hF : F.Lawful) (hG : G.Lawful) :
    Box a (Line.const (parameter (Extent.top P) ≫ d.b ≫ a)) (Vertical.extent φ) where
  cap := (v.right.reindex (v.center d hF)).traceMap
  start := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro z
    exact (v.right_over (atLabel (v.center d hF) z.x) z.r).trans
      (F.backwards_over (v.backBox d hF) hF z.x _)
  tube z _ s := (v.square d hF hG).tube z s
  over {X I} z h s := by
    rcases Vertical.on_face z h with hx | ⟨i, l⟩
    · rw [SquareTube.tube_full _ _ _ hx]
      exact F.fill_over (v.firstBox d) hF (X := X) (I := I) ⟨⟨z.x, hx⟩, rfl, s⟩ z.r
    · rw [SquareTube.tube_end _ _ _ i l]
      exact v.wall_over d hF hG i z.x s
  bottom {X I} z h := by
    rcases Vertical.on_face z h with hx | ⟨i, l⟩
    · rw [SquareTube.tube_full _ _ _ hx]
      let x : Value φ.part X I := ⟨z.x, hx⟩
      exact (v.correction_side d hF false x z.r).trans
        (congrArg (fun m => v.right.val (atLabel m x) z.r) (v.center_face d hF).symm)
    · rw [SquareTube.tube_end _ _ _ i l]
      exact (congrArg (fun m => atLabel m z.x) (v.wall_start d hF hG i)).trans
        (congrArg (v.right.val _) l.symm)
  natural z h s f k _ := (v.square d hF hG).natural z h s f k

def path (hF : F.Lawful) (hG : G.Lawful) : Line P A :=
  Line.fromTrace (F.comp _ _ (v.finalBox d hF hG))

theorem path_end (i : Bool) :
    (v.path d hF hG).atEnd i = ((v.square d hF hG).wall i).atEnd true := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  let z : Value (cylinder P) X I := ⟨x, rfl, Cube.endpoint _ i⟩
  have h : Face.Full ((Vertical.extent φ).val z) :=
    (Face.full_join _ _).mpr (.inr (Vertical.edge_end x i))
  exact (hF.full _ _ (v.finalBox d hF hG) z h).trans ((v.square d hF hG).tube_end z _ i rfl)

theorem path_face : (v.path d hF hG).reindex φ.incl = d.path := by
  apply Line.ext
  intro X I x r
  let z : Value (cylinder P) X I := ⟨x.val, rfl, r⟩
  have h : Face.Full ((Vertical.extent φ).val z) :=
    (Face.full_join _ _).mpr (.inl x.property)
  exact (hF.full _ _ (v.finalBox d hF hG) z h).trans
    (((v.square d hF hG).tube_full z _ x.property).trans (v.correction_side d hF true x r))

theorem path_pre (σ : Q ⟶ P) : (v.path d hF hG).reindex σ = v.path (d.pre σ) hF hG := by
  have k : (v.finalBox d hF hG).reindex (cylinderMap σ) = v.finalBox (d.pre σ) hF hG := by
    apply Box.ext
    · exact congrArg (fun K : Line Q A => (v.right.reindex (K.atEnd false)).traceMap)
        (v.back_pre d hF σ)
    intro X I z h r
    refine (v.square d hF hG).pre σ (v.square (d.pre σ) hF hG) (v.correction_pre d hF σ) ?_ z h r
    intro i
    cases i
    · exact congrArg (fun K => Line.post K e) (v.forward_pre d hF hG σ)
    · exact v.back_pre d hF σ
  exact congrArg Line.fromTrace ((hF.uniform _ _ _ (cylinderMap σ)).trans
    (congrArg (F.comp _ _) k))

def extension (hF : F.Lawful) (hG : G.Lawful) : FiberExtension a e (Extent.top W) where
  lift d _ := v.lift d hF G
  path d _ := v.path d hF hG

theorem lawful : (v.extension hF hG).Lawful where
  above {P} {_} d _ {X I} x j :=
    congrArg (fun m : cylinder P ⟶ W => atLabel m (X := X) (I := I) ⟨x, rfl, j⟩)
      (hF.over _ _ (v.finalBox d hF hG))
  start d _ := v.path_end d hF hG false
  finish d _ := (v.path_end d hF hG true).trans (F.backwards_start (v.backBox d hF) hF)
  lift_face d _ := v.lift_face d hF hG
  path_face d _ := v.path_face d hF hG
  lift_pre d _ σ := congrArg (fun K => Line.atEnd K true) (v.forward_pre d hF hG σ)
  path_pre d _ σ := v.path_pre d hF hG σ

end SquareKit.Cubical.SmoothModes.VerticalInverse
