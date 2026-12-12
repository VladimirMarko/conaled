import SquareKit.Internal.Cubical.SmoothPathStart
import SquareKit.Internal.Cubical.SmoothPullbackComposition
import SquareKit.Internal.Cubical.SmoothPointExtension

/-! Transpose dependent lines along the point adjunction and lift them in a pullback. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Presheaf Box
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {P Q A W : Ordinary.{u}} {B C : Context.{u}}

def Line.fromTrace (f : sides (Extent.top P) ⟶ A) : Line P A where
  val {X I} x r := atLabel f (X := X) (I := I) ⟨x,rfl,r⟩
  natural x r g k := by
    let t : Side (Extent.top P) _ _ := ⟨x,rfl,r⟩
    exact (label_move f t g k).symm.trans (congrArg (atLabel f) (Side.move_eq t g k))

theorem Line.fromTrace_traceMap (L : Line P A) : Line.fromTrace L.traceMap = L := rfl

theorem Line.traceMap_post (L : Line P A) (σ : A ⟶ W) :
    (L.post σ).traceMap = L.traceMap ≫ σ := rfl

theorem Line.ext {K L : Line P W}
    (h : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I) (r), K.val x r = L.val x r) :
    K = L := by
  cases K
  cases L
  congr 1
  funext X I x r
  exact h x r

theorem Line.pullback {π : A ⟶ W} {q : P ⟶ Q} {α : A ⟶ P} {σ : W ⟶ Q}
    (e : IsPullback α π q σ) {T : Ordinary.{u}} (K : Line T P) (L : Line T W)
    (h : K.post q = L.post σ) :
    ∃ R : Line T A, R.post α = K ∧ R.post π = L := by
  have w : K.traceMap ≫ q = L.traceMap ≫ σ := congrArg Line.traceMap h
  refine ⟨Line.fromTrace (e.lift K.traceMap L.traceMap w), ?_, ?_⟩
  · exact congrArg Line.fromTrace (e.lift_fst _ _ _)
  · exact congrArg Line.fromTrace (e.lift_snd _ _ _)

namespace Points
abbrev δ (B : Context.{u}) := constantMode.inverseImage.obj B

set_option backward.isDefEq.respectTransparency false
def onLine (L : Line P W) : Line (atPoint P) (atPoint W) where
  val x r := L.val (X := here) x r
  natural x r f k := by
    have h := L.natural (X := here) x r (𝟙 here) k
    rw [move_here, move_here] at h
    exact h

def tracePoint (K : Line (atPoint P) (δ B)) : (sides (Extent.top P)).obj here ⟶ B where
  app I := TypeCat.ofHom fun t => K.val (X := here) (I := I) t.x t.r
  naturality I J k := by
    apply ConcreteCategory.hom_ext
    intro t
    have h := K.natural (X := here) (I := I) t.x t.r (𝟙 here) k
    rw [move_here] at h
    have e := (move_here (P := sides (Extent.top P)) t k).symm.trans (Side.move_eq t (𝟙 here) k)
    change K.val (X := here) (I := J) (((sides (Extent.top P)).obj here).map k t).x
      (((sides (Extent.top P)).obj here).map k t).r = _
    rw [e]
    change K.val (X := here) (I := J) (move (W := P) t.x (𝟙 here) k) (Cube.comp k.unop t.r) = _
    rw [move_here]
    exact h.symm

def transpose (K : Line (atPoint P) (δ B)) : Line P (space B) :=
  Line.fromTrace (assemble (P := sides (Extent.top P)) (tracePoint K))

theorem transpose_post (K : Line (atPoint P) (δ B)) (p : B ⟶ C) :
    (transpose K).post (arrow p) = transpose (K.post (StageFilling.delta p)) :=
  congrArg Line.fromTrace (assemble_post (A := sides (Extent.top P)) (tracePoint K) p)

theorem transpose_end (K : Line (atPoint P) (δ B)) (b : Bool) :
    (transpose K).atEnd b = assemble (P := P) ((K.atEnd b).app here) :=
  assemble_pre (sectionOn (Extent.top P) (𝟙 P) (fun _ => rfl) (.endpt P b)) (tracePoint K)

theorem transpose_onLine (L : Line P W) (v : W.obj here ⟶ B) :
    transpose ((onLine L).post (StageFilling.delta v)) = L.post (assemble v) :=
  congrArg Line.fromTrace (assemble_pre L.traceMap v).symm

theorem onLine_reindex (L : Line P W) (i : Q ⟶ P) :
    onLine (L.reindex i) = (onLine L).reindex (StageFilling.delta (i.app here)) := rfl

theorem onLine_end (L : Line P W) (b : Bool) :
    (onLine L).atEnd b = StageFilling.delta ((L.atEnd b).app here) := rfl

theorem transpose_above {p : B ⟶ C} {v : W.obj here ⟶ C}
    {K : Line (atPoint P) (δ B)} {L : Line P W}
    (h : K.Above (StageFilling.delta p) ((onLine L).post (StageFilling.delta v))) :
    (transpose K).post (arrow p) = L.post (assemble v) := by
  rw [transpose_post, ← transpose_onLine]
  exact congrArg transpose (Line.ext (fun x r => h x r))

/-- Descend a dependent line from points, with prescribed endpoints
in the full pullback. -/
theorem lift_line {p : B ⟶ C} {v : W.obj here ⟶ C} {r : A ⟶ space B} {q : A ⟶ W}
    (e : IsPullback r q (arrow p) (assemble v)) (L : Line P W)
    (K : Line (atPoint P) (δ B))
    (h : K.Above (StageFilling.delta p) ((onLine L).post (StageFilling.delta v)))
    {a b : P ⟶ A}
    (h₀ : assemble (P := P) ((K.atEnd false).app here) = a ≫ r)
    (h₁ : assemble (P := P) ((K.atEnd true).app here) = b ≫ r)
    (l₀ : L.atEnd false = a ≫ q) (l₁ : L.atEnd true = b ≫ q) :
    ∃ T : Line P A, T.post q = L ∧ T.atEnd false = a ∧ T.atEnd true = b := by
  obtain ⟨T,tr,tq⟩ := Line.pullback e (transpose K) L (transpose_above h)
  refine ⟨T,tq,e.hom_ext ?_ ?_,e.hom_ext ?_ ?_⟩
  · exact (congrArg (fun t => Line.atEnd t false) tr).trans ((transpose_end K false).trans h₀)
  · exact (congrArg (fun t => Line.atEnd t false) tq).trans l₀
  · exact (congrArg (fun t => Line.atEnd t true) tr).trans ((transpose_end K true).trans h₁)
  · exact (congrArg (fun t => Line.atEnd t true) tq).trans l₁

end Points
end SquareKit.Cubical.SmoothModes
