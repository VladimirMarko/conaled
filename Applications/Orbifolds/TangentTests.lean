import Applications.Orbifolds.TangentStages
import Mathlib.CategoryTheory.Limits.FullSubcategory

/-! Exact spaces on algebra stages. A test is a cone detected on underlying sets. -/
noncomputable section
namespace Orbifolds.TangentStages
open CategoryTheory SquareKit SmoothAlgebra VerticalFamilies
attribute [local instance] DualExtension.smoothStructure planeStructure

abbrev Space := Alg ⥤ Type

def underlying : Space where
  obj R := R.Carrier
  map f := ↾(hom f).toFun

/-- Legs with equations between their postcomposites. -/
structure Diagram where
  I : Type
  X : Alg
  Y : I → Alg
  leg : ∀ i, X ⟶ Y i
  J : Type
  Z : J → Alg
  left : J → I
  right : J → I
  f : ∀ j, Y (left j) ⟶ Z j
  g : ∀ j, Y (right j) ⟶ Z j
  comm : ∀ j, leg (left j) ≫ f j = leg (right j) ≫ g j

namespace Diagram
variable (K : Diagram) (F : Space)
def Matches (a : ∀ i, F.obj (K.Y i)) :=
  ∀ j, F.map (K.f j) (a (K.left j)) = F.map (K.g j) (a (K.right j))

def Exact := ∀ a, K.Matches F a → ∃! x : F.obj K.X, ∀ i, F.map (K.leg i) x = a i

theorem detect (e : K.Exact F) (x y : F.obj K.X)
    (h : ∀ i, F.map (K.leg i) x = F.map (K.leg i) y) : x = y := by
  refine (e (fun i => F.map (K.leg i) y) ?_).unique h (fun _ => rfl)
  intro j
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← F.map_comp,← F.map_comp,K.comm]

def change (H : Alg ⥤ Alg) : Diagram where
  I := K.I
  X := H.obj K.X
  Y i := H.obj (K.Y i)
  leg i := H.map (K.leg i)
  J := K.J
  Z j := H.obj (K.Z j)
  left := K.left
  right := K.right
  f j := H.map (K.f j)
  g j := H.map (K.g j)
  comm j := by rw [← H.map_comp,← H.map_comp,K.comm]

theorem dual_exact (h : K.Exact underlying) : (K.change D).Exact underlying := by
  intro a ha
  obtain ⟨x,hx,ux⟩ := h (fun i => (a i).fst) (fun j => congrArg TrivSqZeroExt.fst (ha j))
  obtain ⟨y,hy,uy⟩ := h (fun i => (a i).snd) (fun j => congrArg TrivSqZeroExt.snd (ha j))
  exact ⟨⟨x,y⟩,fun i => TrivSqZeroExt.ext (hx i) (hy i),fun z hz =>
    TrivSqZeroExt.ext (ux z.fst fun i => congrArg TrivSqZeroExt.fst (hz i))
      (uy z.snd fun i => congrArg TrivSqZeroExt.snd (hz i))⟩

end Diagram


theorem Diagram.plane_exact (K : Diagram) (h : K.Exact underlying) (n : ℕ) :
    (K.change (W n)).Exact underlying := by
  intro a ha
  obtain ⟨x,hx,ux⟩ := h (fun i => (a i).fst) (fun j => congrArg TrivSqZeroExt.fst (ha j))
  have ex (k : Fin n) := h (fun i => (a i).snd k) (fun j => congrArg (fun t => t.snd k) (ha j))
  unfold ExistsUnique at ex
  choose y hy uy using ex
  exact ⟨⟨x,y⟩,fun i => TrivSqZeroExt.ext (hx i) (funext fun k => hy k i),fun z hz =>
    TrivSqZeroExt.ext (ux z.fst fun i => congrArg TrivSqZeroExt.fst (hz i))
      (funext fun k => uy k (z.snd k) fun i => congrArg (fun t => t.snd k) (hz i))⟩

def ExactSpace : ObjectProperty Space := fun F =>
  ∀ K : Diagram, K.Exact underlying → K.Exact F

abbrev Ambient := ObjectProperty.FullSubcategory ExactSpace

def prolong (H : Alg ⥤ Alg)
    (h : ∀ K : Diagram, K.Exact underlying → (K.change H).Exact underlying) :
    Ambient ⥤ Ambient :=
  ObjectProperty.lift ExactSpace (ObjectProperty.ι ExactSpace ⋙
    (Functor.whiskeringLeft _ _ (Type)).obj H)
    (fun F K k => F.property (K.change H) (h K k))

def tangent := prolong D Diagram.dual_exact
def axes (n : ℕ) := prolong (W n) (fun K h => K.plane_exact h n)

abbrev points (A : Alg) : Space where
  obj B := Hom A.Carrier B.Carrier
  map f := ↾(fun x => (hom f).comp x)

theorem represented (A : Alg) : ExactSpace (points A) := by
  intro K e a ha
  have ex (z : A.Carrier) : ∃ x : K.X.Carrier, ∀ i, hom (K.leg i) x = a i z :=
    (e (fun i => a i z) (fun j => congrArg (fun t => t z) (ha j))).exists
  choose b hb using ex
  have law : ∀ {n} (f : Operation n) (z : Fin n → A.Carrier),
      b (act f z) = act f (fun j => b (z j)) := by
    intro n f z
    apply K.detect underlying e
    intro i
    change hom (K.leg i) _ = hom (K.leg i) _
    rw [hb,(hom (K.leg i)).map_act,(a i).map_act]
    simp only [hb]
  refine ⟨⟨b,law⟩,fun i => Hom.ext fun z => hb z i,?_⟩
  intro y hy
  apply Hom.ext
  intro z
  apply K.detect underlying e
  intro i
  exact (congrArg (fun t => t z) (hy i)).trans (hb z i).symm


def star (R : Alg) (n : ℕ) : Diagram where
  I := Option (Fin n)
  X := (W n).obj R
  Y i := match i with
    | none => R
    | some _ => D.obj R
  leg i := match i with
    | none => (point n).app R
    | some k => (col k).app R
  J := Fin n
  Z _ := R
  left i := some i
  right _ := none
  f _ := p.app R
  g _ := 𝟙 R
  comm _ := rfl

theorem star_exact (R : Alg) (n : ℕ) : (star R n).Exact underlying := by
  intro a ha
  refine ⟨⟨a none,fun i => (a (some i)).snd⟩,?_,?_⟩
  · rintro (_ | i)
    · rfl
    · exact TrivSqZeroExt.ext (ha i).symm rfl
  · intro z hz
    exact TrivSqZeroExt.ext (hz none)
      (funext fun i => congrArg TrivSqZeroExt.snd (hz (some i)))

def fork (R : Alg) : Diagram where
  I := Unit
  X := (W 2).obj R
  Y _ := D.obj (D.obj R)
  leg _ := w R
  J := Unit
  Z _ := D.obj R
  left _ := ()
  right _ := ()
  f _ := p.app (D.obj R)
  g _ := constant R
  comm _ := equalizes R

theorem fork_exact (R : Alg) : (fork R).Exact underlying := by
  intro a ha
  let z : DualNumber (DualNumber R.Carrier) := a ()
  have h : z.fst.snd = 0 := congrArg TrivSqZeroExt.snd (ha ())
  refine ⟨⟨z.fst.fst,![z.snd.snd,z.snd.fst]⟩,?_,?_⟩
  · intro i
    change hom (w R) _ = z
    erw [w_apply]
    exact TrivSqZeroExt.ext (TrivSqZeroExt.ext rfl h.symm) rfl
  · intro u hu
    have t : hom (w R) u = z := hu ()
    erw [w_apply] at t
    refine TrivSqZeroExt.ext ?_ ?_
    · exact congrArg (fun q => q.fst.fst) t
    funext i
    fin_cases i
    · exact congrArg (fun q => q.snd.snd) t
    · exact congrArg (fun q => q.snd.fst) t

def iter : ℕ → Alg ⥤ Alg
  | 0 => 𝟭 _
  | n+1 => iter n ⋙ D

theorem iter_exact (K : Diagram) (h : K.Exact underlying) (n : ℕ) :
    (K.change (iter n)).Exact underlying := by
  induction n with
  | zero => exact h
  | succ n ih => exact (K.change (iter n)).dual_exact ih

theorem powers (F : Ambient) (R : Alg) (n k : ℕ) :
    ((star R n).change (iter k)).Exact F.obj :=
  F.property _ (iter_exact _ (star_exact R n) k)

theorem vertical (F : Ambient) (R : Alg) (k : ℕ) :
    ((fork R).change (iter k)).Exact F.obj :=
  F.property _ (iter_exact _ (fork_exact R) k)


variable {H L : Alg ⥤ Alg}
abbrev Stable (H : Alg ⥤ Alg) :=
  ∀ K : Diagram, K.Exact underlying → (K.change H).Exact underlying

def induce (h : Stable H) (k : Stable L) (u : H ⟶ L) :
    prolong H h ⟶ prolong L k where
  app F := ObjectProperty.homMk (Functor.whiskerRight u F.obj)
  naturality _ _ f := by
    ext R x
    exact ConcreteCategory.congr_hom (f.hom.naturality (u.app R)).symm x

def projection : tangent ⟶ 𝟭 Ambient :=
  induce Diagram.dual_exact (H := D) (L := 𝟭 _) (fun _ t => t) p

def sectionZero : 𝟭 Ambient ⟶ tangent :=
  induce (H := 𝟭 _) (fun _ t => t) Diagram.dual_exact e

def addition : axes 2 ⟶ tangent :=
  induce (fun K t => K.plane_exact t 2) Diagram.dual_exact m

theorem twice : Stable (D ⋙ D) := fun K t => (K.change D).dual_exact (K.dual_exact t)

def lift : tangent ⟶ tangent ⋙ tangent := induce Diagram.dual_exact twice l
def swap : tangent ⋙ tangent ⟶ tangent ⋙ tangent := induce twice twice c

/-- A pointwise test also gives a unique natural filler for every parameter space. -/
theorem natural_filler (P Q : Space) {I : Type} (B : I → Space)
    (legs : ∀ i, Q ⟶ B i) (a : ∀ i, P ⟶ B i)
    (sep : ∀ R (x y : Q.obj R), (∀ i, (legs i).app R x = (legs i).app R y) → x = y)
    (sol : ∀ R (x : P.obj R), ∃ y : Q.obj R, ∀ i, (legs i).app R y = (a i).app R x) :
    ∃! b : P ⟶ Q, ∀ i, b ≫ legs i = a i := by
  choose b hb using sol
  have nat : ∀ ⦃R S⦄ (k : R ⟶ S), P.map k ≫ (↾(b S)) = (↾(b R)) ≫ Q.map k := by
    intro R S k
    ext x
    apply sep
    intro i
    change (legs i).app S (b S (P.map k x)) = (legs i).app S (Q.map k (b R x))
    rw [hb,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,(legs i).naturality,
      (a i).naturality,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,hb]
  refine ⟨⟨fun R => ↾(b R),nat⟩,fun i => ?_,fun u hu => ?_⟩
  · ext R x
    exact hb R x i
  · ext R x
    apply sep
    intro i
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hu i) R) x).trans (hb R x i).symm

theorem prolonged_addition (F : Ambient) (R : Alg) :
    (tangent.map (addition.app F)).hom.app R = F.obj.map (m.app (D.obj R)) := rfl

theorem addition_on_tangent (F : Ambient) (R : Alg) :
    (addition.app (tangent.obj F)).hom.app R = F.obj.map (D.map (m.app R)) := rfl

theorem interchange_addition (F : Ambient) (R : Alg) :
    (tangent.map (addition.app F)).hom.app R ≫ (swap.app F).hom.app R =
    F.obj.map (interchange R) ≫ (addition.app (tangent.obj F)).hom.app R := by
  change F.obj.map (m.app (D.obj R)) ≫ F.obj.map (c.app R) = _ ≫ F.obj.map (D.map (m.app R))
  rw [← F.obj.map_comp,← F.obj.map_comp,flip_m]


/-- Factor a family through the actual lifted pair, at any depth. -/
theorem vertical_family (P : Space) (F : Ambient) (k : ℕ)
    (a : P ⟶ (D ⋙ D) ⋙ iter k ⋙ F.obj)
    (h : ∀ R x, F.obj.map ((iter k).map (p.app (D.obj R))) (a.app R x) =
      F.obj.map ((iter k).map (constant R)) (a.app R x)) :
    ∃! b : P ⟶ W 2 ⋙ iter k ⋙ F.obj, ∀ R x,
      F.obj.map ((iter k).map (w R)) (b.app R x) = a.app R x := by
  let Q := W 2 ⋙ iter k ⋙ F.obj
  let B := (D ⋙ D) ⋙ iter k ⋙ F.obj
  let leg : Q ⟶ B := {
    app R := F.obj.map ((iter k).map (w R))
    naturality := by
      intro R S f
      have eq : (W 2).map f ≫ w S = w R ≫ (D ⋙ D).map f := by
        apply Hom.ext
        intro z
        change hom (w S) (planeChange (hom f) z) =
          MixedTransport.dual (MixedTransport.dual (hom f)) (hom (w R) z)
        erw [w_apply,w_apply]
        exact TrivSqZeroExt.ext (TrivSqZeroExt.ext rfl (map_zero (hom f).toAlgHom).symm) rfl
      exact (iter k ⋙ F.obj).map_comp _ _ |>.symm.trans
        ((congrArg (iter k ⋙ F.obj).map eq).trans ((iter k ⋙ F.obj).map_comp _ _)) }
  have solution := natural_filler P Q (fun _ : Unit => B) (fun _ => leg) (fun _ => a)
    (fun R x y hh => Diagram.detect _ _ (vertical F R k) x y (fun _ => hh ()))
    (fun R x => (vertical F R k (fun _ => a.app R x) (fun _ => h R x)).exists)
  obtain ⟨b,hb,ub⟩ := solution
  refine ⟨b,fun R x => ConcreteCategory.congr_hom (NatTrans.congr_app (hb ()) R) x,?_⟩
  intro v hv
  apply ub
  intro i
  ext R x
  exact hv R x

abbrev branch {n : ℕ} : Option (Fin n) → (Alg ⥤ Alg)
  | none => 𝟭 _
  | some _ => D

def spoke {n : ℕ} (i : Option (Fin n)) : W n ⟶ branch i :=
  match i with
  | none => point n
  | some j => col j

theorem power_family (P : Space) (F : Ambient) (n k : ℕ)
    (a : ∀ i : Option (Fin n), P ⟶ branch i ⋙ iter k ⋙ F.obj)
    (h : ∀ R x (i : Fin n), F.obj.map ((iter k).map (p.app R)) ((a (some i)).app R x) =
      (a none).app R x) :
    ∃! b : P ⟶ W n ⋙ iter k ⋙ F.obj, ∀ i,
      b ≫ Functor.whiskerRight (spoke i) (iter k ⋙ F.obj) = a i := by
  apply natural_filler
  · intro R x y e
    apply Diagram.detect _ _ (powers F R n k)
    rintro (_ | i)
    · exact e none
    · exact e (some i)
  · intro R x
    let vals : ∀ i, F.obj.obj (((star R n).change (iter k)).Y i) := fun i =>
      match i with
      | none => (a none).app R x
      | some j => (a (some j)).app R x
    have ok : ((star R n).change (iter k)).Matches F.obj vals := by
      intro i
      change _ = F.obj.map ((iter k).map (𝟙 R)) ((a none).app R x)
      erw [(iter k).map_id,F.obj.map_id]
      exact h R x i
    obtain ⟨y,hy,_⟩ := powers F R n k vals ok
    refine ⟨y,?_⟩
    rintro (_ | i)
    · exact hy none
    · exact hy (some i)

end Orbifolds.TangentStages
