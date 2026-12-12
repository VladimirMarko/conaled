import SquareKit.Internal.Cubical.SmoothProjectComposition
import SquareKit.Internal.Cubical.SmoothPullbackDescent

/-! Detect equality of operations from pullbacks. Test a patch at each
generalized point and composition on each parameterized line. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.IndexedTree.Patching
open CategoryTheory Opposite SmoothPresentationSite
universe u
variable {A W : Ordinary.{u}} {p : A ⟶ W} {R T : Patching (Projection.ofMap p)}

theorem ext_of_pulls
    (meet : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (w : Value W X I),
      ∃ (B D : Ordinary.{u}) (m : B ⟶ A) (q : B ⟶ D) (n : D ⟶ W) (e : IsPullback m q p n)
        (z : Value D X I), atLabel n z = w ∧ R.pull e = T.pull e) : R = T := by
  apply Patching.ext
  · intro X I S hs w d h
    obtain ⟨B, D, m, q, n, e, z, b, v⟩ := meet w
    subst w
    let a := Descent.above e z d h
    have ha : PatchOver (Projection.ofMap q) z a := Descent.above_over e _ _ h
    refine (patch_congr R (hd := h) rfl (Descent.above_map e _ _ h).symm
      (hc := over_map e.w ha)).trans ?_
    refine (R.pull_patch e hs _ a ha).symm.trans ?_
    rw [v]
    exact (T.pull_patch e hs _ a ha).trans (patch_congr T (hc := h) rfl (Descent.above_map e _ _ h))
  · intro X I S hs m r
    obtain ⟨B, D, g, q, n, e, z, b, v⟩ := meet (atLabel p m)
    let a := pair e m z b.symm
    have l := pair_left e m z b.symm
    refine (congrArg (fun t => R.inverse S hs t r) l.symm).trans ?_
    refine (R.pull_inverse e S hs a r).symm.trans ?_
    rw [v]
    exact (T.pull_inverse e S hs a r).trans (congrArg (fun t => T.inverse S hs t r) l)
end SquareKit.Cubical.SmoothModes.IndexedTree.Patching

namespace SquareKit.Cubical.SmoothModes.Composition
open CategoryTheory SmoothPresentationSite IndexedTree
universe u
variable {A W : Ordinary.{u}} {p : A ⟶ W} {F G : Composition p}

theorem ext_of_pulls (hF : F.Lawful) (hG : G.Lawful)
    (meet : ∀ {D : Ordinary.{u}} (K : Line D W) {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value D X I),
      ∃ (P B T : Ordinary.{u}) (m : P ⟶ D) (z : Value P X I) (g : B ⟶ A) (q : B ⟶ T)
        (s : T ⟶ W) (e : IsPullback g q p s) (H : Line P T),
        atLabel m z = x ∧ K.reindex m = H.post s ∧ pull hF e = pull hG e) : F = G := by
  apply Composition.ext
  intro D K φ b
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨P, B, T, m, z, g, q, s, e, H, a, f, r⟩ := meet K x
  have l : m ≫ F.comp K φ b = m ≫ G.comp K φ b := by
    rw [hF.uniform, hG.uniform]
    refine (project_pull e (b.reindex m) H f hF).symm.trans ?_
    rw [r]
    exact project_pull _ _ _ _ hG
  exact (congrArg (atLabel (F.comp _ _ b)) a).symm.trans
    ((congrArg (fun t => atLabel t z) l).trans (congrArg (atLabel (G.comp _ _ b)) a))
end SquareKit.Cubical.SmoothModes.Composition
