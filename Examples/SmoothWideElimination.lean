import SquareKit.Internal.Cubical.SmoothWideMotive
import SquareKit.Internal.Cubical.SmoothExchangeTerm

/-! The domain and motive have independent fiber bounds. Test both
orders of levels and two changes of the actual motive display. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothWideElimination
open CategoryTheory Limits SquareKit.Cubical.SmoothModes IndexedTree Points StageFilling
  SectionSpace Mixed Decoding Flat
universe u v
section
variable {K : SquareKit.Cubical.Presheaf.Context.{max (u+1) (v+1)}}
    {A M : Ordinary.{max (u+1) (v+1)}} {p : A ⟶ δ K} {q : M ⟶ Flat.space p}

theorem apply_family (a : SmallFibers.{max (u+1) (v+1),u} p) (P : LocalOperations p)
    (b : SmallFibers.{max (u+1) (v+1),v} q) (Q : LocalOperations q)
    (z : raw.obj A ⟶ M) (e : z ≫ q = box p) :
    SmallFibers.{max (u+1) (v+1),u} (Flat.display p) ∧
    ∃ (V : Universal (box p) (Flat.display p) (raise.{v+1,u+1}.map localMap.{v}))
      (J : Elimination V (Wide.localFamily.{v,u+1} b Q) z),
      J.value ≫ q = 𝟙 _ ∧ box p ≫ J.value = z := by
  obtain ⟨V, h⟩ := eliminate_family.{v,u+1} P
  obtain ⟨J⟩ := h b Q z e
  exact ⟨Flat.small a, V, J, J.over, J.compute⟩

end

section
variable {K : SquareKit.Cubical.Presheaf.Context.{2}}
    {A M : Ordinary.{2}} {p : A ⟶ δ K} {q : M ⟶ Flat.space p}
    (P : LocalOperations p) (Q : LocalOperations q) (z : raw.obj A ⟶ M) (e : z ≫ q = box p)

include P Q e in
theorem larger_motive (a : SmallFibers.{2,0} p) (b : SmallFibers.{2,1} q) :
    ∃ w : Flat.space p ⟶ M, w ≫ q = 𝟙 _ ∧ box p ≫ w = z := by
  obtain ⟨_, _, J, l, r⟩ := apply_family.{0,1} a P b Q z e
  exact ⟨J.value, l, r⟩

include P Q e in
theorem smaller_motive (a : SmallFibers.{2,1} p) (b : SmallFibers.{2,0} q) :
    ∃ w : Flat.space p ⟶ M, w ≫ q = 𝟙 _ ∧ box p ≫ w = z := by
  obtain ⟨_, _, J, l, r⟩ := apply_family.{1,0} a P b Q z e
  exact ⟨J.value, l, r⟩

end

variable {K L H : SquareKit.Cubical.Presheaf.Context.{max (u+1) v}}
    {A B C M M' M'' : Ordinary.{max (u+1) v}}
    {p : A ⟶ δ K} {r : B ⟶ δ L} {s : C ⟶ δ H}
    {q : M ⟶ Flat.space p} {q' : M' ⟶ Flat.space r} {q'' : M'' ⟶ Flat.space s}
    {m : B ⟶ A} {k : L ⟶ K} (h : IsPullback m r p (delta k))
    {n : C ⟶ B} {l : H ⟶ L} (g : IsPullback n s r (delta l))
    {f : M' ⟶ M} (t : IsPullback f q' q (change h))
    {b : M'' ⟶ M'} (w : IsPullback b q'' q' (change g))
    (P : LocalOperations p) (a : SmallFibers.{max (u+1) v,u} q)
    (Q : LocalOperations q) (z : raw.obj A ⟶ M) (e : z ≫ q = box p)

include P e in
theorem twice :
    ∃ (V : Universal (box p) (Flat.display p) (raise.{u+1,v}.map localMap.{u}))
      (J : Elimination V (Wide.localFamily.{u,v} a Q) z)
      (R : J.AtChange h t) (S : J.AtChange (composite g h)
        (show IsPullback (b ≫ f) q'' q (change (composite g h)) from by
          rw [change_comp g h]; exact w.paste_horiz t)),
      box r ≫ R.value = R.branch ∧ box s ≫ S.value = S.branch ∧
      S.value ≫ b = change g ≫ R.value ∧ S.branch ≫ b = raw.map n ≫ R.branch ∧
      S.run.result.value = change g ≫ R.run.result.value := by
  obtain ⟨V, o⟩ := eliminate_family.{u,v} P
  obtain ⟨J⟩ := o a Q z e
  obtain ⟨R⟩ := J.specialize h t
  have u : IsPullback (b ≫ f) q'' q (change (composite g h)) := by
    rw [change_comp g h]
    exact w.paste_horiz t
  obtain ⟨S⟩ := J.specialize (composite g h) u
  exact ⟨V, J, R, S, R.compute, S.compute, Elimination.paste R g w S⟩

end Examples.SmoothWideElimination
