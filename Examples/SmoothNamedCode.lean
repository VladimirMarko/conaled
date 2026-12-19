import SquareKit.Internal.Cubical.SmoothStagedFamily
import SquareKit.Internal.Cubical.SmoothEliminateCode
import Examples.SmoothFixedRecovery
import SquareKit.Internal.Cubical.SmoothNamedInduction

/-! Use both named extensions for the decoder and recover code-refl
on the diagonal in the total space of the universe. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothNamedCode
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter Crisp
universe u
variable {K : Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K}
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A} {x : δ (A.obj here) ⟶ B}
    (h : IsPullback m q p (delta (p.app here))) (l : x ≫ m = Flat.eval A)
    {t : C ⟶ δ (B.obj here)} {j : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x t j a)

variable (C₀ : LocalCode P Decoding.decoderOps.{u})

def exchangeAt :=
  Pair.instanceAt (M.square.paste_horiz (h.paste_horiz C₀.square))
    M.over Pair.localRule

variable {T : LocalOperations (Flat.source t a)} (C₁ : LocalCode T Decoding.decoderOps.{u})
variable (N : NamedCode h C₁)

abbrev Trace (H : M.WithExchange (exchangeAt P h M C₀).inverse N.innerCode) :=
  Diagonal.Binding (H.presentation (P.pull h)) (p.app here) M.diagonal Decoding.decoderOps.{u}

include l in
theorem diagonal_decode :
    ∃ (N : NamedCode h C₁)
      (_ : ByElimination h C₁ N)
      (H : M.WithExchange (exchangeAt P h M C₀).inverse N.innerCode)
      (J : Trace P h M C₀ C₁ N H)
      (I : Match (Flat.box (proj t a)) (N.innerCode.unit ≫ Marked.totalBase N.innerCode))
      (O : Match N.innerCode.unit (Marked.totalBase N.innerCode))
      (_ : Nonempty (Diagonal.Along M.diagonal (H.presentation (P.pull h)) I O J.before J.familyName)),
      let E := AtType.generic M.diagonal J.rule
      ∃ (b : δ (A.obj here) ⟶ M.boxPaths.total)
        (R : M.Branch E (P.pull h) (SmallFibers.pull s h) N.innerCode b)
        (D : Decoded M.point N.innerCode)
        (_ : M.Recovery E (P.pull h) (SmallFibers.pull s h) N.innerCode R D)
        (z : Flat.space p ⟶ N.outerCode.space)
        (n : M.boxPaths.total ⟶ (singleton (diag_over p)).total)
        (f : N.outerCode.space ⟶ (singleton (diag_over p)).total)
        (v : VerticalInverse N.outerCode.display (pairPaths p) f),
        v.Restricts D.laws N.outerCode.unit n ∧
        z ≫ N.outerCode.display = diag p ∧
        (Flat.box p ≫ diag p) ≫ N.outerCode.code = raw.map x ≫ C₁.code ∧
        (Flat.box p ≫ z) ≫ N.outerCode.front =
          (raw.map M.reflPath ≫ Flat.box (proj t a)) ≫ C₁.map := by
  obtain ⟨N, W⟩ := by_elimination P h C₁
  obtain ⟨H⟩ := M.with_exchange (P.pull h) (exchangeAt P h M C₀).inverse N.innerCode
  obtain ⟨I, O, J, b⟩ := M.staged (P.pull h) H (Pair.stagesAt P.lawful).compose_lawful
  refine ⟨N, W, H, J, I, O, b, ?_⟩
  let E := AtType.generic M.diagonal J.rule
  have hc := N.outer_leaf.recover.1
  obtain ⟨b, H, T, ⟨R⟩⟩ := M.box_path E (P.pull h) (SmallFibers.pull s h) N.innerCode
  obtain ⟨D, u, _, ⟨J⟩⟩ := M.recover E (P.pull h) (SmallFibers.pull s h) N.innerCode R H T
  obtain ⟨z, hz, n, f, v, d, _, _, B, _⟩ :=
    both_decode h l N.square N.second D N.outerCode hc P
  refine ⟨b, R, D, J, z, n, f, v, B, hz, ?_, ?_⟩
  · rw [← diag_box h M.point l N.square N.second]
    erw [introMap, Category.assoc, Category.assoc, ← Category.assoc (Flat.box q), N.branch]
    rfl
  · rw [← d, centerCode, u]
    erw [Flat.inner, Category.assoc, Category.assoc, Category.assoc, ← Category.assoc N.innerCode.unit,
      N.restrict.map]
    exact (Category.assoc _ _ _).symm
end Examples.SmoothNamedCode


namespace Examples.SmoothNamedCode
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Mixed Decoding SectionSpace
universe u
variable {K : Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K}
    (P : LocalOperations p) {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    {h : IsPullback m q p (delta (p.app here))}
    {t : C ⟶ δ (B.obj here)} {a : Bool → (δ (B.obj here) ⟶ C)}
    {T : LocalOperations (Flat.source t a)} {N : LocalCode T decoderOps.{u}}
    (D : Flat.NamedCode h N)

include P in
theorem dependent_term :
    ∃ V : Universal (Flat.box p) (Flat.display p) localMap.{u},
    ∀ z : Sections D.innerCode.display,
      ∃ (J : Run (Flat.first_branch h) (Flat.pairSquare p) V D.outerCode.code
          (z.val ≫ D.innerCode.front))
        (w : Sections D.outerCode.display),
        w.val ≫ D.outerCode.front = J.result.value ∧ D.first ≫ w.val = z.val ≫ D.outerCode.unit := by
  obtain ⟨V⟩ := Flat.eliminate_local P
  refine ⟨V, fun z => ?_⟩
  have b : (z.val ≫ D.innerCode.front) ≫ localMap = D.first ≫ D.outerCode.code := by
    erw [Category.assoc, D.innerCode.decoded.w, ← Category.assoc, z.property, Category.id_comp,
      D.outer_leaf.code]
    rfl
  obtain ⟨J⟩ := run (Flat.first_branch h) (Flat.pairSquare p) D.second D.square.w V b
  have e := Run.output _ _ _ J
  let w := D.outerCode.decoded.lift J.result.value (𝟙 _) (e.trans (Category.id_comp _).symm)
  have u : w ≫ D.outerCode.front = J.result.value := D.outerCode.decoded.lift_fst _ _ _
  have v : w ≫ D.outerCode.display = 𝟙 _ := D.outerCode.decoded.lift_snd _ _ _
  refine ⟨J, ⟨w,v⟩, u, ?_⟩
  change D.first ≫ w = _
  apply D.outerCode.decoded.hom_ext
  · erw [Category.assoc, u, Category.assoc, D.outer_leaf.map]
    exact Run.compute _ _ D.second D.square.w _ J
  · erw [Category.assoc, v, Category.comp_id, Category.assoc, D.outerCode.unit_square.w,
      ← Category.assoc, z.property, Category.id_comp]
end Examples.SmoothNamedCode

namespace Examples.SmoothNamedCode
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Mixed Decoding SectionSpace Flat
universe u
variable {K L H : Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K} {q : B ⟶ δ L}
    {r : C ⟶ δ H} {m : B ⟶ A} {n : C ⟶ B} {k : L ⟶ K} {l : H ⟶ L}
    (h : IsPullback m q p (delta k)) (g : IsPullback n r q (delta l))
    (P : LocalOperations p)

include P in
theorem twice :
    ∃ V : Universal (box p) (Flat.display p) localMap.{u},
    ∀ (θ : Flat.space p ⟶ PatchCode.V.{u}) (z : raw.obj A ⟶ _),
      z ≫ localMap = box p ≫ θ →
      ∃ (J : AtBase V θ z) (R : Changed h V (θ := θ) (z := z))
        (S : Changed (composite g h) V (θ := θ) (z := z)),
        R.result.value = change h ≫ J.result.value ∧
        S.result.value = change g ≫ R.result.value ∧
        S.result.value = change (composite g h) ≫ J.result.value ∧
        box r ≫ S.result.value = raw.map n ≫ raw.map m ≫ z := by
  obtain ⟨V⟩ := eliminate_local P
  refine ⟨V, fun θ z e => ?_⟩
  obtain ⟨J⟩ := on_base V e
  obtain ⟨R, a, _⟩ := specialize h V J
  obtain ⟨S, b, c⟩ := specialize (composite g h) V J
  refine ⟨J, R, S, a, paste_specialize h V g R S, b, ?_⟩
  rw [c, raw.map_comp, Category.assoc]
end Examples.SmoothNamedCode
