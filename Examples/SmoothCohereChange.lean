import SquareKit.Internal.Cubical.SmoothNaturalChange

/-! Read both coherences on arbitrary crisp pairs at the recovered comparison. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothCohereChange
open SquareKit.Cubical.SmoothModes Flat CategoryTheory Limits IndexedTree Points StageFilling SquareKit.Cubical.Presheaf Vertical
universe u
variable {K : Context.{u+1}} {A D : Ordinary.{u+1}}
    {p : A ⟶ δ K}
    {a : Bool → (δ K ⟶ A)} (ha : ∀ l, a l ≫ p = 𝟙 _)
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {r : D ⟶ δ K}
    {f : A ⟶ D} (hf : f ≫ r = p)
    (Q : LocalOperations r) (sq : SmallFibers.{u+1,u} r)

include P s ha in
theorem pair_counit :
    let k := IsPullback.of_hasPullback p (delta (p.app here))
    let q := pullback.snd p (delta (p.app here))
    ∃ (b : Bool → (δ (A.obj here) ⟶ _)) (hb : ∀ l, b l ≫ q = 𝟙 _)
      (j : A ⟶ _) (e : IsPullback j p q (delta ((a true).app here)))
      (l : ∀ z, a z ≫ j = delta ((a true).app here) ≫ b z),
      j ≫ pullback.fst _ _ = 𝟙 _ ∧
      Witness.Joined (proj p a) (source p a)
        ((at_pair ha P s).choose ≫ ((Evaluation.fromOps (P.pull k)).pull e).path a)
        (((Evaluation.fromOps (pathOps hb (P.pull k))).pull (pathMap_square e l ha hb)).read) := by
  obtain ⟨v, b, hb, _, _, U, _, j, e, l, _, _, a', _, _, ⟨H, u, y, z⟩, g⟩ :=
    (at_pair ha P s).choose_spec
  let k := IsPullback.of_hasPullback p (delta (p.app here))
  obtain ⟨L, o, f, w, _⟩ := counit_change e ha hb l (Evaluation.fromOps (P.pull k))
    (Evaluation.fromOps (pathOps hb (P.pull k))) g u y z
  exact ⟨b, hb, j, e, l, a', L, o, f, w⟩

include ha hf P Q s sq in
theorem pair_natural :
    let c := fun i => a i ≫ f
    let hc : ∀ i, c i ≫ r = 𝟙 _ := fun i => (Category.assoc _ _ _).trans
      ((congrArg (a i ≫ ·) hf).trans (ha i))
    let w : f ≫ r = p ≫ delta (𝟙 K) := hf.trans (Category.comp_id _).symm
    let k : ∀ i, a i ≫ f = delta (𝟙 K) ≫ c i := fun _ => (Category.id_comp _).symm
    Witness.Joined (target r c) (source p a)
      ((at_pair ha P s).choose ≫ mapBoxPath w k)
      (mapPathBox w k ≫ (at_pair hc Q sq).choose) := by
  intro c hc w k
  obtain ⟨v, b, hb, _, _, U, _, j, e, l, a₁, a₂, a', _, _, _, G⟩ := (at_pair ha P s).choose_spec
  obtain ⟨v', d, hd, _, _, V, _, j', e', l', c₁, c₂, c', _, _, _, G'⟩ := (at_pair hc Q sq).choose_spec
  let h := IsPullback.of_hasPullback p (delta (p.app here))
  let o := IsPullback.of_hasPullback r (delta (r.app here))
  obtain ⟨g, y, z, i, H, I, J, M⟩ := generic_natural h o hb hd a₁ a₂ c₁ c₂ hf Q sq U V
  have B : 𝟙 K ≫ (c true).app here = (a true).app here ≫ f.app here := Category.id_comp _
  have C : f ≫ j' = j ≫ g := by
    apply o.hom_ext
    · erw [Category.assoc, c', Category.comp_id, Category.assoc, i, ← Category.assoc, a', Category.id_comp]
    · erw [Category.assoc, e'.w, ← Category.assoc, hf, Category.assoc, y, ← Category.assoc,
        e.w, Category.assoc]
      rfl
  obtain ⟨L, u, X, Y, _⟩ := natural_change w y B C k z l l' e e' ha hc hb hd G G' I J M
  erw [show source p a ≫ delta (𝟙 K) = source p a from Category.comp_id _] at u
  exact ⟨L, u, X, Y⟩

section
variable {L J : Context.{u+1}} {B C : Ordinary.{u+1}}
    {q : B ⟶ δ L} {t : C ⟶ δ J} {i : K ⟶ L} {j : L ⟶ J} {m : A ⟶ B} {n : B ⟶ C}
    {b : Bool → (δ L ⟶ B)} {c : Bool → (δ J ⟶ C)}
    (h : IsPullback m p q (delta i)) (k : ∀ z, a z ≫ m = delta i ≫ b z)
    (l : IsPullback n q t (delta j)) (d : ∀ z, b z ≫ n = delta j ≫ c z)
    (hb : ∀ z, b z ≫ q = 𝟙 _) (hc : ∀ z, c z ≫ t = 𝟙 _)

theorem successive {U V : Line (space (proj p a)) (paths p a)}
    {W : Line (space (proj q b)) (paths q b)} {T : Line (space (proj t c)) (paths t c)}
    (x : U.Above (proj p a) (Line.const (source p a)))
    (y : V.Above (proj p a) (Line.const (source p a)))
    (u : U.post (pathMap h.w k) = W.reindex (onSource h k ha hb))
    (v : W.post (pathMap l.w d) = T.reindex (onSource l d hb hc))
    (z : V.post (pathMap (composite h l).w (endpoints k d)) =
      T.reindex (onSource (composite h l) (endpoints k d) ha hc)) : U = V := by
  refine pull_join_paste (pathMap_square h k ha hb) (pathMap_square l d hb hc) x y u v ?_
  erw [onSource_comp h k l d ha hb hc,
    pathMap_comp h.w k l.w d rfl (composite h l).w (endpoints k d)] at z
  exact z

end
end Examples.SmoothCohereChange
