import SquareKit.Internal.Cubical.SmoothEnds
import SquareKit.Internal.Cubical.SmoothFilledUniverse

/-! A quasi-inverse over the parameter gives a line between
the specified filled codes. Both endpoint choices are retained. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree Box PathStart
universe u

def VerticalInverse.refl {A W : Ordinary.{u}} (a : A ⟶ W) : VerticalInverse a a (𝟙 A) where
  over := Category.id_comp _
  inv := 𝟙 A
  inv_over := Category.id_comp _
  left := Line.const (𝟙 A)
  left_over _ _ := rfl
  left_start := (Category.id_comp _).symm
  left_finish := rfl
  right := Line.const (𝟙 A)
  right_over _ _ := rfl
  right_start := (Category.id_comp _).symm
  right_finish := rfl

namespace Mixed.Decoding
open Realign
variable {W T A : Ordinary.{u+1}} {t : T ⟶ W} {a : A ⟶ W} {e : T ⟶ A}
    {c d : W ⟶ baseCodes} {α : T ⟶ codeSpace} {β : A ⟶ codeSpace}

theorem common_code_transport {D : Bool → Ordinary.{u+1}}
    {p : ∀ i, D i ⟶ W} {b : ∀ i, D i ⟶ codeSpace} {r : Bool → (W ⟶ baseCodes)}
    (s : ∀ i, IsPullback (b i) (p i) decoderMap (r i))
    (q : IsPullback β a decoderMap d)
    {f : ∀ i, D i ⟶ A} (v : ∀ i, VerticalInverse (p i) a (f i)) :
    ∃ L : Line W baseCodes, (∀ i, L.atEnd i = r i) ∧
      ∀ (P : Ordinary.{u+1}) (x : P ⟶ W) (K : Line P codeSpace)
        (y : ∀ i, P ⟶ D i), K.Above decoderMap (L.reindex x) →
        (∀ i, K.atEnd i = y i ≫ b i) → (∀ i, y i ≫ p i = x) →
        ∃ H : Line P A, H.Above a (Line.const x) ∧ ∀ i, H.atEnd i = y i ≫ f i := by
  let j := Ends.square p r b s
  let k := (cylinder_square a).flip.paste_horiz q
  let z := Ends.side_square a
  let u := Ends.inverse (U := fun _ => A) (a := fun _ => a) (e := f) v
  let g : Glue (edge W) (cylinderMap a) (Ends.display p)
      (Ends.map (U := fun _ => A) f ≫ Ends.join (T := fun _ => A) (Vertical.insert A)) :=
    ⟨by rw [Category.assoc, z.w, ← Category.assoc, u.over]⟩
  have hf := Composition.pull_lawful composition_lawful k
  have hg := Composition.pull_lawful composition_lawful j
  have he := u.lawful (Composition.pull_lawful hf z) hg
  have hu := FiberExtension.ambient_lawful z _ he
  have h : SmallFibers.{u+1, u} decoderMap := universal_small underlying.{u}
  obtain ⟨m, n, pb, hm, hn, _⟩ := Realign.classify (g.small (SmallFibers.pull h k) (SmallFibers.pull h j))
    (g.compose_lawful hu hf hg) g.square j (g.recover hu hf hg)
  refine ⟨Line.fromTrace m, fun i => (congrArg (Ends.insert W i ≫ ·) hm).trans (Ends.insert_atEnds r i), ?_⟩
  intro P x K y hK hy hx
  let C := Line.fromTrace (cylinderMap x)
  obtain ⟨R, rn, rp⟩ := Line.pullback pb K C (Line.ext hK)
  have ends (i) : R.atEnd i = y i ≫ Ends.inj D i ≫ g.embed := by
    apply pb.hom_ext
    · rw [Category.assoc, Category.assoc, hn]
      exact (congrArg (fun J => Line.atEnd J i) rn).trans (hy i)
    · rw [Category.assoc, Category.assoc, g.embed_proj]
      refine (congrArg (fun J => Line.atEnd J i) rp).trans ?_
      change x ≫ Vertical.insert W i = y i ≫ p i ≫ Vertical.insert W i
      rw [← Category.assoc, hx]
  refine ⟨R.post (g.unglue ≫ parameter (Extent.top A)), ?_, ?_⟩
  · intro X I z l
    exact congrArg (fun J : Line P (cylinder W) => (J.val z l).x) rp
  · intro i
    change R.atEnd i ≫ g.unglue ≫ parameter (Extent.top A) = y i ≫ f i
    rw [ends, Category.assoc, Category.assoc, ← Category.assoc g.embed, g.embed_unglue]
    rfl

theorem common_code {D : Bool → Ordinary.{u+1}}
    {p : ∀ i, D i ⟶ W} {b : ∀ i, D i ⟶ codeSpace} {r : Bool → (W ⟶ baseCodes)}
    (s : ∀ i, IsPullback (b i) (p i) decoderMap (r i))
    (q : IsPullback β a decoderMap d)
    {f : ∀ i, D i ⟶ A} (v : ∀ i, VerticalInverse (p i) a (f i)) :
    ∃ L : Line W baseCodes, ∀ i, L.atEnd i = r i := by
  obtain ⟨L, h, _⟩ := common_code_transport s q v
  exact ⟨L, h⟩

theorem code_path_transport (s : IsPullback α t decoderMap c) (q : IsPullback β a decoderMap d)
    (v : VerticalInverse t a e) :
    ∃ L : Line W baseCodes, L.atEnd false = c ∧ L.atEnd true = d ∧
      ∀ (K : Line T codeSpace) (y : T ⟶ A), K.Above decoderMap (L.reindex t) →
        K.atEnd false = α → K.atEnd true = y ≫ β → y ≫ a = t →
        ∃ H : Line T A, H.Above a (Line.const t) ∧ H.atEnd false = e ∧ H.atEnd true = y := by
  let D : Bool → Ordinary.{u+1} := Bool.rec T A
  let p : ∀ i, D i ⟶ W := Bool.rec t a
  let b : ∀ i, D i ⟶ codeSpace := Bool.rec α β
  let f : ∀ i, D i ⟶ A := Bool.rec e (𝟙 A)
  let r : Bool → (W ⟶ baseCodes) := Bool.rec c d
  have j : ∀ i, IsPullback (b i) (p i) decoderMap (r i) := by
    intro i
    cases i
    · exact s
    · exact q
  have k : ∀ i, VerticalInverse (p i) a (f i) := by
    intro i
    cases i
    · exact v
    · exact VerticalInverse.refl a
  obtain ⟨L, h, u⟩ := common_code_transport j q k
  refine ⟨L, h false, h true, ?_⟩
  intro K y hK z o w
  let ys : ∀ i, T ⟶ D i := Bool.rec (𝟙 T) y
  obtain ⟨H, vH, m⟩ := u T t K ys hK
    (by intro i; cases i; exact z.trans (Category.id_comp _).symm; exact o)
    (by intro i; cases i; exact Category.id_comp _; exact w)
  exact ⟨H, vH, (m false).trans (Category.id_comp e), (m true).trans (Category.comp_id y)⟩

theorem code_path (s : IsPullback α t decoderMap c) (q : IsPullback β a decoderMap d)
    (v : VerticalInverse t a e) :
    ∃ L : Line W baseCodes, L.atEnd false = c ∧ L.atEnd true = d := by
  obtain ⟨L, z, o, _⟩ := code_path_transport s q v
  exact ⟨L, z, o⟩

end Mixed.Decoding
end SquareKit.Cubical.SmoothModes
