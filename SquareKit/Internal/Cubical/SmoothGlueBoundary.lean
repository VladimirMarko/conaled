import SquareKit.Internal.Cubical.SmoothGlueDisplay

/-! The glued display restricts to the specified partial display. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite Limits SmoothPresentationSite IndexedTree SectionSpace
universe u
variable {W T A P Q : Ordinary.{u}} {θ : Extent W} {a : A ⟶ W}
    {t : T ⟶ θ.part} {e : T ⟶ A}

namespace Glue
variable (g : Glue θ a t e)

def atFace (g : Glue θ a t e) (s : P ⟶ g.glued) (v : Q ⟶ P)
    (h : ((θ.reindex (s ≫ g.proj)).reindex v).Full) : Q ⟶ T :=
  (θ.reindex (s ≫ g.proj)).into v h ≫ g.get s

theorem atFace_eq (b : P ⟶ A) (s : P ⟶ g.glued) (h : s ≫ g.unglue = b)
    (v : Q ⟶ P) (k : ((θ.reindex (s ≫ g.proj)).reindex v).Full)
    (l : ((θ.reindex (b ≫ a)).reindex v).Full) :
    g.atFace s v k = (θ.reindex (b ≫ a)).into v l ≫
      (g.partialEquiv b (Over.homMk s h)).val := by
  subst b
  rfl

theorem intro_face (b : P ⟶ A) (y : (θ.reindex (b ≫ a)).part ⟶ T)
    (w : y ≫ e = (θ.reindex (b ≫ a)).incl ≫ b) (v : Q ⟶ P) (k l) :
    g.atFace (g.introMap b y w) v k = (θ.reindex (b ≫ a)).into v l ≫ y := by
  rw [g.atFace_eq b _ (g.intro_unglue b y w) v k l]
  exact congrArg (fun z => (θ.reindex (b ≫ a)).into v l ≫ z.val)
    ((g.partialEquiv b).apply_symm_apply ⟨y, w⟩)

theorem ext (s r : P ⟶ g.glued) (h : s ≫ g.unglue = r ≫ g.unglue)
    (k : ∀ (v : (θ.reindex (r ≫ g.proj)).part ⟶ P) (hs hr),
      g.atFace s v hs = g.atFace r v hr) : s = r := by
  let b := r ≫ g.unglue
  let v := (θ.reindex (r ≫ g.proj)).incl
  have l : ((θ.reindex (s ≫ g.proj)).reindex v).Full := by
    have p : s ≫ g.proj = r ≫ g.proj := congrArg (· ≫ a) h
    rw [p]
    intro X I x; exact x.property
  have p := k v l (θ.reindex (r ≫ g.proj)).incl_full
  rw [g.atFace_eq b _ h v l (θ.reindex (r ≫ g.proj)).incl_full] at p
  have q : (Over.homMk s h : Over.mk b ⟶ space (θ.reindex a).incl (𝟙 _) g.faceMap) =
      Over.homMk r rfl := by
    apply (g.partialEquiv b).injective
    apply Subtype.ext
    exact p
  exact congrArg Over.Hom.left q

def embed (g : Glue θ a t e) : T ⟶ g.glued :=
  g.introMap e (θ.reindex (e ≫ a)).incl rfl

theorem embed_unglue : g.embed ≫ g.unglue = e := g.intro_unglue _ _ _

theorem embed_proj : g.embed ≫ g.proj = t ≫ θ.incl :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) g.embed_unglue).trans g.over)

theorem embed_face (v : Q ⟶ T) (h : ((θ.reindex (g.embed ≫ g.proj)).reindex v).Full) :
    g.atFace g.embed v h = v :=
  g.intro_face _ _ _ v h (fun x => g.full (atLabel v x))

theorem atFace_pre (s : P ⟶ g.glued) (v : Q ⟶ P) (h k) :
    g.atFace (v ≫ s) (𝟙 Q) h = g.atFace s v k := by
  unfold atFace
  rw [g.get_pre]
  rfl

theorem face_unglue (s : P ⟶ g.glued) (v : Q ⟶ P) (h) :
    g.atFace s v h ≫ e = v ≫ s ≫ g.unglue := by
  unfold atFace
  rw [Category.assoc, g.get_over, ← Category.assoc]
  rfl

theorem face_embed (s : P ⟶ g.glued) (v : Q ⟶ P) (h) :
    g.atFace s v h ≫ g.embed = v ≫ s := by
  apply g.ext
  · rw [Category.assoc, g.embed_unglue, g.face_unglue, Category.assoc]
  intro z hs hr
  have aux (m : Q ⟶ T) (k : ((θ.reindex ((m ≫ g.embed) ≫ g.proj)).reindex z).Full) :
      g.atFace (m ≫ g.embed) z k = z ≫ m := by
    have l : ((θ.reindex (g.embed ≫ g.proj)).reindex (z ≫ m)).Full := k
    unfold atFace
    rw [g.get_pre]
    exact g.embed_face (z ≫ m) l
  rw [aux _ hs]
  unfold atFace
  rw [g.get_pre]
  rfl

instance mono_embed : Mono g.embed where
  right_cancellation {Z} v w h := by
    have p (m : Z ⟶ T) : ((θ.reindex ((m ≫ g.embed) ≫ g.proj)).reindex (𝟙 Z)).Full :=
      by
        rw [Category.assoc, g.embed_proj]
        intro X I x
        exact (atLabel t (atLabel m x)).property
    have l (m : Z ⟶ T) : g.atFace (m ≫ g.embed) (𝟙 Z) (p m) = m :=
      (g.atFace_pre g.embed m _ (p m)).trans (g.embed_face m _)
    have aux (s r : Z ⟶ g.glued) (k : s = r) (hs hr) :
        g.atFace s (𝟙 Z) hs = g.atFace r (𝟙 Z) hr := by subst r; rfl
    exact (l v).symm.trans ((aux _ _ h _ _).trans (l w))

theorem square : IsPullback g.embed t g.proj θ.incl := by
  have h (s : PullbackCone g.proj θ.incl) :
      ((θ.reindex (s.fst ≫ g.proj)).reindex (𝟙 s.pt)).Full := by
    rw [s.condition]
    intro X I x
    exact (atLabel s.snd x).property
  let lift (s : PullbackCone g.proj θ.incl) := g.atFace s.fst (𝟙 s.pt) (h s)
  have f (s : PullbackCone g.proj θ.incl) : lift s ≫ g.embed = s.fst :=
    (g.face_embed _ _ _).trans (Category.id_comp _)
  refine ⟨⟨g.embed_proj⟩, ⟨PullbackCone.IsLimit.mk _ lift f ?_ ?_⟩⟩
  · intro s
    apply (cancel_mono θ.incl).1
    rw [Category.assoc, ← g.embed_proj, ← Category.assoc, f, s.condition]
  · intro s m hm _
    exact (cancel_mono g.embed).1 (hm.trans (f s).symm)

end Glue
end SquareKit.Cubical.SmoothModes
