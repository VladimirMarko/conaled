import SquareKit.Internal.Cubical.SmoothRaiseDensity
import SquareKit.Internal.Cubical.SmoothPullbackPatch

/-! Glue classifying squares known on all small probes. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree StageBox SmoothModes.Composition
universe u v
variable {A B W V : Ordinary.{max u v}} {P Q : Ordinary.{u}}
    {p : A ⟶ W} {q : B ⟶ V}

structure ProbeSquares (p : A ⟶ W) (q : B ⟶ V) where
  code : OnProbes.{u, v} W V
  total : ∀ {P : Ordinary.{u}}, (raise.{u, v}.obj P ⟶ W) → Ordinary.{u}
  proj : ∀ {P : Ordinary.{u}} (s : raise.{u, v}.obj P ⟶ W), total s ⟶ P
  left : ∀ {P : Ordinary.{u}} (s : raise.{u, v}.obj P ⟶ W), raise.obj (total s) ⟶ A
  right : ∀ {P : Ordinary.{u}} (s : raise.{u, v}.obj P ⟶ W), raise.obj (total s) ⟶ B
  input : ∀ {P : Ordinary.{u}} (s : raise.{u, v}.obj P ⟶ W),
    IsPullback (left s) (raise.map (proj s)) p s
  output : ∀ {P : Ordinary.{u}} (s : raise.{u, v}.obj P ⟶ W),
    IsPullback (right s) (raise.map (proj s)) q (code.app s)
  restrict : ∀ {P Q : Ordinary.{u}} (s : raise.{u, v}.obj P ⟶ W) (t : Q ⟶ P),
    ∃ m : raise.obj (total (raise.map t ≫ s)) ⟶ raise.obj (total s),
      m ≫ left s = left (raise.map t ≫ s) ∧ m ≫ right s = right (raise.map t ≫ s) ∧
        m ≫ raise.map (proj s) = raise.map (proj (raise.map t ≫ s)) ≫ raise.map t

namespace ProbeSquares
variable (d : ProbeSquares.{u, v} p q)
def sectionAt (x : raise.{u, v}.obj P ⟶ A) :=
  (d.input (x ≫ p)).lift x (𝟙 _) (Category.id_comp _).symm

theorem first (x : raise.{u, v}.obj P ⟶ A) : d.sectionAt x ≫ d.left (x ≫ p) = x :=
  IsPullback.lift_fst _ _ _ _
theorem second (x : raise.{u, v}.obj P ⟶ A) :
    d.sectionAt x ≫ raise.map (d.proj (x ≫ p)) = 𝟙 _ := IsPullback.lift_snd _ _ _ _

def name (x : raise.{u, v}.obj P ⟶ A) := d.sectionAt x ≫ d.right (x ≫ p)

theorem name_eq {s : raise.{u, v}.obj P ⟶ W} (x : raise.{u, v}.obj P ⟶ A)
    (h : x ≫ p = s) (m : raise.obj P ⟶ raise.obj (d.total s))
    (l : m ≫ d.left s = x) (k : m ≫ raise.map (d.proj s) = 𝟙 _) : d.name x = m ≫ d.right s := by
  subst s
  exact congrArg (· ≫ _) ((d.input _).hom_ext ((d.first x).trans l.symm) ((d.second x).trans k.symm))

def labels : OnProbes.{u, v} A B where
  app := d.name
  pre s t := by
    obtain ⟨m, l, r, k⟩ := d.restrict (s ≫ p) t
    let a := (d.input (raise.map t ≫ s ≫ p)).lift (raise.map t ≫ s) (𝟙 _)
      ((Category.assoc _ _ _).trans (Category.id_comp _).symm)
    have h : a ≫ d.left _ = raise.map t ≫ s := IsPullback.lift_fst _ _ _ _
    have w : a ≫ raise.map (d.proj _) = 𝟙 _ := IsPullback.lift_snd _ _ _ _
    have z : a ≫ m = raise.map t ≫ d.sectionAt s := by
      apply (d.input (s ≫ p)).hom_ext
      · rw [Category.assoc, l, h, Category.assoc, first]
      · rw [Category.assoc, k, ← Category.assoc, w, Category.id_comp,
          Category.assoc, second, Category.comp_id]
    rw [d.name_eq _ (Category.assoc _ _ _) a h w, ← r, ← Category.assoc, z, Category.assoc]
    rfl

theorem read (s : raise.{u, v}.obj P ⟶ W) : d.left s ≫ d.labels.assemble = d.right s := by
  obtain ⟨m, l, r, k⟩ := d.restrict s (d.proj s)
  let a := (d.input (raise.map (d.proj s) ≫ s)).lift (d.left s) (𝟙 _)
    ((d.input s).w.trans (Category.id_comp _).symm)
  have h : a ≫ d.left _ = d.left s := IsPullback.lift_fst _ _ _ _
  have w : a ≫ raise.map (d.proj _) = 𝟙 _ := IsPullback.lift_snd _ _ _ _
  have z : a ≫ m = 𝟙 _ := by
    apply (d.input s).hom_ext
    · rw [Category.assoc, l, h, Category.id_comp]
    · rw [Category.assoc, k, ← Category.assoc, w]
  rw [OnProbes.read]
  change d.name _ = _
  rw [d.name_eq _ (d.input s).w a h w, ← r, ← Category.assoc, z, Category.id_comp]

theorem comm : d.labels.assemble ≫ q = p ≫ d.code.assemble := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  let s := probeMap.{u, v} (X := X) (I := I) x
  have t : s ≫ d.labels.assemble ≫ q = s ≫ p ≫ d.code.assemble := by
    rw [← Category.assoc, OnProbes.read, ← Category.assoc s p, OnProbes.read]
    change d.name s ≫ q = _
    rw [name, Category.assoc, (d.output _).w, ← Category.assoc, second, Category.id_comp]
  have h := congrArg (fun f : raise.{u, v}.obj (probe X I) ⟶ V => atLabel f (X := X) (I := I) ⟨origin X I⟩) t
  change atLabel (d.labels.assemble ≫ q) (atLabel s _) = atLabel (p ≫ d.code.assemble) (atLabel s _) at h
  rw [show atLabel s (X := X) (I := I) ⟨origin X I⟩ = x from probeMap_origin x] at h
  exact h

theorem square : IsPullback d.labels.assemble p q d.code.assemble := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply IsPullback.of_forall_isPullback_app
  intro I
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun f : A ⟶ V => atLabel f (X := X) (I := I)) d.comm, ?_, ?_⟩
  · intro x y h
    let s := probeMap.{u, v} (atLabel p (X := X) (I := I) x)
    let z : Value (raise.{u, v}.obj (probe X I)) X I := ⟨origin X I⟩
    have a : atLabel p x = atLabel s z := (probeMap_origin _).symm
    have b : atLabel p y = atLabel s z := h.2.symm.trans a
    let c := Patching.pair (d.input s) x z a
    let e := Patching.pair (d.input s) y z b
    have l : atLabel (d.left s) c = x := Patching.pair_left _ _ _ _
    have r : atLabel (d.left s) e = y := Patching.pair_left _ _ _ _
    have eq : c = e := by
      apply Types.ext_of_isPullback (((d.output s).app X).app I)
      · change atLabel (d.right s) c = atLabel (d.right s) e
        rw [← d.read]
        exact (congrArg (atLabel d.labels.assemble) l).trans
          (h.1.trans (congrArg (atLabel d.labels.assemble) r).symm)
      · exact (Patching.pair_right _ _ _ a).trans (Patching.pair_right _ _ _ b).symm
    exact l.symm.trans ((congrArg (atLabel (d.left s)) eq).trans r)
  · intro y w h
    let s := probeMap.{u, v} (X := X) (I := I) w
    let z : Value (raise.{u, v}.obj (probe X I)) X I := ⟨origin X I⟩
    have a : atLabel s z = w := probeMap_origin _
    have b : atLabel q y = atLabel (d.code.app s) z := by
      rw [← OnProbes.read]
      exact h.trans (congrArg (atLabel d.code.assemble) a.symm)
    let x := Patching.pair (d.output s) y z b
    refine ⟨atLabel (d.left s) x, ?_, ?_⟩
    · change atLabel (d.left s ≫ d.labels.assemble) x = y
      rw [d.read]
      exact Patching.pair_left _ _ _ _
    · change atLabel (d.left s ≫ p) x = w
      rw [(d.input s).w]
      exact (congrArg (atLabel s) (Patching.pair_right _ _ _ b)).trans a
end ProbeSquares
end SquareKit.Cubical.SmoothModes
