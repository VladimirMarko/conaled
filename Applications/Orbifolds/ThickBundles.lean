import SquareKit.SheafGroupoidBundlePresentation
import Applications.Orbifolds.ProbeLimits
import Applications.Orbifolds.ProlongTensor
import SquareKit.SplitSheafDescentQuotient

/-! Local presentations on a thick parameter by covers of the thin base. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Orbifolds.ThickBundles
open CategoryTheory Limits SquareKit SmoothOpenSite SheafGroupoid Bundle ProlongTensor
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
variable {X Y Z : Sh} {G : Operations SmoothOpenSite.topology} [G.Laws]

abbrev expand (f : Y ⟶ X) : thick Y ⟶ thick X :=
  SheafFunction.parameterMap _ (SheafFunction.parameterMap _ f)

def generic (X : Sh) : X ⟶ T (thick X) := evaluateEquiv.symm (𝟙 _)

theorem generic_read (f : Y ⟶ X) : evaluate (f ≫ generic X) = expand f := by
  have e : evaluate (generic X) = 𝟙 _ := evaluateEquiv.apply_symm_apply _
  rw [evaluate_parameter,e,Category.comp_id]

variable (P : Principal G (thick X))

abbrev charts := pullback (ProlongTensor.map (projection P)) (generic X)
abbrev coverMap : charts P ⟶ X := pullback.snd _ _
abbrev representative : charts P ⟶ T (total P) := pullback.fst _ _

instance local_cover : Presheaf.IsLocallySurjective topology (coverMap P).hom := by
  let _ := ProlongTensor.cover (projection P)
  exact SplitSheafDescent.QuotientStability.pullback_isLocallySurjective
    (IsPullback.of_hasPullback _ _)

theorem over : evaluate (representative P) ≫ projection P = expand (coverMap P) := by
  rw [← evaluate_map,← generic_read]
  exact congrArg evaluate pullback.condition

def object : G.Object (thick (charts P)) :=
  ⟨evaluate (representative P) ≫ Bundle.anchor P⟩

def trivialization : regular G (object P) ≅ Bundle.reindex P (expand (coverMap P)) := by
  rw [← over]
  exact (Bundle.restriction (evaluate (representative P))).mapIso (localIso P)

def classify (f : Y ⟶ X) (e : thick Y ⟶ total P)
    (h : e ≫ projection P = expand f) : Y ⟶ charts P :=
  pullback.lift (evaluateEquiv.symm e) f (by
    apply evaluateEquiv.injective
    change evaluate (_ ≫ ProlongTensor.map _) = evaluate _
    rw [evaluate_map,generic_read]
    exact (congrArg (fun k => k ≫ projection P) (evaluateEquiv.apply_symm_apply e)).trans h)

theorem classify_cover (f : Y ⟶ X) (e : thick Y ⟶ total P)
    (h : e ≫ projection P = expand f) : classify P f e h ≫ coverMap P = f :=
  pullback.lift_snd _ _ _

theorem classify_read (f : Y ⟶ X) (e : thick Y ⟶ total P)
    (h : e ≫ projection P = expand f) :
    evaluate (classify P f e h ≫ representative P) = e := by
  rw [classify,representative,pullback.lift_fst]
  exact evaluateEquiv.apply_symm_apply _

theorem classify_unique (f : Y ⟶ X) (e : thick Y ⟶ total P)
    (h : e ≫ projection P = expand f) (u : Y ⟶ charts P) (a : u ≫ coverMap P = f)
    (b : evaluate (u ≫ representative P) = e) : u = classify P f e h := by
  apply pullback.hom_ext
  · apply evaluateEquiv.injective
    exact b.trans (classify_read P f e h).symm
  · exact a.trans (classify_cover P f e h).symm

/-- A choice of regular presentation along an ordinary base change. -/
structure Frame (f : Y ⟶ X) where
  chart : G.Object (thick Y)
  iso : regular G chart ≅ Bundle.reindex P (expand f)

def canonical : Frame P (coverMap P) := ⟨object P,trivialization P⟩

variable {P} {Q R : Principal G (thick X)} {f : Y ⟶ X}

def Frame.restrict (u : Frame P f) (g : Z ⟶ Y) : Frame P (g ≫ f) :=
  ⟨u.chart.restrict G (expand g), (Bundle.restriction (expand g)).mapIso u.iso⟩

def transition (u : Frame P f) (v : Frame Q f) (a : P ⟶ Q) : u.chart ⟶ v.chart :=
  (regularMapEquiv G _ _).symm (u.iso.hom ≫ a.reindex (expand f) ≫ v.iso.inv)

theorem transition_regular (u : Frame P f) (v : Frame Q f) (a : P ⟶ Q) :
    (regularFunctor G).map (transition u v a) = u.iso.hom ≫ a.reindex (expand f) ≫ v.iso.inv :=
  (regularMapEquiv G _ _).apply_symm_apply _

theorem transition_id (u : Frame P f) : transition u u (𝟙 P) = 𝟙 _ := by
  apply (regularMapEquiv G _ _).injective
  change (regularFunctor G).map (transition u u (𝟙 P)) = (regularFunctor G).map (𝟙 u.chart)
  rw [transition_regular,(regularFunctor G).map_id]
  change u.iso.hom ≫ 𝟙 _ ≫ u.iso.inv = _
  rw [Category.id_comp,Iso.hom_inv_id]
  rfl

theorem transition_comp (u : Frame P f) (v : Frame Q f) (w : Frame R f)
    (a : P ⟶ Q) (b : Q ⟶ R) :
    transition u v a ≫ transition v w b = transition u w (a ≫ b) := by
  apply (regularMapEquiv G _ _).injective
  change (regularFunctor G).map (transition u v a ≫ transition v w b) = (regularFunctor G).map (transition u w (a ≫ b))
  rw [Functor.map_comp,transition_regular,transition_regular,transition_regular,
    Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]
  change _ = u.iso.hom ≫ (a.reindex (expand f) ≫ b.reindex (expand f)) ≫ w.iso.inv
  rw [Category.assoc]

theorem transition_restrict (u : Frame P f) (v : Frame Q f) (a : P ⟶ Q) (g : Z ⟶ Y) :
    (G.restriction (expand g)).map (transition u v a) =
      transition (u.restrict g) (v.restrict g) a := by
  apply (regularMapEquiv G _ _).injective
  change (Bundle.restriction (expand g)).map ((regularFunctor G).map (transition u v a)) =
    (regularFunctor G).map (transition (u.restrict g) (v.restrict g) a)
  rw [transition_regular,transition_regular,Functor.map_comp,Functor.map_comp]
  rfl

def label (u : Frame P f) (v : Frame Q f) (a : P ⟶ Q) : Y ⟶ T G.arrows :=
  evaluateEquiv.symm (transition u v a).map

theorem endpoints (u : Frame P f) (v : Frame Q f) (a : P ⟶ Q) :
    label u v a ≫ ProlongTensor.map G.source = evaluateEquiv.symm u.chart.map ∧
    label u v a ≫ ProlongTensor.map G.target = evaluateEquiv.symm v.chart.map := by
  have e : evaluate (label u v a) = (transition u v a).map := evaluateEquiv.apply_symm_apply _
  constructor
  · apply evaluateEquiv.injective
    exact (evaluate_map _ _).trans ((congrArg (fun k => k ≫ G.source) e).trans
      ((transition u v a).source.trans (evaluateEquiv.apply_symm_apply _).symm))
  · apply evaluateEquiv.injective
    exact (evaluate_map _ _).trans ((congrArg (fun k => k ≫ G.target) e).trans
      ((transition u v a).target.trans (evaluateEquiv.apply_symm_apply _).symm))

theorem label_restrict (u : Frame P f) (v : Frame Q f) (a : P ⟶ Q) (g : Z ⟶ Y) :
    g ≫ label u v a = label (u.restrict g) (v.restrict g) a := by
  apply evaluateEquiv.injective
  have e : evaluate (label u v a) = (transition u v a).map := evaluateEquiv.apply_symm_apply _
  change evaluate (g ≫ _) = evaluateEquiv (evaluateEquiv.symm _)
  rw [evaluate_parameter,e,Equiv.apply_symm_apply,← transition_restrict]
  rfl

theorem label_injective (u : Frame P f) (v : Frame Q f) (a b : P ⟶ Q)
    (e : label u v a = label u v b) : a.reindex (expand f) = b.reindex (expand f) := by
  have t : transition u v a = transition u v b :=
    Operations.Arrow.ext G _ _ (evaluateEquiv.symm.injective e)
  have q := congrArg (regularFunctor G).map t
  rw [transition_regular,transition_regular] at q
  exact (cancel_mono v.iso.inv).mp ((cancel_epi u.iso.hom).mp q)


theorem expand_cover (r : Y ⟶ X) [Presheaf.IsLocallySurjective topology r.hom] :
    Presheaf.IsLocallySurjective topology (expand r).hom := by
  have : ProbeLimits.thicken.IsLeftAdjoint := ⟨ProbeLimits.extend,⟨ProbeLimits.adjunction⟩⟩
  apply (Sheaf.isLocallySurjective_iff_epi _).mpr
  change Epi (ProbeLimits.thicken.map (ProbeLimits.thicken.map r))
  infer_instance

theorem label_faithful [Presheaf.IsLocallySurjective topology f.hom]
    (u : Frame P f) (v : Frame Q f) (a b : P ⟶ Q) (e : label u v a = label u v b) :
    a = b := by
  have := expand_cover f
  have := SplitSheafDescent.QuotientStability.pullback_isLocallySurjective
    (reindex_isPullback P (expand f)).flip
  apply Bundle.Map.ext
  apply SplitSheaf.totalMap_injective
  apply (cancel_epi (reindexTotalMap P (expand f))).mp
  exact congrArg (fun k => Bundle.Map.totalMap k ≫ reindexTotalMap Q (expand f))
    (label_injective u v a b e)

section Universal
open Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

def thickening : Sh ⥤ Sh := ProbeLimits.thicken ⋙ ProbeLimits.thicken

variable (G)
abbrev objects := (thickening.op ⋙ G.functor).toPseudofunctor'
abbrev bundles := (thickening.op ⋙ Bundle.functor G).toPseudofunctor'

set_option maxHeartbeats 600000 in
/-- The regular unit at the enlarged parameter. -/
def regularUnit : objects G ⟶ bundles G where
  app U := (regularFunctor G (X := thickening.obj U.as.unop)).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality := by
    intro A B f g h
    obtain rfl := LocallyDiscrete.eq_of_hom h
    have hh : h = 𝟙 f := Subsingleton.elim _ _
    subst h
    simp only [PrelaxFunctor.map₂_id]
    apply Cat.Hom₂.ext
    ext m
    simp
  naturality_id U := (Bundle.unit G).naturality_id (.mk (thickening.op.obj U.as))
  naturality_comp f g := (Bundle.unit G).naturality_comp
    (thickening.op.map f.as).toLoc (thickening.op.map g.as).toLoc

local notation "J" => SheafCover.topology (J := SmoothOpenSite.topology)

theorem generates : StackLocalGeneration.LocallyGenerating J (regularUnit G) := by
  intro A V
  refine ⟨charts (X := A) (G := G) V,coverMap V,?_,object V,⟨trivialization V⟩⟩
  exact ⟨charts V,coverMap V,local_cover V,Sieve.ofArrows_mk _ _ ()⟩

/-- All transformations and modifications into any stack are determined
by their restrictions to regular bundles over thick parameters. -/
def universal (S : Pseudofunctor (LocallyDiscrete Shᵒᵖ) Cat.{0,1}) [S.IsStack J] :
    (bundles G ⟶ S) ≌ (objects G ⟶ S) :=
  StackificationUniversal.universalEquivalence (η := regularUnit G) (fun _ => regularFullyFaithful G)
    (generates G) S

end Universal
end Orbifolds.ThickBundles
