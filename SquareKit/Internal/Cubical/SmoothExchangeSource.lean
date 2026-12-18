import SquareKit.Internal.Cubical.SmoothSectionCurry
import SquareKit.Internal.Cubical.SmoothFlatSource
import SquareKit.Internal.Cubical.SmoothCrispSubstitution

/-! Read the uniform exchange at three successive crisp arguments. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Pair
open CategoryTheory Limits IndexedTree Points StageFilling SectionSpace Mixed Decoding
universe u v
variable {A W : Ordinary.{u}} (p : A ⟶ W)

abbrev family := EquivalenceSpace.display (source (display p) (ends p)) (target (display p) (ends p))
abbrev codes (W : Ordinary.{u}) := raw.map (toUnit W)
abbrev lastArg := delta (endpoint p false)
abbrev curried := telescope (codes W) (raw.map p) (lastArg p) (family p)
abbrev bundled := productMap (toUnit (δ (context p))) (family p)

def unpack : Sections (bundled p) ≃ Sections (curried p) :=
  (currySection _ (family p)).symm.trans (curryThree _ _ _ _)

def readCurried (s : Sections (curried p)) {X : Ordinary.{u}} (x : X ⟶ δ (context p)) :=
  applyThree (codes W) (raw.map p) (lastArg p) (family p) s x

theorem read_unpack (s : Sections (bundled p)) {X : Ordinary.{u}} (x : X ⟶ δ (context p)) :
    readCurried p (unpack p s) x = applySection (toUnit _) (family p) s x := by
  obtain ⟨z, rfl⟩ := (currySection (toUnit (δ (context p))) (family p)).surjective s
  let t := currySection (toUnit (δ (context p))) (family p)
  let g := curryThree (codes W) (raw.map p) (lastArg p) (family p)
  have k := congrArg (fun y => readCurried p (g y) x) (t.symm_apply_apply z)
  exact k.trans ((apply_three (codes W) (raw.map p) (lastArg p) (family p) z x).trans
    (apply_curry (toUnit _) (family p) z x).symm)

def telescopeOps {B C M : Ordinary.{u}} {a : A ⟶ W} {b : B ⟶ A} {c : C ⟶ B}
    {r : M ⟶ C} {F : Composition a} {G : Composition b} {H : Composition c}
    (hF : F.Lawful) (hG : G.Lawful) (hH : H.Lawful) (R : LocalOperations r) :
    LocalOperations (telescope a b c r) :=
  ((R.product (𝟙 _) hH).product (𝟙 _) hG).product (𝟙 _) hF

def productOps {F : Composition p} (hF : F.Lawful)
    {G : Composition (toUnit W)} (hG : G.Lawful)
    (R : LocalOperations (family p)) : LocalOperations (curried p) :=
  telescopeOps (a := codes W) (b := raw.map p) (c := lastArg p) (r := family p)
    (stagesAt hG).compose_lawful (stagesAt hF).compose_lawful
    (Composition.pull_lawful (stagesAt hF).compose_lawful (index_square p)) R

def curriedOps := productOps localMap.{u} local_lawful localUniverse.lawful proofFamily

def curriedCode := classifySuccessor curriedOps.{u}

/-- The two endpoint binders stay at the fiber level, before quantifying over codes. -/
theorem endpoints_small (hp : SmallFibers.{u,v} p) :
    SmallFibers.{u,v} (productMap (raw.map p) (productMap (lastArg p) (family p))) := by
  have hr : SmallFibers.{u,v} (raw.map p) := fun {_ I} w => hp (X := here) (I := I) w
  have k : SmallFibers.{u,v} (lastArg p) := SmallFibers.pull hr (index_square p)
  have b : SmallFibers.{u,v} (family p) := exchange_bound (SmallFibers.pull hp (square p)) (ends p)
  intro X I w
  exact SectionSpace.small_fibers (𝟙 _) hr (SectionSpace.small_fibers (𝟙 _) k b) w

variable {p} {B : Ordinary.{u}} {L : Presheaf.Context.{u}}
    {q : B ⟶ δ L} {m : B ⟶ A} {n : δ L ⟶ W} {b : Bool → (δ L ⟶ B)}
    (h : IsPullback m q p n) (hb : ∀ j, b j ≫ q = 𝟙 _)

theorem arguments_eq :
    delta (classify p h hb) ≫ lastArg p = raw.map (b false ≫ m) ∧
    delta (classify p h hb) ≫ delta (endpoint p true) = raw.map (b true ≫ m) ∧
    delta (classify p h hb) ≫ lastArg p ≫ raw.map p = raw.map n :=
  ⟨congrArg delta (classify_end p h hb false), congrArg delta (classify_end p h hb true),
    congrArg delta (classify_base p h hb)⟩

variable (r : Rule p) (z : Sections (family p))

def instanceAt := (apply_rule h hb r).choose

theorem restricts : r.inverse.Restricts (instanceAt h hb r).inverse (left h hb) (right h hb) :=
  (apply_rule h hb r).choose_spec

def curryRule := curryThree (codes W) (raw.map p) (lastArg p) (family p) z

theorem evaluates :
    readCurried p (curryRule z) (delta (classify p h hb)) =
      delta (classify p h hb) ≫ z.val :=
  apply_three (codes W) (raw.map p) (lastArg p) (family p) z _

abbrev Gives (r : Rule p) (z : Sections (family p)) :=
  EquivalenceSpace.Represents (source (display p) (ends p)) (target (display p) (ends p))
    (𝟙 _) z.val (source (display p) (ends p)) (target (display p) (ends p))
    r.forward (𝟙 _) (𝟙 _)

theorem represents (hz : Gives r z) :
    EquivalenceSpace.Represents (source (display p) (ends p)) (target (display p) (ends p))
      (delta (classify p h hb)) (readCurried p (curryRule z) (delta (classify p h hb)))
      (source q b) (target q b) (instanceAt h hb r).forward (left h hb) (right h hb) := by
  rw [evaluates]
  exact hz.pre (source_square (lift_square p h hb) (lift_end p h hb) hb (over p))
    (target_square (lift_square p h hb) (lift_end p h hb) hb (over p))
    (instanceAt h hb r).inverse.over (restricts h hb r).forward

variable {C : Ordinary.{u}} {H : Presheaf.Context.{u}}
    {v : C ⟶ δ H} {f : C ⟶ B} {τ : H ⟶ L} {c : Bool → (δ H ⟶ C)}
    (l : IsPullback f v q (delta τ)) (hc : ∀ j, c j ≫ v = 𝟙 _)
    (d : ∀ j, c j ≫ f = delta τ ≫ b j)

theorem instance_pre :
    (instanceAt h hb r).inverse.Restricts (instanceAt (l.paste_horiz h) hc r).inverse
      (onSource l d hc hb) (onTarget l d) :=
  substitute h hb l hc d (restricts h hb r) (restricts (l.paste_horiz h) hc r)

include d in
theorem evaluates_pre :
    readCurried p (curryRule z) (delta (classify p (l.paste_horiz h) hc)) =
      delta τ ≫ readCurried p (curryRule z) (delta (classify p h hb)) := by
  refine (evaluates (l.paste_horiz h) hc z).trans ?_
  exact (congrArg (fun y => delta y ≫ z.val) (classify_pre h hb l hc d)).trans
    (congrArg (delta τ ≫ ·) (evaluates h hb z).symm)

end SquareKit.Cubical.SmoothModes.Flat.Pair

namespace SquareKit.Cubical.SmoothModes.Flat.Source
open CategoryTheory Limits IndexedTree Presheaf Points StageFilling
universe u v
variable {Γ Δ : Variables.{v}} {A B X : Ordinary.{u}} {K L : Context.{u}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {σ : L ⟶ K} {ρ : X ⟶ δ L}
    {m : B ⟶ A} (e : IsPullback m q p (delta σ))
    (P : LocalOperations p) (γ : Env Γ p σ ρ) (x : Bool → Expr Γ .crisp .atom)

def endpoints (j : Bool) : δ L ⟶ B :=
  e.lift ((x j).eval P γ).val (𝟙 _) (((x j).eval P γ).property.trans (Category.id_comp _).symm)

theorem endpoint_value (j) : endpoints e P γ x j ≫ m = ((x j).eval P γ).val :=
  e.lift_fst _ _ _

theorem endpoint_over (j) : endpoints e P γ x j ≫ q = 𝟙 _ :=
  e.lift_snd _ _ _

theorem endpoint_subst (s : Sub Γ Δ) (η : Env Δ p σ ρ) :
    endpoints e P η (fun j => (x j).subst s) =
      endpoints e P (fun y => (s y).eval P η) x := by
  funext j
  apply e.hom_ext
  · rw [endpoint_value, endpoint_value, Expr.eval_subst]
  · rw [endpoint_over, endpoint_over]

variable {C Y : Ordinary.{u}} {H : Context.{u}} {π : Y ⟶ δ H}
    {v : C ⟶ δ H} {f : C ⟶ B} {τ : H ⟶ L}
    (l : IsPullback f v q (delta τ)) (g : Y ⟶ X) (k : g ≫ ρ = π ≫ delta τ)

theorem endpoints_pre (j) :
    endpoints (composite l e) P (pre γ τ g k) x j ≫ f =
      delta τ ≫ endpoints e P γ x j := by
  apply e.hom_ext
  · erw [Category.assoc, endpoint_value, Category.assoc, endpoint_value, Expr.eval_pre]
    rfl
  · erw [Category.assoc, l.w, ← Category.assoc, endpoint_over, Category.id_comp,
      Category.assoc, endpoint_over, Category.comp_id]

variable {T U : Ordinary.{u}} {a : T ⟶ U} {w : A ⟶ T} {i : δ K ⟶ U}
    (code : IsPullback w p a i) (rule : Pair.Rule a) (z : SectionSpace.Sections (Pair.family a))

def exchangeAt := Pair.instanceAt (e.paste_horiz code) (endpoint_over e P γ x) rule
def readAt := Pair.readCurried a (Pair.curryRule z)
  (delta (Pair.classify a (e.paste_horiz code) (endpoint_over e P γ x)))

private theorem change_terms {b c : Bool → (δ L ⟶ B)}
    (hb : ∀ j, b j ≫ q = 𝟙 _) (hc : ∀ j, c j ≫ q = 𝟙 _) (h : b = c) :
    let u := e.paste_horiz code
    HEq (Pair.instanceAt u hb rule) (Pair.instanceAt u hc rule) ∧
    Pair.readCurried a (Pair.curryRule z) (delta (Pair.classify a u hb)) =
      Pair.readCurried a (Pair.curryRule z) (delta (Pair.classify a u hc)) := by
  subst c
  exact ⟨HEq.rfl, rfl⟩

/-- Endpoint substitution changes the indices of the vertical exchange.
After identifying the endpoints the entire exchange agrees. -/
theorem exchange_subst (s : Sub Γ Δ) (η : Env Δ p σ ρ) :
    let y := fun j => (x j).subst s
    let ξ : Env Γ p σ ρ := fun u => (s u).eval P η
    HEq (exchangeAt e P η y code rule) (exchangeAt e P ξ x code rule) ∧
      readAt e P η y code z = readAt e P ξ x code z :=
  change_terms e code rule z (endpoint_over _ _ _ _) (endpoint_over _ _ _ _)
    (endpoint_subst e P x s η)

theorem interpreted (hz : Pair.Gives rule z) :
    let h := e.paste_horiz code
    let b := endpoints e P γ x
    let hb := endpoint_over e P γ x
    let y := exchangeAt e P γ x code rule
    let s := Pair.left h hb
    let t := Pair.right h hb
    rule.inverse.Restricts y.inverse s t ∧
    EquivalenceSpace.Represents (source (Pair.display a) (Pair.ends a))
      (target (Pair.display a) (Pair.ends a)) (delta (Pair.classify a h hb))
      (readAt e P γ x code z) (source q b) (target q b) y.forward s t :=
  ⟨Pair.restricts _ _ _, Pair.represents _ _ _ _ hz⟩

theorem exchange_pre :
    let b := endpoint_over e P γ x
    let c := endpoint_over (composite l e) P (pre γ τ g k) x
    let d := endpoints_pre e P γ x l g k
    (exchangeAt e P γ x code rule).inverse.Restricts
      (exchangeAt (composite l e) P (pre γ τ g k) x code rule).inverse
      (onSource l d c b) (onTarget l d) ∧
    readAt (composite l e) P (pre γ τ g k) x code z = delta τ ≫ readAt e P γ x code z := by
  intro b c d
  exact ⟨Pair.instance_pre (e.paste_horiz code) b rule l c d,
    Pair.evaluates_pre (e.paste_horiz code) b z l c d⟩

end SquareKit.Cubical.SmoothModes.Flat.Source

namespace SquareKit.Cubical.SmoothModes.Flat.Pair
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf SectionSpace
universe u
variable {A W B C D : Ordinary.{u}} {p : A ⟶ W} {L H J : Context.{u}}
    {q : B ⟶ δ L} {m : B ⟶ A} {n : δ L ⟶ W} {b : Bool → (δ L ⟶ B)}
    {v : C ⟶ δ H} {f : C ⟶ B} {τ : H ⟶ L} {c : Bool → (δ H ⟶ C)}
    {w : D ⟶ δ J} {g : D ⟶ C} {σ : J ⟶ H} {a : Bool → (δ J ⟶ D)}
    (h : IsPullback m q p n) (hb : ∀ j, b j ≫ q = 𝟙 _)
    (l : IsPullback f v q (delta τ)) (hc : ∀ j, c j ≫ v = 𝟙 _)
    (d : ∀ j, c j ≫ f = delta τ ≫ b j)
    (k : IsPullback g w v (delta σ)) (ha : ∀ j, a j ≫ w = 𝟙 _)
    (e : ∀ j, a j ≫ g = delta σ ≫ c j)

include hc in
/-- The iterated restriction compares with the actual composite on path
displays. The term equality also retains the contractibility proof. -/
theorem twice (r : Rule p) (z : Sections (family p)) :
    let t := k.paste_horiz (l.paste_horiz h)
    (instanceAt h hb r).inverse.Restricts (instanceAt t ha r).inverse
      (onSource (composite k l) (Flat.endpoints e d) ha hb)
      (onTarget (composite k l) (Flat.endpoints e d)) ∧
    readCurried p (curryRule z) (delta (classify p t ha)) =
      delta (σ ≫ τ) ≫ readCurried p (curryRule z) (delta (classify p h hb)) := by
  intro t
  refine ⟨Exchange.paste k e l d ha hc hb (instance_pre (l.paste_horiz h) hc r k ha e)
    (instance_pre h hb r l hc d), ?_⟩
  exact (evaluates_pre (l.paste_horiz h) hc z k ha e).trans
    (congrArg (delta σ ≫ ·) (evaluates_pre h hb z l hc d))

end SquareKit.Cubical.SmoothModes.Flat.Pair
