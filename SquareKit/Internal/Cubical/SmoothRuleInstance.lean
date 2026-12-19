import SquareKit.Internal.Cubical.SmoothDiagonalRule
import SquareKit.Internal.Cubical.SmoothBasedComparison

/-! Apply one uniform rule to classified families. Recover the chosen value
and the whole computation through the classifying square. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf
universe u
variable {A X : Context.{u}} {x : A ⟶ X} {U M D T : Ordinary.{u}}
    {P : δ X ⟶ D} {d : M ⟶ U} {z : δ A ⟶ T}
    {f : T ⟶ M} {g : D ⟶ U} {q : T ⟶ D} (h : IsPullback f q d g)
    (e : z ≫ q = delta x ≫ P) (S : Solution x (P ≫ g) d (z ≫ f))

include h e in
theorem Solution.pull :
    ∃ J : Solution x P q z, J.value ≫ f = S.value ∧ J.beta.post f = S.beta := by
  let j := h.lift S.value P S.over
  have a : j ≫ f = S.value := h.lift_fst _ _ _
  have b : j ≫ q = P := h.lift_snd _ _ _
  have v : S.beta.Above d (Line.const ((delta x ≫ P) ≫ g)) := by
    rw [Category.assoc]
    exact S.vertical
  obtain ⟨L, u, w⟩ := Line.pullback h S.beta (Line.const (delta x ≫ P)) (Line.ext v)
  have i (k) : L.atEnd k ≫ f = S.beta.atEnd k := congrArg (fun R => Line.atEnd R k) u
  have r (k) : L.atEnd k ≫ q = delta x ≫ P := congrArg (fun R => Line.atEnd R k) w
  refine ⟨⟨j, b, L, fun t k => congrArg (fun R => Line.val R t k) w, h.hom_ext ?_ ?_,
    h.hom_ext ((i true).trans S.finish) ((r true).trans e.symm)⟩, a, u⟩
  · rw [i, S.start, Category.assoc, a]
  · rw [r, Category.assoc, b]

variable {K B Y L : Context.{u}} {π : B ⟶ K} {r : Y ⟶ B} {y : B ⟶ Y}
    {a : A ⟶ L} {b : X ⟶ A} {l : L ⟶ K} {m : A ⟶ B} {n : X ⟶ Y}
    {hy : y ≫ r = 𝟙 _} (R : Rule π r y hy d)

structure Instance (R : Rule π r y hy d) (a : A ⟶ L) (b : X ⟶ A) (x : A ⟶ X)
    (l : L ⟶ K) (m : A ⟶ B) (n : X ⟶ Y) (f : T ⟶ M) (g : D ⟶ U)
    (P : δ X ⟶ D) (q : T ⟶ D) (z : δ A ⟶ T) extends Solution x P q z where
  parameter : L ⟶ _
  firstMap : A ⟶ _
  pathMap : X ⟶ _
  base : parameter ≫ branches π r y hy U d ≫ motives π r U = l
  firstSquare : IsPullback firstMap a (last π r y hy U d) parameter
  first_eq : firstMap ≫ toFirst π r y hy U d ≫ forget π r U = m
  pathSquare : IsPullback pathMap b (finalRest π r y hy U d) firstMap
  path_eq : pathMap ≫ finalPath π r y hy U d ≫ path π r U = n
  diagonal : x ≫ pathMap = firstMap ≫ finalPoint π r y hy U d
  motive_eq : delta pathMap ≫ family π r y hy U d = P ≫ g
  datum_eq : delta firstMap ≫ datum π r y hy U d = z ≫ f
  value_eq : value ≫ f = delta pathMap ≫ R.value
  beta_eq : beta.post f = R.beta.reindex (delta firstMap)

include h e in
theorem instantiate (u : Application R a b x m l n (P ≫ g) (z ≫ f)) :
    Nonempty (Instance R a b x l m n f g P q z) := by
  obtain ⟨σ, j, k, S, o, i, p, w, c, v, A, B, C, D⟩ := u
  obtain ⟨J, t, r⟩ := Solution.pull h e S
  exact ⟨⟨J, σ, j, k, o, i, p, w, c, v, A, B, t.trans C, r.trans D⟩⟩

end SquareKit.Cubical.SmoothModes.Crisp.Diagonal

namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Mixed Decoding Diagonal
universe u

/-- Keep the type substitution fixed while varying the motive. -/
structure AtType {A X L : Context.{u+1}} (a : A ⟶ L) (b : X ⟶ A) (x : A ⟶ X) where
  K : Context.{u+1}
  B : Context.{u+1}
  Y : Context.{u+1}
  π : B ⟶ K
  r : Y ⟶ B
  y : B ⟶ Y
  point : y ≫ r = 𝟙 _
  rule : Rule π r y point localMap.{u}
  l : L ⟶ K
  m : A ⟶ B
  n : X ⟶ Y
  first : IsPullback m a π l
  rest : IsPullback n b r m
  diagonal : x ≫ b = 𝟙 _
  natural : x ≫ n = m ≫ y

namespace AtType
variable {A X L : Context.{u+1}} {a : A ⟶ L} {b : X ⟶ A} {x : A ⟶ X}
    (E : AtType a b x) {T D : Ordinary.{u+1}} {q : T ⟶ D} {P : δ X ⟶ D} {z : δ A ⟶ T}
    (Q : LocalOperations q) (s : SmallFibers.{u+1,u} q) (e : z ≫ q = delta x ≫ P)

abbrev Result (E : AtType a b x) (Q : LocalOperations q) (s : SmallFibers.{u+1,u} q)
    (P : δ X ⟶ D) (z : δ A ⟶ T) :=
  Instance E.rule a b x E.l E.m E.n (classifyLocal s Q).map (classifyLocal s Q).code P q z

include e in
theorem run : Nonempty (E.Result Q s P z) := by
  let c := classifyLocal s Q
  have w : (z ≫ c.map) ≫ localMap = delta x ≫ P ≫ c.code := by
    rw [Category.assoc, c.square.w, ← Category.assoc, e, Category.assoc]
  exact instantiate c.square e E.rule
    (Diagonal.specialize E.point E.first E.rest E.diagonal E.natural w E.rule)

include E in
theorem based : BasedInduction (delta x) := by
  intro M d Q s z e
  obtain ⟨R⟩ := E.run Q s (P := 𝟙 _) (e.trans (Category.comp_id _).symm)
  refine ⟨R.value, R.over, R.beta, ?_, R.start, R.finish⟩
  have u : R.beta.Above d (Line.const (delta x ≫ 𝟙 _)) := R.vertical
  rw [Category.comp_id] at u
  exact @u

end AtType
end SquareKit.Cubical.SmoothModes.Crisp

namespace SquareKit.Cubical.SmoothModes.Crisp.AtType
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Mixed Decoding Diagonal
universe u
variable {A X L B Y K : Context.{u+1}} {a : A ⟶ L} {b : X ⟶ A} {x : A ⟶ X}
    {p : B ⟶ K} {r : Y ⟶ B} {y : B ⟶ Y} (hy : y ≫ r = 𝟙 _)
    {i : A ⟶ B} {j : X ⟶ Y} {s : L ⟶ K}
    (h : IsPullback i a p s) (k : IsPullback j b r i)
    (hx : x ≫ b = 𝟙 _) (e : x ≫ j = i ≫ y)

def generic (R : Rule p r y hy localMap.{u}) : AtType p r y :=
  ⟨_, _, _, p, r, y, hy, R, 𝟙 _, 𝟙 _, 𝟙 _, IsPullback.of_horiz_isIso ⟨by simp⟩,
    IsPullback.of_horiz_isIso ⟨by simp⟩, hy, by simp⟩

variable (E : AtType p r y)

def pre (h : IsPullback i a p s) (k : IsPullback j b r i)
    (hx : x ≫ b = 𝟙 _) (e : x ≫ j = i ≫ y) : AtType a b x :=
  ⟨_, _, _, E.π, E.r, E.y, E.point, E.rule, s ≫ E.l, i ≫ E.m, j ≫ E.n,
    h.paste_horiz E.first, k.paste_horiz E.rest, hx, by
      rw [← Category.assoc, e, Category.assoc, E.natural, Category.assoc]⟩

section
variable {V Z W : Context.{u+1}} {T D U C : Ordinary.{u+1}} {q : T ⟶ D}
    {d : C ⟶ U} {f : T ⟶ C} {g : D ⟶ U} {P : δ Y ⟶ D} {z : δ B ⟶ T}
    {π : Z ⟶ V} {ρ : W ⟶ Z} {w : Z ⟶ W} {hw : w ≫ ρ = 𝟙 _}
    {l : K ⟶ V} {m : B ⟶ Z} {n : Y ⟶ W} {R : Rule π ρ w hw d}
    (S : Instance R p r y l m n f g P q z)

def restrict (h : IsPullback i a p s) (k : IsPullback j b r i)
    (e : x ≫ j = i ≫ y) :
    Instance R a b x (s ≫ l) (i ≫ m) (j ≫ n) f g (delta j ≫ P) q (delta i ≫ z) where
  toSolution := S.toSolution.pre e
  parameter := s ≫ S.parameter
  firstMap := i ≫ S.firstMap
  pathMap := j ≫ S.pathMap
  base := (Category.assoc _ _ _).trans (congrArg (s ≫ ·) S.base)
  firstSquare := h.paste_horiz S.firstSquare
  first_eq := (Category.assoc _ _ _).trans (congrArg (i ≫ ·) S.first_eq)
  pathSquare := k.paste_horiz S.pathSquare
  path_eq := (Category.assoc _ _ _).trans (congrArg (j ≫ ·) S.path_eq)
  diagonal := by rw [← Category.assoc, e, Category.assoc, S.diagonal, Category.assoc]
  motive_eq := congrArg (delta j ≫ ·) S.motive_eq
  datum_eq := congrArg (delta i ≫ ·) S.datum_eq
  value_eq := congrArg (delta j ≫ ·) S.value_eq
  beta_eq := congrArg (fun L => Line.reindex L (delta i)) S.beta_eq

def Changes (s : L ⟶ K) (i : A ⟶ B) (j : X ⟶ Y)
    (B : Instance R a b x (s ≫ l) (i ≫ m) (j ≫ n) f g (delta j ≫ P) q (delta i ≫ z)) : Prop :=
  B.parameter = s ≫ S.parameter ∧ B.value = delta j ≫ S.value ∧ B.beta = S.beta.reindex (delta i)

theorem changes : Changes S s i j (restrict S h k e) := ⟨rfl, rfl, rfl⟩
variable {A' X' L' : Context.{u+1}} {a' : A' ⟶ L'} {b' : X' ⟶ A'} {x' : A' ⟶ X'}
    {i' : A' ⟶ A} {j' : X' ⟶ X} {s' : L' ⟶ L}
    (h' : IsPullback i' a' a s') (k' : IsPullback j' b' b i') (e' : x' ≫ j' = i' ≫ x)

include e e' in
theorem restrict_paste :
    restrict (restrict S h k e) h' k' e' =
      restrict S (h'.paste_horiz h) (k'.paste_horiz k)
        (show x' ≫ j' ≫ j = (i' ≫ i) ≫ y by
          rw [← Category.assoc, e', Category.assoc, e, Category.assoc]) := rfl

end

variable {T D : Ordinary.{u+1}} {q : T ⟶ D} (Q : LocalOperations q)
    (u₁ : SmallFibers.{u+1,u} q) {P : δ Y ⟶ D} {z : δ B ⟶ T}
    (S : E.Result Q u₁ P z)

def pullResult (h : IsPullback i a p s) (k : IsPullback j b r i) (hx : x ≫ b = 𝟙 _)
    (e : x ≫ j = i ≫ y) :
    (E.pre h k hx e).Result Q u₁ (delta j ≫ P) (delta i ≫ z) :=
  restrict S h k e

end SquareKit.Cubical.SmoothModes.Crisp.AtType
