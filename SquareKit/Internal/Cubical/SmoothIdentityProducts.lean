import SquareKit.Internal.Cubical.SmoothNestedArgument
import SquareKit.Internal.Cubical.SmoothSolution
import SquareKit.Internal.Cubical.SmoothSplitTriple

/-! Read the two closed terms at a changed type and compatible motive and datum. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf
universe u
variable {A B X : Context.{u}}
variable {K : Context.{u}} (π : A ⟶ K) (a : B ⟶ A) (b : X ⟶ B) (x : A ⟶ X)
    (hx : x ≫ b ≫ a = 𝟙 _) {M U : Ordinary.{u}} (d : M ⟶ U)

open SectionSpace
variable {π a b x d}
variable (types : δ K ⟶ unitContext) (R : Rule π (b ≫ a) x hx d)
    {K' A' X' : Context.{u}} {π' : A' ⟶ K'} {r' : X' ⟶ A'} {x' : A' ⟶ X'}
    {m : A' ⟶ A} {s : K' ⟶ K} {n : X' ⟶ X}
    {P : δ X' ⟶ U} {z : δ A' ⟶ M}

def Evaluates (π' : A' ⟶ K') (r' : X' ⟶ A') (x' : A' ⟶ X')
    (m : A' ⟶ A) (s : K' ⟶ K) (n : X' ⟶ X) (P : δ X' ⟶ U) (z : δ A' ⟶ M) : Prop :=
    ∃ (σ : K' ⟶ _) (j : A' ⟶ _) (l : X' ⟶ _) (S : Solution x' P d z),
      σ ≫ branches π (b ≫ a) x hx U d ≫ motives π (b ≫ a) U = s ∧
      IsPullback j π' (last π (b ≫ a) x hx U d) σ ∧
      IsPullback l r' (finalRest π (b ≫ a) x hx U d) j ∧
      j ≫ toEndpoint π a b x hx d = m ∧ l ≫ toTriple π a b x hx d = n ∧
      x' ≫ l = j ≫ finalPoint π (b ≫ a) x hx U d ∧
      delta l ≫ family π (b ≫ a) x hx U d = P ∧ delta j ≫ datum π (b ≫ a) x hx U d = z ∧
      S.value = delta l ≫ R.value ∧ S.beta = R.beta.reindex (delta j) ∧
      R.run types (motives π (b ≫ a) U) (branches π (b ≫ a) x hx U d)
        (last π (b ≫ a) x hx U d) (second π a b x hx d) (third π a b x hx d) (delta l) = S.value ∧
      R.runBeta types (motives π (b ≫ a) U) (branches π (b ≫ a) x hx U d)
        (last π (b ≫ a) x hx U d) (delta j) = S.beta

theorem evaluate (h : Application R π' r' x' m s n P z) :
    Evaluates hx types R π' r' x' m s n P z := by
  obtain ⟨σ, j, l, S, b₁, b₂, v, b₃, w, e, i, o, u, t⟩ := h
  refine ⟨σ, j, l, S, b₁, b₂, b₃, v, w, e, i, o, u, t, ?_, ?_⟩
  · exact (R.value_at types (motives π (b ≫ a) U) (branches π (b ≫ a) x hx U d)
      (last π (b ≫ a) x hx U d) (second π a b x hx d) (third π a b x hx d) (delta l)).trans u.symm
  · exact (R.beta_at types (motives π (b ≫ a) U) (branches π (b ≫ a) x hx U d)
      (last π (b ≫ a) x hx U d) (delta j)).trans t.symm

end SquareKit.Cubical.SmoothModes.Crisp.Diagonal

namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf SectionSpace
universe u
variable {K A B X K' A' B' X' : Context.{u}} {U : Ordinary.{u}}
    {π : A ⟶ K} {a : B ⟶ A} {b : X ⟶ B}
    {π' : A' ⟶ K'} {a' : B' ⟶ A'} {b' : X' ⟶ B'}
    {l : K' ⟶ K} {m : A' ⟶ A} {n : B' ⟶ B} {o : X' ⟶ X}
    (p : IsPullback m π' π l) (h : IsPullback n a' a m) (k : IsPullback o b' b n)

def motiveEquiv (p : IsPullback m π' π l) (h : IsPullback n a' a m)
    (k : IsPullback o b' b n) (U : Ordinary.{u}) :=
  (argumentEquiv ((k.paste_vert h).paste_vert p) (toUnit _) (toUnit U)).trans
    (readNested (toUnit _) (toUnit U) (constant_square p).flip
      (constant_square h).flip (constant_square k).flip).symm

include p h k in
theorem motive_nested (t : K' ⟶ (space (delta ((b ≫ a) ≫ π)) (toUnit _) (toUnit U)).left.obj here)
    (w : t ≫ motives π (b ≫ a) U = l) :
    (readNested (toUnit _) (toUnit U) (constant_square p).flip
      (constant_square h).flip (constant_square k).flip (motiveEquiv p h k U ⟨t, w⟩)).val =
    Crisp.applyAt (i := toUnit _) (q := toUnit U) ((k.paste_vert h).paste_vert p) t w :=
  congrArg Subtype.val ((readNested (toUnit _) (toUnit U) (constant_square p).flip
    (constant_square h).flip (constant_square k).flip).apply_symm_apply
    (argumentEquiv ((k.paste_vert h).paste_vert p) (toUnit _) (toUnit U) ⟨t, w⟩))

section
variable {x : A ⟶ X} (hx : x ≫ b ≫ a = 𝟙 _) {M : Ordinary.{u}} (d : M ⟶ U)
include p h k in
theorem motive_at (σ : K' ⟶ _) (j : A' ⟶ _) (t : X' ⟶ _)
    (w : σ ≫ branches π (b ≫ a) x hx U d ≫ motives π (b ≫ a) U = l)
    (u : IsPullback j π' (last π (b ≫ a) x hx U d) σ)
    (v : IsPullback t (b' ≫ a') (finalRest π (b ≫ a) x hx U d) j)
    (e : t ≫ toTriple π a b x hx d = o) :
    (readNested (toUnit _) (toUnit U) (constant_square p).flip (constant_square h).flip
      (constant_square k).flip (motiveEquiv p h k U
        ⟨σ ≫ branches π (b ≫ a) x hx U d, (Category.assoc _ _ _).trans w⟩)).val =
    delta t ≫ family π (b ≫ a) x hx U d := by
  refine (motive_nested p h k _ _).trans ?_
  have l₁ := (v.paste_vert u).w
  have l₂ := ((IsPullback.of_hasPullback (rest π (b ≫ a) U) (toFirst π (b ≫ a) x hx U d)).paste_vert
    (IsPullback.of_hasPullback (first π (b ≫ a) U) (branches π (b ≫ a) x hx U d))).w
  have z : (t ≫ finalPath π (b ≫ a) x hx U d) ≫ rest π (b ≫ a) U ≫ first π (b ≫ a) U =
      ((b' ≫ a') ≫ π') ≫ σ ≫ branches π (b ≫ a) x hx U d := by
    exact (congrArg (t ≫ ·) l₂).trans (congrArg (· ≫ branches π (b ≫ a) x hx U d) l₁)
  exact (read_argument ((k.paste_vert h).paste_vert p) (square π (b ≫ a) U)
    ((Category.assoc _ _ _).trans w) _ z ((Category.assoc _ _ _).trans e)).symm
end

variable {K₁ A₁ B₁ X₁ : Context.{u}}
    {π₁ : A₁ ⟶ K₁} {a₁ : B₁ ⟶ A₁} {b₁ : X₁ ⟶ B₁}
    {l₁ : K₁ ⟶ K} {m₁ : A₁ ⟶ A} {n₁ : B₁ ⟶ B} {o₁ : X₁ ⟶ X}
    (p₁ : IsPullback m₁ π₁ π l₁) (h₁ : IsPullback n₁ a₁ a m₁) (k₁ : IsPullback o₁ b₁ b n₁)
    (s : K₁ ⟶ K') (f : A₁ ⟶ A') (g : B₁ ⟶ B') (r : X₁ ⟶ X')
    (u : s ≫ l = l₁) (y : f ≫ π' = π₁ ≫ s) (w : f ≫ m = m₁)
    (v : g ≫ a' = a₁ ≫ f) (c : g ≫ n = n₁) (e : r ≫ b' = b₁ ≫ g) (j : r ≫ o = o₁)

include p h k p₁ h₁ k₁ u y w v c e j in
theorem motive_pre (t : K' ⟶ (space (delta ((b ≫ a) ≫ π)) (toUnit _) (toUnit U)).left.obj here)
    (z : t ≫ motives π (b ≫ a) U = l) :
    motiveEquiv p₁ h₁ k₁ U ⟨s ≫ t, by rw [Category.assoc, z]; exact u⟩ =
      (motiveEquiv p h k U ⟨t, z⟩).pre (delta s) (congrArg delta u) := by
  have F : r ≫ (b' ≫ a') ≫ π' = ((b₁ ≫ a₁) ≫ π₁) ≫ s := by
    rw [Category.assoc b', ← Category.assoc r, e, Category.assoc, ← Category.assoc g, v,
      Category.assoc, y]
    simp only [Category.assoc]
  apply (readNested (toUnit _) (toUnit U) (constant_square p₁).flip
    (constant_square h₁).flip (constant_square k₁).flip).injective
  rw [readNested_pre _ _ (constant_square h).flip (constant_square k).flip
    (constant_square p).flip (constant_square h₁).flip (constant_square k₁).flip
    (constant_square p₁).flip (delta s) (delta f) (delta g) (delta r)
    (congrArg delta u) (congrArg delta y) (congrArg delta w) (congrArg delta v)
    (congrArg delta c) (congrArg delta e) (congrArg delta j)]
  apply Subtype.ext
  have H := atSquare_pre (constant_square ((k.paste_vert h).paste_vert p)).flip
    (constant_square ((k₁.paste_vert h₁).paste_vert p₁)).flip (delta s) (delta r)
    (congrArg delta u) (congrArg delta F) (congrArg delta j)
    _ (over (i := toUnit _) (q := toUnit U) t z)
  refine (motive_nested p₁ h₁ k₁ _ _).trans ?_
  exact H.trans (congrArg (delta r ≫ ·) (motive_nested p h k t z).symm)
end SquareKit.Cubical.SmoothModes.Crisp.Diagonal

namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf SectionSpace
universe u v
variable {A B X K : Context.{u}} {π : A ⟶ K} {a : B ⟶ A} {b : X ⟶ B} {x : A ⟶ X}
    (hx : x ≫ b ≫ a = 𝟙 _) {M U : Ordinary.{u}} {d : M ⟶ U}
    (types : δ K ⟶ unitContext) (R : Rule π (b ≫ a) x hx d)

def Admissible {V W : Context.{u}} (P : V ⟶ K) (D : W ⟶ V) (f : A ⟶ W)
    (g : B ⟶ A) (h : X ⟶ B) {Z : δ X ⟶ U} {z : δ A ⟶ M} (S : Solution x Z d z) : Prop :=
  let J := telescope (delta f) (delta g) (delta h) (pullback.snd d Z)
  let C := productMap (delta f) S.along.display
  Nonempty (LocalOperations (telescope types (delta P) (delta D) J)) ∧
    Nonempty (LocalOperations (telescope types (delta P) (delta D) C)) ∧
    SmallFibers.{u,v} (delta D) ∧ SmallFibers.{u,v} J ∧ SmallFibers.{u,v} C

theorem admissible {V W : Context.{u}} {P : V ⟶ K} {D : W ⟶ V} {f : A ⟶ W}
    {g : B ⟶ A} {h : X ⟶ B} {Z : δ X ⟶ U} {z : δ A ⟶ M} (S : Solution x Z d z)
    {T : Composition types} {F : Composition (delta P)} {G : Composition (delta D)}
    {I : Composition (delta f)} {J : Composition (delta g)} {H : Composition (delta h)}
    (Q : LocalOperations d) (ht : T.Lawful) (p : F.Lawful) (q : G.Lawful)
    (i : I.Lawful) (j : J.Lawful) (k : H.Lawful) (s : SmallFibers.{u,v} d)
    (r : SmallFibers.{u,v} (delta D)) (m : SmallFibers.{u,v} (delta f))
    (n : SmallFibers.{u,v} (delta g)) (o : SmallFibers.{u,v} (delta h)) :
    Admissible.{u,v} types P D f g h S :=
  ⟨⟨Solution.inductionOps Z Q ht p q i j k⟩, ⟨S.reflectionOps Q ht p q i⟩, r,
    Solution.value_small Z s m n o, S.beta_small s m⟩

def Formed : Prop :=
  Admissible.{u,v} types (motives π (b ≫ a) U) (branches π (b ≫ a) x hx U d)
    (last π (b ≫ a) x hx U d) (second π a b x hx d) (third π a b x hx d) R

variable {types} {G : Composition (delta π)} {H : Composition (delta a)}
    {I : Composition (delta b)} {T : Composition types}
    (hG : G.Lawful) (hH : H.Lawful) (hI : I.Lawful) (ht : T.Lawful)
    (L : LocalOperations (toUnit U)) (Q : LocalOperations d)
    (s : SmallFibers.{u,v} d) (m : SmallFibers.{u,v} (delta π))
    (n : SmallFibers.{u,v} (delta a)) (o : SmallFibers.{u,v} (delta b))

include hG hH hI ht L Q s m n o in
theorem formed : Formed.{u,v} hx types R := by
  obtain ⟨_, _, p, q⟩ := parameters hx hG hH hI L Q
  obtain ⟨_, _, _, i, j, k⟩ := arguments hx hG hH hI d
  obtain ⟨u, v, w⟩ := arguments_small hx d m n o
  exact admissible types R Q ht p q i j k s (datum_small hx s m) u v w
end SquareKit.Cubical.SmoothModes.Crisp.Diagonal

namespace SquareKit.Cubical.SmoothModes.Crisp.Identity
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf SectionSpace Vertical Flat Mixed Decoding
universe u
variable {W A B C : Ordinary.{u+1}} {p : A ⟶ W} {q : B ⟶ δ (A.obj here)}
    {m : B ⟶ A} {x : δ (A.obj here) ⟶ B}
    (h : IsPullback m q p (raw.map p ≫ Flat.eval W))
    {r : C ⟶ δ (B.obj here)} {n : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x r n a) (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {F : Composition (toUnit W)} (hf : F.Lawful)

def Products {K D E Y : Context.{u+1}} (types : δ K ⟶ unitContext)
    (π : D ⟶ K) (a : E ⟶ D) (b : Y ⟶ E) (y : D ⟶ Y) (hy : y ≫ b ≫ a = 𝟙 _) : Prop :=
  ∀ R : Diagonal.Rule π (b ≫ a) y hy localMap.{u},
    Diagonal.Formed.{u+1,u} (π := π) (a := a) (b := b) (x := y) (d := localMap.{u}) hy types R

theorem from_filling {K D E Y : Context.{u+1}} {types : δ K ⟶ unitContext}
    {π : D ⟶ K} {a : E ⟶ D} {b : Y ⟶ E} {y : D ⟶ Y} (hy : y ≫ b ≫ a = 𝟙 _)
    {G : Composition (delta π)} {H : Composition (delta a)} {I : Composition (delta b)}
    {T : Composition types} (g : G.Lawful) (h : H.Lawful) (i : I.Lawful) (t : T.Lawful)
    (m : SmallFibers.{u+1,u} (delta π)) (n : SmallFibers.{u+1,u} (delta a))
    (o : SmallFibers.{u+1,u} (delta b)) :
    Products types π a b y hy := by
  intro R
  exact Diagonal.formed (π := π) (a := a) (b := b) (x := y) (d := localMap.{u})
    hy R g h i t localUniverse decoderOps (universal_small (forgetPatch ≫ underlying)) m n o

include h P s hf in
theorem products :
    Products (raw.map (toUnit W)) (p.app here) (q.app here) ((proj r a).app here)
      M.reflIndex M.diagonal := by
  have t := P.pull h
  have z : SmallFibers.{u+1,u} q := SmallFibers.pull s h
  have i := Vertical.compose_lawful M.over (t.pull M.square).lawful
  exact from_filling (π := p.app here) (y := M.reflIndex) (a := q.app here)
    (b := (proj r a).app here) (types := raw.map (toUnit W)) M.diagonal
    (Pair.stagesAt P.lawful).compose_lawful (Pair.stagesAt t.lawful).compose_lawful
    (Pair.stagesAt i).compose_lawful (Pair.stagesAt hf).compose_lawful
    (show SmallFibers.{u+1,u} (raw.map p) from fun {_ I} w => s (X := here) (I := I) w)
    (raw_small z) (raw_small (Vertical.small_fibers (SmallFibers.pull z M.square)))
end SquareKit.Cubical.SmoothModes.Crisp.Identity

namespace SquareKit.Cubical.SmoothModes.Crisp.Triple
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Flat Diagonal
universe u
section
variable {K A B X L D Y : Context.{u}}
    (π : A ⟶ K) (a : B ⟶ A) (b : X ⟶ B) (x : A ⟶ X) (hx : x ≫ b ≫ a = 𝟙 _)
    (types : δ K ⟶ unitContext) (q : D ⟶ L) (t : Y ⟶ D) (y : D ⟶ Y)
    (m : D ⟶ A) (s : L ⟶ K) (n : Y ⟶ X)

def Applies : Prop :=
  ∀ (U T : Ordinary.{u}) (d : T ⟶ U) (R : Rule π (b ≫ a) x hx d)
    (P : δ Y ⟶ U) (z : δ D ⟶ T), z ≫ d = delta y ≫ P →
    Evaluates (π := π) (a := a) (b := b) (x := x) (d := d) hx types R q t y m s n P z

theorem applies (h : IsPullback m q π s) (k : IsPullback n t (b ≫ a) m)
    (hy : y ≫ t = 𝟙 _) (e : y ≫ n = m ≫ x) :
    Applies π a b x hx types q t y m s n := by
  intro U T d R P z w
  exact Diagonal.evaluate (π := π) (a := a) (b := b) (x := x) (d := d) hx types R
    (Diagonal.specialize hx h k hy e w R)
end

variable {W A B C : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ δ (A.obj here)}
    {m : B ⟶ A} {x : δ (A.obj here) ⟶ B}
    (h : IsPullback m q p (raw.map p ≫ Flat.eval W))
    {r : C ⟶ δ (B.obj here)} {n : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x r n a) (e : x ≫ m = Flat.eval A)

variable {V D E : Ordinary.{u}} {p' : D ⟶ V} {q' : E ⟶ δ (D.obj here)}
    {m' : E ⟶ D} {y : δ (D.obj here) ⟶ E}
    (h' : IsPullback m' q' p' (raw.map p' ≫ Flat.eval V))
    (e' : y ≫ m' = Flat.eval D)
    {f : A ⟶ D} {g : W ⟶ V} (k : IsPullback f p p' g)

variable {F : Ordinary.{u}} {r' : F ⟶ δ (E.obj here)} {n' : F ⟶ E} {b : Bool → (δ (E.obj here) ⟶ F)}
    (N : Marked q' y r' n' b)

include h h' k e e' in
theorem apply_products :
    ∃ (i : B ⟶ E) (j : C ⟶ F) (u : IsPullback j r r' (delta (i.app here)))
      (w : ∀ z, a z ≫ j = delta (i.app here) ≫ b z),
      IsPullback i q q' (delta (f.app here)) ∧ i ≫ m' = m ≫ f ∧ j ≫ n' = n ≫ i ∧
      Applies (p'.app here) (q'.app here) ((proj r' b).app here) N.reflIndex N.diagonal
        (raw.map (toUnit V)) (p.app here) (Marked.projection q r a) M.reflIndex
        (f.app here) (g.app here) ((pathMap u.w w).app here) := by
  obtain ⟨i, u, u', v⟩ := first_change h e h' e' N.point k M.point
  obtain ⟨j, w, o, l, c, a₁⟩ := M.change_paths N u v
  exact ⟨i, j, w, o, u, u', l,
    applies _ (q'.app here) ((proj r' b).app here) _ N.diagonal (raw.map (toUnit V))
      _ _ _ _ _ _ (k.app here) c M.diagonal (NatTrans.congr_app a₁ here)⟩

end SquareKit.Cubical.SmoothModes.Crisp.Triple
