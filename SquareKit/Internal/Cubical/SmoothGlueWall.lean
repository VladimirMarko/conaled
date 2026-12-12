import SquareKit.Internal.Cubical.SmoothGlueBoundary
import SquareKit.Internal.Cubical.SmoothThroughout
import SquareKit.Internal.Cubical.SmoothProjectComposition

/-! Enlarge a Glue box by the chosen filler on the face where its
entire base line lies in the specified partial context. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Glue
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {W T A P Q : Ordinary.{u}} {θ : Extent W} {a : A ⟶ W}
    {t : T ⟶ θ.part} {e : T ⟶ A} {φ : Extent P} {L : Line P W}
    (g : Glue θ a t e) (b : Box g.proj L φ)
    {G : Composition t} (hG : G.Lawful)
    {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}

abbrev inner (b : Box g.proj L φ) :=
  (b.reindex (L.throughout θ).incl).liftAlong g.square (L.inside θ) rfl

abbrev wall (G : Composition t) := (G.fill (g.inner b)).post g.embed

include hG
theorem wall_over : (g.wall b G).Above g.proj (L.reindex (L.throughout θ).incl) := by
  intro X I x i
  exact (Patching.square g.embed_proj _).trans
    (congrArg (atLabel θ.incl) (G.fill_over (g.inner b) hG x i))

theorem wall_start : (g.wall b G).atEnd false = (L.throughout θ).incl ≫ b.cap := by
  exact (congrArg (· ≫ g.embed) (G.fill_start (g.inner b) hG)).trans
    (Box.liftAlong_cap g.square (b.reindex (L.throughout θ).incl) (L.inside θ) rfl)

theorem wall_full (x : Value P X I) (l : Face.Full (φ.val x))
    (r : Face.Full ((L.throughout θ).val x)) (j) :
    (g.wall b G).val (X := X) (I := I) ⟨x, r⟩ j = b.tube x l j := by
  let z : Value (L.throughout θ).part X I := ⟨x, r⟩
  exact (congrArg (atLabel g.embed) (G.fill_tube (g.inner b) hG z l j)).trans
    (Box.liftAlong_tube g.square (b.reindex (L.throughout θ).incl) (L.inside θ) rfl z l j)

def change (θ : Extent W) (L : Line P W) (σ : Q ⟶ P) :
    ((L.reindex σ).throughout θ).part ⟶ (L.throughout θ).part :=
  (L.throughout θ).into (((L.reindex σ).throughout θ).incl ≫ σ) (by
    intro X I x
    exact (congrArg (fun ψ : Extent Q => Face.Full (ψ.val x.val)) (L.throughout_pre θ σ)).mp x.property)

theorem wall_pre (σ : Q ⟶ P) :
    (g.wall b G).reindex (change θ L σ) = g.wall (b.reindex σ) G := by
  have h : (g.inner b).reindex (change θ L σ) = g.inner (b.reindex σ) := by
    apply Box.ext
    · apply (cancel_mono g.embed).1
      exact (congrArg (change θ L σ ≫ ·)
        (Box.liftAlong_cap g.square (b.reindex (L.throughout θ).incl) (L.inside θ) rfl)).trans
        (Box.liftAlong_cap g.square ((b.reindex σ).reindex ((L.reindex σ).throughout θ).incl)
          ((L.reindex σ).inside θ) rfl).symm
    · intros; rfl
  exact congrArg (fun K => Line.post K g.embed)
    ((G.fill_uniform (g.inner b) hG (change θ L σ)).trans (congrArg G.fill h))

open Classical in
def tube (G : Composition t) (x : Value P X I)
    (h : Face.Full ((φ.join (L.throughout θ)).val x)) (j : Chain.Weight I) : Value g.glued X I :=
  if l : Face.Full (φ.val x) then b.tube x l j
  else (g.wall b G).val (X := X) (I := I) ⟨x, ((Face.full_join _ _).mp h).resolve_left l⟩ j

omit hG in
theorem tube_left (x : Value P X I) (h j) (l : Face.Full (φ.val x)) :
    g.tube b G x h j = b.tube x l j := by
  unfold tube
  rw [dite_eq_left l]

theorem tube_right (x : Value P X I) (h j) (r : Face.Full ((L.throughout θ).val x)) :
    g.tube b G x h j = (g.wall b G).val (X := X) (I := I) ⟨x, r⟩ j := by
  unfold tube
  split
  next l => exact (g.wall_full b hG x l r j).symm
  next => rfl

def expand (hG : G.Lawful) : Box g.proj L (φ.join (L.throughout θ)) where
  cap := b.cap
  start := b.start
  tube := g.tube b G
  over {X I} x h j := by
    rcases (Face.full_join _ _).mp h with l|r
    · rw [g.tube_left b x h j l]; exact b.over x l j
    · rw [g.tube_right b hG x h j r]
      exact g.wall_over b hG (X := X) (I := I) ⟨x, r⟩ j
  bottom {X I} x h := by
    rcases (Face.full_join _ _).mp h with l|r
    · rw [g.tube_left b x h _ l]; exact b.bottom x l
    · rw [g.tube_right b hG x h _ r]
      exact congrArg (fun m : (L.throughout θ).part ⟶ g.glued =>
        atLabel m (X := X) (I := I) ⟨x, r⟩) (g.wall_start b hG)
  natural {X Y I J} x h j f k h' := by
    rcases (Face.full_join _ _).mp h with l|r
    · have l' : Face.Full (φ.val (move x f k)) := by
        rw [← φ.natural]; exact Face.full_substitute _ _ l
      rw [g.tube_left b x h j l, g.tube_left b _ h' _ l']
      exact b.natural x l j f k l'
    · have r' : Face.Full ((L.throughout θ).val (move x f k)) := by
        rw [← Extent.natural]; exact Face.full_substitute _ _ r
      rw [g.tube_right b hG x h j r, g.tube_right b hG _ h' _ r']
      have q := (g.wall b G).natural (X := X) (I := I) ⟨x, r⟩ j f k
      rw [Extent.part_move] at q
      exact q

theorem expand_pre (σ : Q ⟶ P) (x : Value Q X I) (l r j) :
    ((g.expand b hG).reindex σ).tube x l j = (g.expand (b.reindex σ) hG).tube x r j := by
  change g.tube b G (atLabel σ x) l j = g.tube (b.reindex σ) G x r j
  rcases (Face.full_join _ _).mp r with hx|hx
  · erw [g.tube_left b _ _ _ hx, g.tube_left (b.reindex σ) _ _ _ hx]
    rfl
  · have hy : Face.Full ((L.throughout θ).val (atLabel σ x)) :=
      (atLabel (change θ L σ) (X := X) (I := I) ⟨x, hx⟩).property
    erw [g.tube_right b hG _ _ _ hy, g.tube_right (b.reindex σ) hG _ _ _ hx]
    exact congrArg (fun K : Line ((L.reindex σ).throughout θ).part g.glued =>
      K.val (X := X) (I := I) ⟨x, hx⟩ j) (g.wall_pre b hG σ)

end SquareKit.Cubical.SmoothModes.Glue
