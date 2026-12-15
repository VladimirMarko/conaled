import Applications.Containers.Blocks
import Applications.Containers.Higher

/-! The higher chain rule for powers, before counting. -/
namespace Applications.Containers.Higher
open Blocks
variable {I J X : Type} {n : ℕ}
noncomputable section

abbrev Layout (I J : Type) (n : ℕ) :=
  Σ c : OrderedFinpartition n, (Fin c.length ↪ I) × ((b : Fin c.length) → Fin (c.partSize b) ↪ J)

def flatten (d : Layout I J n) : Fin n ↪ I × J :=
  ⟨fun a => (d.2.1 (d.1.index a),d.2.2 (d.1.index a) (d.1.invEmbedding a)),by
    let k : (Σ b, Fin (d.1.partSize b)) → I × J := fun z => (d.2.1 z.1,d.2.2 z.1 z.2)
    have hk : Function.Injective k := by
      rintro ⟨i,p⟩ ⟨j,q⟩ e
      obtain rfl : i = j := d.2.1.injective (congrArg Prod.fst e)
      obtain rfl : p = q := (d.2.2 i).injective (congrArg Prod.snd e)
      rfl
    exact hk.comp d.1.equivSigma.symm.injective⟩

theorem flatten_at (d : Layout I J n) (b : Fin d.1.length) (a : Fin (d.1.partSize b)) :
    flatten d (d.1.emb b a) = (d.2.1 b,d.2.2 b a) :=
  congrArg (fun z : Σ i, Fin (d.1.partSize i) => (d.2.1 z.1,d.2.2 z.1 z.2))
    (d.1.equivSigma.symm_apply_apply ⟨b,a⟩)

private theorem flatten_injective : Function.Injective (flatten (I := I) (J := J) (n := n)) := by
  rintro ⟨c,l,f⟩ ⟨p,k,g⟩ e
  have a : (⟨c,l⟩ : Labelled I n) = ⟨p,k⟩ :=
    (classify I n).injective (funext fun i => congrArg Prod.fst (DFunLike.congr_fun e i))
  obtain ⟨rfl,h⟩ := Sigma.mk.inj a
  have := eq_of_heq h
  subst k
  have : f = g := by
    funext b
    ext i
    have z := DFunLike.congr_fun e (c.emb b i)
    rw [flatten_at, flatten_at] at z
    exact congrArg Prod.snd z
  subst g
  rfl

private theorem flatten_surjective : Function.Surjective (flatten (I := I) (J := J) (n := n)) := by
  intro f
  obtain ⟨⟨c,l⟩,e⟩ := (classify I n).surjective (fun a => (f a).1)
  have h (b : Fin c.length) (a : Fin (c.partSize b)) : l b = (f (c.emb b a)).1 := by
    have v : l (c.index (c.emb b a)) = _ := congrFun e (c.emb b a)
    rwa [index_emb] at v
  let g (b : Fin c.length) : Fin (c.partSize b) ↪ J :=
    ⟨fun a => (f (c.emb b a)).2,fun i j hij => (c.emb_strictMono b).injective
      (f.injective (Prod.ext ((h b i).symm.trans (h b j)) hij))⟩
  refine ⟨⟨c,l,g⟩,?_⟩
  ext a
  · exact congrFun e a
  · change (f (c.emb (c.index a) (c.invEmbedding a))).2 = _
    rw [c.emb_invEmbedding]

def layouts (I J : Type) (n : ℕ) : Layout I J n ≃ (Fin n ↪ I × J) :=
  Equiv.ofBijective flatten ⟨flatten_injective,flatten_surjective⟩

open Classical
abbrev Payload (d : Layout I J n) (X : Type) :=
  (Rest d.2.1 → J → X) × ((b : Fin d.1.length) → Rest (d.2.2 b) → X)

private def whole (d : Layout I J n) (p : Rest d.2.1) (j : J) : Rest (flatten d) :=
  ⟨(p.1,j),by
    rintro ⟨a,e⟩
    exact p.2 ⟨d.1.index a,congrArg Prod.fst e⟩⟩

private def inside (d : Layout I J n) (b : Fin d.1.length) (q : Rest (d.2.2 b)) :
    Rest (flatten d) := ⟨(d.2.1 b,q.1),by
  rintro ⟨a,e⟩
  obtain ⟨⟨i,k⟩,rfl⟩ := d.1.equivSigma.surjective a
  change flatten d (d.1.emb i k) = _ at e
  rw [flatten_at] at e
  obtain rfl : i = b := d.2.1.injective (congrArg Prod.fst e)
  exact q.2 ⟨k,congrArg Prod.snd e⟩⟩

private def distribute (d : Layout I J n) (y : Rest (flatten d) → X) : Payload d X :=
  (fun p j => y (whole d p j), fun b q => y (inside d b q))

private def gather (d : Layout I J n) (z : Payload d X) (p : Rest (flatten d)) : X :=
  if h : ∃ b, d.2.1 b = p.1.1 then
    z.2 h.choose ⟨p.1.2,by
      rintro ⟨k,e⟩
      exact p.2 ⟨d.1.emb h.choose k,(flatten_at d _ _).trans (Prod.ext h.choose_spec e)⟩⟩
  else z.1 ⟨p.1.1,h⟩ p.1.2

def payload (d : Layout I J n) (X : Type) : Payload d X ≃ (Rest (flatten d) → X) where
  toFun := gather d
  invFun := distribute d
  left_inv := by
    intro z
    apply Prod.ext
    · funext p j
      exact dite_eq_right p.2
    · funext b q
      change gather d z (inside d b q) = _
      have h : ∃ a, d.2.1 a = (inside d b q).1.1 := ⟨b,rfl⟩
      rw [gather, dite_eq_left h]
      have e : h.choose = b := d.2.1.injective h.choose_spec
      have aux (a : Fin d.1.length) (ha : q.1 ∉ Set.range (d.2.2 a)) (ea : a = b) :
          z.2 a ⟨q.1,ha⟩ = z.2 b q := by subst a; rfl
      apply aux _ _ e
  right_inv := by
    intro y
    funext p
    unfold gather
    split
    · rename_i h
      apply congrArg y
      exact Subtype.ext (Prod.ext h.choose_spec rfl)
    · rfl

abbrev Pieces (I J X : Type) (n : ℕ) :=
  Σ c : OrderedFinpartition n,
    Frame I (J → X) c.length × ((b : Fin c.length) → Frame J X (c.partSize b))

private def regroup (I J X : Type) (n : ℕ) :
    Pieces I J X n ≃ Σ d : Layout I J n, Payload d X where
  toFun z := ⟨⟨z.1,z.2.1.1,fun b => (z.2.2 b).1⟩,z.2.1.2,fun b => (z.2.2 b).2⟩
  invFun z := ⟨z.1.1,⟨z.1.2.1,z.2.1⟩,fun b => ⟨z.1.2.2 b,z.2.2 b⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An ordered choice of distinct pairs is an outer choice and one inner
choice for each block, with all unselected payloads retained. -/
def compose (I J X : Type) (n : ℕ) : Pieces I J X n ≃ Frame (I × J) X n :=
  (regroup I J X n).trans (Equiv.sigmaCongr (layouts I J n) fun d => payload d X)

private theorem fill_gather (d : Layout I J n) (z : Payload d X) (x : Fin n → X) :
    fill (I := I × J) ⟨flatten d,payload d X z⟩ x =
      Function.uncurry (fill ⟨d.2.1,z.1⟩
        (fun b => fill ⟨d.2.2 b,z.2 b⟩ (x ∘ d.1.emb b))) := by
  let h : Frame (I × J) X n := ⟨flatten d,payload d X z⟩
  let o : Frame I (J → X) d.1.length := ⟨d.2.1,z.1⟩
  let k (b : Fin d.1.length) : Frame J X (d.1.partSize b) := ⟨d.2.2 b,z.2 b⟩
  have e : distribute d h.2 = z := (payload d X).symm_apply_apply z
  funext p
  obtain ⟨i,j⟩ := p
  change fill h x (i,j) = fill o (fun b => fill (k b) (x ∘ d.1.emb b)) i j
  by_cases hi : i ∈ Set.range o.1
  · obtain ⟨b,rfl⟩ := hi
    rw [selected]
    by_cases hj : j ∈ Set.range (k b).1
    · obtain ⟨a,rfl⟩ := hj
      rw [selected (k b)]
      change fill h x (d.2.1 b,d.2.2 b a) = _
      rw [← flatten_at d b a]
      exact selected h x _
    · refine (retained h x (inside d b ⟨j,hj⟩)).trans ?_
      exact (congrArg (fun u : Payload d X => u.2 b ⟨j,hj⟩) e).trans
        (retained (k b) _ ⟨j,hj⟩).symm
  · refine (retained h x (whole d ⟨i,hi⟩ j)).trans ?_
    exact (congrArg (fun u : Payload d X => u.1 ⟨i,hi⟩ j) e).trans
      (congrFun (retained o _ ⟨i,hi⟩) j).symm

theorem fill_compose (z : Pieces I J X n) (x : Fin n → X) :
    fill (compose I J X n z) x = Function.uncurry
      (fill z.2.1 (fun b => fill (z.2.2 b) (x ∘ z.1.emb b))) :=
  fill_gather (regroup I J X n z).1 (regroup I J X n z).2 x

end
end Applications.Containers.Higher
