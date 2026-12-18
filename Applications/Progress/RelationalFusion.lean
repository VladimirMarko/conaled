import Applications.Progress.RelationalStreams
import Applications.Progress.SequencePipeline
import Applications.Progress.SequenceTotal

/-! Fuse a pure filter followed by a map. The observation square uses
the pipeline compiler. The scheduling proof uses the actual transitions. -/
namespace Progress.StreamRefinement
open SquareKit PartialSpine SpineObservations Sequence
variable {S T A B C D : Type} {f : Producer T A} {g : Producer S B}
  {R : T → S → Nat → Prop} {V : A → B → Prop} {k p : Nat} {t : T} {s : S}

/-- Extract a stream on the productive invariant, including silent steps. -/
theorem stream_exists (prod : Productive f t) :
    ∃ σ, observations f t = stream σ := by
  have next (u : T) (hu : Productive f u) :
      ∃ a v n, Evaluates (embed f) u (some (a,v)) n ∧ Productive f v := by
    obtain ⟨xs,_,_,len,d⟩ := hu 1
    cases d with
    | nil => contradiction
    | cons e _ =>
      refine ⟨_,_,_,embed_evaluates e,?_⟩
      intro m
      obtain ⟨ys,_,_,length,del⟩ := hu (m+1)
      cases del with
      | nil => contradiction
      | cons first rest =>
        have eq := (e.unique first).1
        cases eq
        exact ⟨_,_,_,Nat.succ.inj length,rest⟩
  obtain ⟨c,law,_⟩ := unfolds (embed f) (Productive f) next
  exact ⟨_,(embed_square f t).symm.trans (law ⟨t,prod⟩)⟩

/-- One productive endpoint supplies two total meanings whose corresponding
prefixes are related at every length. -/
theorem streams (h : StreamRefinement f g R V k) (start : R t s p) (prod : Productive g s) :
    ∃ σ τ, observations f t = stream σ ∧ observations g s = stream τ ∧
      ∀ n, List.Forall₂ V (σ.take n) (τ.take n) := by
  obtain ⟨σ,hs⟩ := stream_exists ((h.productive_iff start).mpr prod)
  obtain ⟨τ,ht⟩ := stream_exists prod
  refine ⟨σ,τ,hs,ht,?_⟩
  intro n
  obtain ⟨ys,hy,vs⟩ := (h.meanings start).1 (σ.take n) (hs.symm ▸ stream_observes_prefix σ n)
  obtain ⟨_,_,dy⟩ := (openPrefix_mem_iff _ _ _).mp hy
  obtain ⟨_,_,dz⟩ := (openPrefix_mem_iff g s (τ.take n)).mp
    (ht.symm ▸ stream_observes_prefix τ n)
  have len : ys.length = (τ.take n).length := by rw [← vs.length_eq, Stream'.length_take,
    Stream'.length_take]
  exact (dy.prefix_of_length_le dz len.le |>.eq_of_length len) ▸ vs

def fuse (test : A → Bool) (map : A → C) (f : Producer T A) : Producer T C :=
  fun t => match f t with
    | .inr u => .inr u
    | .inl (a,u) => if test a then .inl (map a,u) else .inr u

theorem fuse_step (test : A → Bool) (map : A → C) (f : Producer T A) :
    embed (fuse test map f) =
      through (some ∘ map) (through (fun a => if test a then some a else none) (embed f)) := by
  funext t
  cases e : f t with
  | inr => simp [embed, through, fuse, e]
  | inl x =>
    rcases x with ⟨a,u⟩
    cases h : test a <;> simp [embed, through, fuse, e, h]

def plan (test : A → Bool) (map : A → C) (src : Source A) : Pipeline Source C :=
  Pipeline.send map (Pipeline.keep test (.leaf src))

theorem fuse_square (test : A → Bool) (map : A → C) (f : Producer T A) (t : T) :
    observations (fuse test map f) t =
      (plan test map ⟨T,t,embed f⟩).fold semantic (fun _ => decode) := by
  rw [← embed_square, fuse_step]
  exact commute (fun _ => id) (fun _ => decode) (fun _ _ => rfl) (plan test map ⟨T,t,embed f⟩)

/-- Only retained values need a map law. Rejection turns a matched
emission into matched silent work and need not preserve productivity. -/
theorem fusion (h : StreamRefinement f g R V k)
    {left : A → Bool} {right : B → Bool} {a : A → C} {b : B → D} {W : C → D → Prop}
    (test : ∀ x y, V x y → left x = right y)
    (map : ∀ x y, V x y → left x = true → W (a x) (b y)) :
    StreamRefinement (fuse left a f) (fuse right b g) R W k := by
  intro t s p start
  have step := h start
  unfold fuse
  generalize f t = z at step ⊢
  generalize g s = w at step ⊢
  cases step with
  | wait j cost => exact .wait j cost
  | skip j cost => exact .skip j cost
  | @emit x y u v q r j cost =>
    cases e : left x <;> simp only [← test x y r, e, Bool.false_eq_true, ↓reduceIte]
    · exact .skip j cost
    · exact .emit (map x y r e) j cost

theorem pipeline_related (h : StreamRefinement f g R V k) (start : R t s p)
    {left : A → Bool} {right : B → Bool} {a : A → C} {b : B → D} {W : C → D → Prop}
    (test : ∀ x y, V x y → left x = right y)
    (map : ∀ x y, V x y → left x = true → W (a x) (b y)) :
    Related W ((plan left a ⟨T,t,embed f⟩).fold semantic (fun _ => decode))
      ((plan right b ⟨S,s,embed g⟩).fold semantic (fun _ => decode)) := by
  rw [← fuse_square, ← fuse_square]
  exact (h.fusion test map).meanings start

end Progress.StreamRefinement
