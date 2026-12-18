import Applications.Matroid.CutMerge

/-! # Simultaneous grouping for all monotone cut charges -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.CutBlocks
open ColumnReduction
variable {E B : Type*} {tag : E → B} {d : Set E → ℕ}

structure Block (tag : E → B) where
  key : B
  items : List E
  run : Run tag key items

namespace Block
def word (bs : List (Block tag)) := bs.flatMap items

def join (u v : Block tag) (h : u.key = v.key) : Block tag where
  key := u.key
  items := u.items ++ v.items
  run := ⟨by simp [u.run.nonempty],by
    intro e he
    exact (List.mem_append.mp he).elim (u.run.same e) (fun hx => (v.run.same e hx).trans h.symm)⟩

private theorem duplicate (bs : List (Block tag)) (hn : ¬(bs.map key).Nodup) :
    ∃ a u m v z, bs = a ++ u :: (m ++ v :: z) ∧ u.key = v.key := by
  induction bs with
  | nil => simp at hn
  | cons u bs ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    by_cases h : u.key ∈ bs.map key
    · obtain ⟨v,hv,he⟩ := List.mem_map.mp h
      obtain ⟨m,z,rfl⟩ := List.append_of_mem hv
      exact ⟨[],u,m,v,z,rfl,he.symm⟩
    obtain ⟨a,x,m,v,z,rfl,he⟩ := ih (fun hd => hn ⟨h,hd⟩)
    exact ⟨u :: a,x,m,v,z,rfl,he⟩

theorem collect (hs : Split tag d) (bs : List (Block tag)) (hn : (word bs).Nodup) :
    ∃ cs : List (Block tag), (cs.map key).Nodup ∧ Improves d (word cs) (word bs) := by
  by_cases h : (bs.map key).Nodup
  · exact ⟨bs,h,.refl _,fun _ _ => le_rfl⟩
  obtain ⟨a,u,m,v,z,rfl,he⟩ := duplicate bs h
  have hr : Run tag u.key v.items := he.symm ▸ v.run
  have hn' : (u.items ++ word m ++ v.items ++ word z).Nodup := by
    simp only [word,List.flatMap_append,List.flatMap_cons] at hn
    simpa only [word,List.append_assoc] using hn.of_append_right
  have step (cs : List (Block tag)) (hlt : cs.length < (a ++ u :: (m ++ v :: z)).length)
      (hc : Improves d (word cs) (word (a ++ u :: (m ++ v :: z)))) :
      ∃ ys : List (Block tag), (ys.map key).Nodup ∧
        Improves d (word ys) (word (a ++ u :: (m ++ v :: z))) := by
    obtain ⟨ys,hy,hi⟩ := collect hs cs (hc.perm.nodup_iff.mpr hn)
    exact ⟨ys,hy,hi.trans d hc⟩
  rcases merge hs u.run hr (word a) (word m) (word z) hn' with h|h
  · apply step (a ++ join u v he :: (m ++ z)) (by simp)
    simpa only [word,List.flatMap_append,List.flatMap_cons,join,List.append_assoc] using h
  apply step (a ++ m ++ join u v he :: z) (by simp)
  simpa only [word,List.flatMap_append,List.flatMap_cons,join,List.append_assoc] using h
termination_by bs.length

end Block

theorem reorder (hs : Split tag d) {b : B} {xs ys : List E} (hp : xs.Perm ys)
    (h : ∀ e ∈ ys, tag e = b) (z : List E) (hn : (ys ++ z).Nodup) :
    Improves d (xs ++ z) (ys ++ z) := by
  induction hp with
  | nil => exact ⟨.refl _,fun _ _ => le_rfl⟩
  | cons a hp ih =>
    have hi := ih (fun e he => h e (by simp [he])) (List.nodup_cons.mp hn).2
    refine ⟨hi.perm.cons a,fun g hg => ?_⟩
    simp only [List.cons_append,segment,Bool.false_eq_true,↓reduceIte,List.append_nil]
    rw [show labels (a :: _) = labels (a :: _) from
      Set.ext fun _ => (hi.perm.cons a).mem_iff]
    exact Nat.add_le_add_left (hi.le g hg) _
  | swap a c t =>
    have ha := h a (by simp)
    have hc := h c (by simp)
    have ho := (List.nodup_cons.mp hn).1
    have hp := List.Perm.swap a c (t ++ z)
    refine ⟨hp,fun g hg => ?_⟩
    simp only [List.cons_append,segment,Bool.false_eq_true,↓reduceIte,List.append_nil]
    rw [show labels (c :: a :: (t ++ z)) = labels (a :: c :: (t ++ z)) from
      Set.ext fun _ => hp.mem_iff]
    apply Nat.add_le_add_left
    apply Nat.add_le_add_right
    apply hg
    apply hs b _ _ ⟨c,by simp,hc⟩ ⟨a,ho,ha⟩
    intro e he
    simp [show e ≠ a from fun h => he (h ▸ ha),show e ≠ c from fun h => he (h ▸ hc)]
  | trans hp hq ih ik =>
    exact (ih (fun e he => h e (hq.mem_iff.mp he))
      ((hq.append_right z).nodup_iff.mpr hn)).trans d (ik h hn)

namespace Block

theorem realize (hs : Split tag d) (parts : B → List E) (cs : List (Block tag))
    (hp : ∀ u ∈ cs, (parts u.key).Perm u.items) (hn : (word cs).Nodup) :
    Improves d ((cs.map key).flatMap parts) (word cs) := by
  induction cs with
  | nil => exact ⟨.refl _,fun _ _ => le_rfl⟩
  | cons u cs ih =>
    have ht := ih (fun v hv => hp v (List.mem_cons_of_mem _ hv))
      (show (u.items ++ word cs).Nodup from hn).of_append_right
    have hu := reorder hs (hp u List.mem_cons_self) u.run.same (word cs) hn
    refine Improves.trans d ?_ hu
    simp only [List.map_cons,List.flatMap_cons]
    refine ⟨ht.perm.append_left _,fun g hg => ?_⟩
    simp only [segment_append,List.append_nil,segment_perm _ _ _ ht.perm]
    exact Nat.add_le_add_left (ht.le g hg) _

theorem unique {cs : List (Block tag)} (hn : (cs.map key).Nodup)
    {u v : Block tag} (hu : u ∈ cs) (hv : v ∈ cs) (he : u.key = v.key) : u = v := by
  exact (List.inj_on_of_nodup_map hn) hu hv he

def single (tag : E → B) (x : E) : Block tag := ⟨tag x,[x],by simp,by simp⟩

end Block

/-- Any fixed internal order may be used within each nonempty fibre. -/
theorem group (hs : Split tag d) (parts : B → List E)
    (hd : ∀ b, (parts b).Nodup) (hf : ∀ b e, e ∈ parts b ↔ tag e = b)
    (xs : List E) (hn : xs.Nodup) (ha : ∀ e, e ∈ xs) :
    ∃ bs : List B, bs.Nodup ∧ (∀ b, b ∈ bs ↔ ∃ e, tag e = b) ∧
      Improves d (bs.flatMap parts) xs := by
  have he : Block.word (xs.map (Block.single tag)) = xs := by
    simp [Block.word,List.flatMap_map,Block.single]
  obtain ⟨cs,hc,hp⟩ := Block.collect hs _ (he.symm ▸ hn : (Block.word (xs.map (Block.single tag))).Nodup)
  rw [he] at hp
  have find (e : E) : ∃ u ∈ cs, e ∈ u.items := List.mem_flatMap.mp (hp.perm.mem_iff.mpr (ha e))
  refine ⟨cs.map Block.key,hc,?_,Improves.trans d (Block.realize hs parts cs ?_
    (hp.perm.nodup_iff.mpr hn)) hp⟩
  · intro b
    constructor
    · intro hb
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ u.run.nonempty
      exact ⟨x,u.run.same x hx⟩
    rintro ⟨e,rfl⟩
    obtain ⟨u,hu,he⟩ := find e
    exact List.mem_map.mpr ⟨u,hu,(u.run.same e he).symm⟩
  intro u hu
  have hd' : u.items.Nodup := by
    obtain ⟨p,q,rfl⟩ := List.append_of_mem hu
    have h := hp.perm.nodup_iff.mpr hn
    simp only [Block.word,List.flatMap_append,List.flatMap_cons] at h
    exact h.of_append_right.of_append_left
  apply (List.perm_ext_iff_of_nodup (hd _) hd').mpr
  intro e
  rw [hf]
  refine ⟨fun he => ?_,u.run.same e⟩
  obtain ⟨v,hv,hev⟩ := find e
  rwa [Block.unique hc hu hv (he.symm.trans (v.run.same e hev))]

end Applications.Matroid.CutBlocks
