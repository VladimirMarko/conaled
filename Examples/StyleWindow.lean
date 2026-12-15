import Applications.Incremental.Partition
import Examples.StyleFraming

namespace StyleRepair.TextEdit.Window
open Incremental.Cursor Incremental.Splice Linked

def measure : Layout Line Unit := ⟨fun l => l.text.utf8ByteSize + 1, fun _ => []⟩
abbrev Rows := Index measure

structure File where
  scope : Binding
  body : Rows

def File.source (f : File) : Source := ⟨f.scope, f.body.rows⟩
def File.size (f : File) := 2 + f.body.val.info.width

def record (s : String) : Bytes := bytes s ++ [10]

theorem size_rows (ls : List Line) : (encodeRows ls).length = extent measure ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [encodeRows, List.length_append, List.length_cons, ih, extent]
    change l.text.toByteArray.data.toList.length + _ = l.text.utf8ByteSize + 1 + _
    rw [Array.length_toList]
    change l.text.utf8ByteSize + _ = _
    omega

theorem header_width (e : Binding) : (bytes (header e)).length = 1 := by
  match e with
  | none | some false | some true => rfl

theorem File.size_eq (f : File) : f.size = f.source.encode.length := by
  simp only [File.size, File.source, Source.encode, List.length_append, header_width,
    List.length_cons, size_rows, Index.rows, f.body.property.correct.width]
  omega

structure Cut where
  head : Bytes
  left : Rows
  before : Bytes
  after : Bytes
  right : Rows
  visits : Nat
  copies : Nat

/-- Split through the record at k, including its LF even when k points to
the record's first byte. At EOF there is no record. -/
def splitAtByte (f : File) (k : Nat) : Cut :=
  let h := record (header f.scope)
  if k < 2 then ⟨[], .nil, h.take k, h.drop k, f.body, 0, 0⟩
  else if ok : k - 2 < f.body.val.info.width then
    let p := f.body.divide (k - 2) ok
    let b := record p.val.item.text
    ⟨h, ⟨_,p.property.1.left⟩, b.take p.val.offset, b.drop p.val.offset,
      ⟨_,p.property.1.right⟩, p.val.visits, p.val.copies⟩
  else ⟨h, f.body, [], [], .nil, 0, 0⟩

def Cut.pre (c : Cut) := c.head ++ encodeRows c.left.rows ++ c.before
def Cut.post (c : Cut) := c.after ++ encodeRows c.right.rows

structure Frame (f : File) (k : Nat) (c : Cut) : Prop where
  text : f.source.encode = c.pre ++ c.post
  pos : c.pre.length = k
  head : c.head = record (header f.scope) ∨ (c.head = [] ∧ c.left.rows = [])
  tail : (∃ bs, c.after = bs ++ [10]) ∨ (c.after = [] ∧ c.right.rows = [])
  left : Clean c.left.rows
  right : Clean c.right.rows
  cost : c.visits ≤ f.body.val.height

private theorem ends_lf {s : String} {k : Nat} (h : k ≤ (bytes s).length) :
    ∃ bs, (record s).drop k = bs ++ [10] :=
  ⟨_, List.drop_append_of_le_length h⟩

theorem frame (f : File) (ok : Clean f.body.rows) (k : Nat) (le : k ≤ f.size) :
    Frame f k (splitAtByte f k) := by
  unfold splitAtByte
  dsimp only
  split
  · rename_i lt
    refine ⟨?_, ?_, .inr ⟨rfl,rfl⟩, .inl (ends_lf (by rw [header_width]; omega)),
      by simp [Clean], ok, Nat.zero_le _⟩
    · simp only [File.source, Source.encode, Cut.pre, Cut.post, Index.rows_nil, encodeRows,
        List.nil_append, ← List.append_assoc, List.take_append_drop]
      simp [record]
    · simp [Cut.pre, encodeRows, record, header_width, Nat.min_eq_left (show k ≤ 2 by omega)]
  split
  · rename_i ge lt
    let p := f.body.divide (k-2) lt
    have spec := p.property.1
    have rows : f.body.rows = p.val.left.items ++ p.val.item :: p.val.right.items := spec.rows
    rw [rows] at ok
    simp only [Clean, List.mem_append, List.mem_cons, or_imp, forall_and] at ok
    have bound : p.val.offset ≤ (bytes p.val.item.text).length := by
      simp only [bytes, Array.length_toList]
      exact Nat.le_of_lt_succ spec.inside
    refine ⟨?_, ?_, .inl rfl, .inl (ends_lf bound), ok.1, ok.2.2, spec.cost⟩
    · simp only [File.source, spec.rows, Source.encode, encode_append, encodeRows,
        Cut.pre, Cut.post, Index.rows, ← List.append_assoc]
      rw [List.append_assoc _ (List.take ..), List.take_append_drop]
      simp [record]
      rfl
    · simp only [Cut.pre, Index.rows, List.length_append, List.length_take, size_rows]
      have pos := spec.position
      unfold p at pos bound
      simp only [record, List.length_append, List.length_singleton, header_width]
      omega
  · refine ⟨?_, ?_, .inl rfl, .inr ⟨rfl,rfl⟩, ok, by simp [Clean], Nat.zero_le _⟩
    · simp [File.source, Source.encode, Cut.pre, Cut.post, record, encodeRows]
    · unfold File.size at le
      simp [Cut.pre, record, header_width, size_rows, Index.rows, ← f.body.property.correct.width]
      omega

private theorem bytes_append (s t : String) : bytes (s ++ t) = bytes s ++ bytes t := by
  simp [bytes]

private theorem rendered (d : Source) : ∃ s, bytes s = d.encode := by
  have rows (ls : List Line) : ∃ s, bytes s = encodeRows ls := by
    induction ls with
    | nil => exact ⟨"", rfl⟩
    | cons l ls ih =>
      obtain ⟨s, hs⟩ := ih
      refine ⟨l.text ++ ("\n" ++ s), ?_⟩
      rw [bytes_append, bytes_append, hs]
      rfl
  obtain ⟨s, hs⟩ := rows d.rows
  refine ⟨header d.scope ++ ("\n" ++ s), ?_⟩
  rw [bytes_append, bytes_append, hs]
  rfl

def firstByte : Bytes → Bool
  | [] => true
  | b :: _ => decide b.IsUTF8FirstByte

variable {f : File} {k : Nat} {c : Cut}

theorem Frame.take (h : Frame f k c) : f.source.encode.take k = c.pre := by
  rw [h.text, ← h.pos, List.take_left]

theorem Frame.drop (h : Frame f k c) : f.source.encode.drop k = c.post := by
  rw [h.text, ← h.pos, List.drop_left]

theorem Frame.boundary_eq (h : Frame f k c) :
    (decode (f.source.encode.take k)).isSome = firstByte c.after ∧
    (decode (f.source.encode.drop k)).isSome = firstByte c.after := by
  obtain ⟨s, hs⟩ := rendered f.source
  have b := boundary s k (by rw [hs, h.text, ← h.pos]; simp)
  rw [hs] at b
  suffices q : AtCut f.source.encode k ↔ firstByte c.after by
    exact ⟨Bool.eq_iff_iff.mpr (b.1.trans q), Bool.eq_iff_iff.mpr (b.2.trans q)⟩
  rw [h.text, ← h.pos]
  rcases h.tail with ⟨bs, e⟩ | ⟨e,r⟩
  · cases bs <;> simp [Cut.post, e, AtCut, firstByte, List.getElem_append_right]
  · simp [Cut.post, e, r, encodeRows, AtCut, firstByte]

def fragment (a b : Cut) (paste : Bytes) :=
  a.head ++ (a.before ++ (paste ++ b.after))

def assemble (a b : Cut) (d : Source) : File :=
  ⟨d.scope, (a.left.append (.build d.rows)).append b.right⟩

private theorem prefix_eq (h : Frame f k c) (more : Bytes) :
    recognize (c.pre ++ more) =
      (recognize (c.head ++ (c.before ++ more))).map
        fun d => { d with rows := c.left.rows ++ d.rows } := by
  rcases h.head with eq | ⟨eq, nil⟩
  · simpa [Cut.pre, eq, record] using front f.scope _ h.left (c.before ++ more)
  · simp [Cut.pre, nil, encodeRows]

private theorem suffix_eq (h : Frame f k c) (more : Bytes) :
    recognize (more ++ c.post) =
      (recognize (more ++ c.after)).map fun d => { d with rows := d.rows ++ c.right.rows } := by
  rcases h.tail with ⟨bs, e⟩ | ⟨e,r⟩
  · simpa [Cut.post, e] using framed (more ++ bs) _ h.right
  · simp [Cut.post, r, encodeRows]

theorem recognize_eq {e : Edit UInt8} {a b : Cut}
    (ha : Frame f e.start a) (hb : Frame f (e.start + e.count) b) :
    recognize (splice f.source.encode e) =
      ((recognize (fragment a b e.insert)).map (assemble a b)).map File.source := by
  rw [splice_eq, Edit.replace, ha.take, hb.drop, ← List.append_assoc, suffix_eq hb,
    List.append_assoc, prefix_eq ha]
  simp [Option.map_map, Function.comp_def, fragment, assemble, File.source]

/-- The assembly choice cannot affect byte checks or recognition. -/
def localParse (a b : Cut) (paste : Bytes)
    (joinRows : Cut → Cut → Source → File := assemble) : Option File :=
  if firstByte a.after && firstByte b.after && (decode paste).isSome then
    (recognize (fragment a b paste)).map (joinRows a b)
  else none

def reparse (f : File) (e : Edit UInt8)
    (joinRows : Cut → Cut → Source → File := assemble) : Option File :=
  if e.start + e.count ≤ f.size then
    localParse (splitAtByte f e.start) (splitAtByte f (e.start + e.count)) e.insert joinRows
  else none

theorem reparse_eq (ok : Clean f.body.rows) (e : Edit UInt8) :
    (reparse f e).map File.source =
      if cuts f.source.encode e then recognize (splice f.source.encode e) else none := by
  unfold reparse cuts
  rw [← f.size_eq]
  split
  · rename_i le
    have ha := frame f ok e.start (by omega)
    have hb := frame f ok (e.start + e.count) le
    rw [ha.boundary_eq.1, hb.boundary_eq.2, recognize_eq ha hb]
    simp only [le, decide_true, Bool.true_and, localParse]
    split <;> rfl
  · rename_i gt
    simp [gt]

end StyleRepair.TextEdit.Window
