import Examples.StyleTextEdit

/-! Local UTF-8 cuts and complete LF records for the exact style recognizer. -/
namespace StyleRepair.TextEdit.Window

private theorem decode_valid (bs : Bytes) : (decode bs).isSome ↔ (ByteArray.mk bs.toArray).IsValidUTF8 := by
  unfold decode String.fromUTF8?
  split <;> simp_all

private theorem decode_extract (b : ByteArray) (i j : Nat) :
    (b.extract i j).IsValidUTF8 ↔ (decode ((b.data.toList.drop i).take (j-i))).isSome := by
  rw [decode_valid, show ByteArray.mk (((b.data.toList.drop i).take (j-i)).toArray) = b.extract i j from by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [List.extract_eq_take_drop]]

def AtCut (bs : Bytes) (i : Nat) : Prop :=
  i = bs.length ∨ ∃ h : i < bs.length, bs[i].IsUTF8FirstByte

theorem boundary (s : String) (i : Nat) (h : i ≤ (bytes s).length) :
    ((decode ((bytes s).take i)).isSome ↔ AtCut (bytes s) i) ∧
    ((decode ((bytes s).drop i)).isSome ↔ AtCut (bytes s) i) := by
  have le : (⟨i⟩ : String.Pos.Raw) ≤ s.rawEndPos := by
    simpa [String.Pos.Raw.le_iff, bytes] using h
  have q : String.Pos.Raw.IsValid s ⟨i⟩ ↔ AtCut (bytes s) i := by
    rw [String.Pos.Raw.isValid_iff_isUTF8FirstByte]
    simp [String.Pos.Raw.ext_iff, String.Pos.Raw.lt_iff, String.getUTF8Byte, bytes, AtCut]
    rfl
  constructor
  · rw [← q, String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero, and_iff_right le, decode_extract]
    simp [bytes]
  · rw [← q, String.Pos.Raw.isValid_iff_isValidUTF8_extract_utf8ByteSize, and_iff_right le, decode_extract]
    simp [bytes, List.take_of_length_le]

private theorem bare (bs : Bytes) : ∀ xs ∈ bs.splitOn 10, (10 : UInt8) ∉ xs := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    by_cases e : b = 10
    · simp [e]; exact ih
    · simp only [beq_iff_eq, ite_eq_right e]
      cases h : bs.splitOn 10 with
      | nil => simp
      | cons x xs =>
        rw [h] at ih
        simp [List.modifyHead,Ne.symm e] at ih ⊢
        exact ih

theorem decode_some {bs : Bytes} {s : String} :
    decode bs = some s ↔ bytes s = bs := by
  constructor
  · unfold decode String.fromUTF8?
    split
    · intro h
      cases h
      simp [bytes, String.fromUTF8]
    · simp
  · rintro rfl
    unfold decode bytes String.fromUTF8?
    have he : (ByteArray.mk s.toByteArray.data.toList.toArray) = s.toByteArray := by
      simp
    rw [he, dite_eq_left s.isValidUTF8]
    rfl

theorem readback (chunks : List Bytes) (xs : List Line) :
    chunks.mapM (fun b => (decode b).bind parse) = some xs ↔
      chunks = xs.map (fun x => bytes x.text) := by
  induction chunks generalizing xs with
  | nil => cases xs <;> simp
  | cons b bs ih =>
    have row (x : Line) : (decode b).bind parse = some x ↔ b = bytes x.text := by
      constructor
      · intro h
        obtain ⟨s, hs, hx⟩ := Option.bind_eq_some_iff.mp h
        rw [text_parse hx,decode_some.mp hs]
      · rintro rfl
        rw [decode_some.mpr rfl, Option.bind_some, parse_text]
    cases xs with
    | nil => simp [List.mapM_cons, bind, pure, Option.bind_eq_some_iff]
    | cons x xs => simp [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, ih, row]

def Clean (xs : List Line) : Prop := ∀ x ∈ xs, (10 : UInt8) ∉ bytes x.text

theorem unravel (xs : List Line) (h : Clean xs) (bs : Bytes) :
    (encodeRows xs ++ bs).splitOn 10 = xs.map (fun x => bytes x.text) ++ bs.splitOn 10 := by
  induction xs with
  | nil => simp [encodeRows]
  | cons x xs ih =>
    simp [Clean] at h
    simp [encodeRows, List.splitOn_append_cons_self_of_not_mem h.1, ih h.2]

/-- A comment containing LF cannot belong to a recognized row. -/
theorem canonical {bs : Bytes} {d : Source} :
    recognize bs = some d ↔ d.encode = bs ∧ Clean d.rows := by
  constructor
  · intro h
    refine ⟨encode_recognize h, ?_⟩
    have hp := (Option.filter_eq_some_iff.mp h).1
    unfold parseRows at hp
    cases hs : bs.splitOn 10 with
    | nil => exact absurd hs (List.splitOn_ne_nil _ _)
    | cons x xs =>
      rw [hs] at hp
      simp [bind, pure, Option.bind_eq_some_iff] at hp
      obtain ⟨e, _, ls, hls, rfl⟩ := hp
      have hb := bare bs
      rw [hs] at hb
      intro x hx
      apply hb
      apply List.mem_cons_of_mem
      apply List.mem_of_mem_dropLast
      rw [(readback xs.dropLast ls).mp hls]
      exact List.mem_map_of_mem hx
  · rintro ⟨rfl, h⟩
    rw [recognize, Option.filter_eq_some_iff]
    refine ⟨?_, by simp⟩
    have head : 10 ∉ bytes (Linked.header d.scope) := by
      match d.scope with
      | none | some true | some false => decide
    have he : parseHeader (bytes (Linked.header d.scope)) = some d.scope := by
      match d.scope with
      | none | some true | some false => rfl
    have hs := unravel d.rows h []
    simp at hs
    unfold parseRows Source.encode
    rw [List.splitOn_append_cons_self_of_not_mem head, hs]
    simp only [he, bind, pure, Option.bind_some, List.dropLast_concat]
    rw [(readback _ d.rows).mpr rfl]
    rfl

theorem encode_append (xs ys : List Line) :
    encodeRows (xs ++ ys) = encodeRows xs ++ encodeRows ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeRows, ih]

/-- A preserved LF separates even a malformed window from a clean suffix. -/
theorem framed (raw : Bytes) (rs : List Line) (hr : Clean rs) :
    recognize (raw ++ 10 :: encodeRows rs) =
      (recognize (raw ++ [10])).map (fun d => {d with rows := d.rows ++ rs}) := by
  have he := unravel rs hr []
  simp at he
  have hsplit := List.splitOn_ne_nil 10 raw
  generalize hx : raw.splitOn 10 = bits at hsplit
  cases bits with
  | nil => contradiction
  | cons z zs =>
    simp only [recognize, parseRows, List.splitOn_append_cons_self, hx, he, List.splitOn_nil,
      List.cons_append, ← List.append_assoc, List.dropLast_concat, List.mapM_append,
      (readback _ rs).mpr rfl, bind, Option.bind_some, pure]
    cases parseHeader z with
    | none => rfl
    | some e =>
      cases zs.mapM (fun row => (decode row).bind parse) with
      | none => rfl
      | some ls =>
        have cancel (a b c : Bytes) : a ++ c = b ++ c ↔ a = b :=
          ⟨List.append_cancel_right, fun h => congrArg (· ++ c) h⟩
        have aux : bytes (Linked.header e) ++ 10 :: (encodeRows ls ++ encodeRows rs) =
            raw ++ 10 :: encodeRows rs ↔
            bytes (Linked.header e) ++ 10 :: encodeRows ls = raw ++ [10] := by
          have eq :=
            cancel (bytes (Linked.header e) ++ 10 :: encodeRows ls) (raw ++ [10]) (encodeRows rs)
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using eq
        simp [Option.filter, Source.encode, encode_append, aux]

/-- Peel complete unchanged rows behind an intact header. -/
theorem front (e : Linked.Binding) (ls : List Line) (hl : Clean ls) (raw : Bytes) :
    recognize (bytes (Linked.header e) ++ 10 :: (encodeRows ls ++ raw)) =
      (recognize (bytes (Linked.header e) ++ 10 :: raw)).map
        (fun d => {d with rows := ls ++ d.rows}) := by
  have head : 10 ∉ bytes (Linked.header e) := by
    match e with
    | none | some true | some false => decide
  have he : parseHeader (bytes (Linked.header e)) = some e := by
    match e with
    | none | some true | some false => rfl
  simp only [recognize, parseRows, List.splitOn_append_cons_self_of_not_mem head,
    he, unravel ls hl, List.dropLast_append_of_ne_nil (List.splitOn_ne_nil _ _),
    List.mapM_append, (readback _ ls).mpr rfl, bind, Option.bind_some, pure]
  cases (raw.splitOn 10).dropLast.mapM (fun row => (decode row).bind parse) with
  | none => rfl
  | some rs =>
    simp [Option.filter, Source.encode, encode_append]

end StyleRepair.TextEdit.Window
