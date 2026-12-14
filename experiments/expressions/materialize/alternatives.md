# Check the bytes once and share the reading

Independent alternatives assessment for #1024 at `455e9549af677441cb30d77261788f10cef1dd31`. Paths below are relative to that tree. The validator lives in `experiments/expressions/correspondence/`.

## Decision

Retain the independent deterministic reading, ordinary author route, structural reference checks and named execution theorem. The grammar already groups by a stack without search (`Reader.lean` lines 9–68). A producer's proposed groups save little discovery work here. First try a checked character representation with a separate literal comparison. Share the resulting reading across resolution and recognition. Test a witness that spells the same groups with explicit whitespace against that baseline. Measure the conversion to the **same** validator statement. A different tokenizer needs a bridge or an explicitly narrower result.

## Isolated evidence

I used `experiments/expressions/scope/words.forms` (6,486 bytes, SHA-256 `ff64e5406a712316f0fc4fd07c59a90bd592698b7bf2275f9c42751c1e9db8c1`). Python used the pinned `scripts/forms.py` to propose 58 top-level forms. I flattened each tree with explicit parentheses, split the original on the ASCII words and parentheses to recover the intervening gaps, attached each gap to the following token and attached EOF space to the final chunk. Reassembly gave the exact input. The largest chunk contained 481 characters.

* I tested a forged split of the first `nilIndex` (byte offset 89) into `nil` and `Index` with an empty gap. Reassembly still gave the same bytes. Checking for a nonempty gap between adjacent identifier tokens rejected the proposal. This is a lexical counterexample to checking concatenation alone. I did not test downstream acceptance of the forged import.
* The 2,119 tokens comprise 1,103 words and 508 pairs of parentheses. The 2,120 gaps contain 1,242 bytes in just seven distinct strings including the empty string. A tree with one small gap code per position can avoid independent token offsets and a second list of all delimiters. Check the vocabulary of gaps too. Those counts describe this input only.

I tried #970's `literal_text` (`Examples/CharacterSource.lean`) on the exact file in a private directory with prebuilt imports, Lean 4.35.0, `lean -j1 -EhasSorry -Dprofiler=true ./Probe.lean`, default Lean budgets, 45 s process bound. The following is the shape of the successful generated test. The omitted data were the JSON string literal for the entire file and Python's representation of the list of 58 character lists, which gives valid Lean literals here.

```lean
import Examples.CharacterSource
open SquareKit.FiniteTheory.Script
theorem decode (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  unfold String.fromUTF8?
  rw [String.toUTF8_eq_toByteArray, dite_eq_left s.isValidUTF8]
  rfl

def input := include_str "words.forms"
-- Insert noncomputable def chunks and def saved here.
theorem here : input = saved := by literal_text
theorem whole : saved = String.ofList chunks.flatten := by literal_text
theorem byChunks : String.fromUTF8? input.toUTF8 = some (String.ofList chunks.flatten) := by
  rw [decode, here, whole]
```

The 39,841-byte module passed, with cumulative profiler type checking of 89 ms and import of 882 ms. The axiom list was propext, Classical.choice and Quot.sound. Prepending space, tab, CR and LF to the independent input failed at `here`. Comparing directly against `String.ofList chunks.flatten` passed on the original (33,181 source bytes, 86.1 ms type checking). I stopped its stale control after 16 seconds with no verdict. Comparing the original directly to `String.join` of 58 literal strings used only 7,314 source bytes, but I stopped that attempt at 17 seconds with process RSS already 9,959,824 KiB. These are single observations, with early stops to bound private work. They establish neither a resource limit nor a speed ranking for entire validators.

This proves a decoding equation for the UTF-8 encoding of an independently included **string**. The file's raw bytes still need an independent binary capture and comparison to that encoding, or a stated host guarantee. Neither a post-check file identity nor a reading follows from this test. The direct shortcut through `String.toList_ofList` used by #970 does not apply immediately to `Reader.tokenize`, which runs string replacements first.

## How to compare the two routes

For the proposed witness, render the grouped tree with the checked gaps, letter and alphanumeric rules and complete consumption above. Prove by induction on groups with arbitrary remaining tokens and outer stack that their spelled tokens push exactly the claimed forms. A separate lexical lemma must recover those tokens from the rendered characters, including separator maximality. Run the same `readEntry` and declaration guard. Alternatively share a character scanner across both routes, proving the witness implies scanner success. Document any unbridged change from #1021, including its pattern strings in `Variant.recognizes`. An alternative parser with no agreement proof cannot discharge the old `check` equation merely by agreeing on printed results.

For either route, factor a result about finite snapshots. In `Source.lean` lines 155–215, only the 57 requested imports need base lookups. Live lookups also need the 53 declarations. Prove by induction over entries, generalizing the prefix, that agreement on these lookups preserves `firstError`. Reuse installed record capture from `Examples/GraphTranslationValidation.lean` lines 164–199, independently capturing the reference side. Keep full supported definition records. For imported theorems only, `pinned` reads the kind and ConstantVal, so replacing the proof field preserves this test by cases. Label such a projection explicitly. For authored proofs keep the ordered syntax, including every occurrence under binders. An equal proof of the proposition loses the choice at `reads` (words lines 84–85). No extra proof field is needed to establish reference uniqueness given `Reflects.unique`.

Prove `check base live bytes = .ok ⟨selected, 53⟩` for the actual client and use `Client.correspondence` with reflexivity on the tag. A variant change should break this equation independently of lowering. Reuse the existing wrong-slot, import and proof controls in `replay.sh`. In particular compare stale evidence against the neighboring accepted chain proof and freshly captured evidence against that same file. Whitespace can preserve recognition while invalidating `here`. Test a hidden dependency by changing `binaryMeaning` behind unchanged `binaryRun` and `binaryValue` (`Examples/ScopeLibrary.lean`). Try an extra identity application first and check that the helper record actually changes and both wrappers' complete records stay fixed. The direct lookup theorem permits that change. Pin or separately check the remaining closure. A definitionally equal change may also preserve the client's execution proof.

Report generation, object size, checking, first use and subsequent use separately. Prepared evidence can share proof work only after rechecking the corresponding inputs. This follows #489's split between evidence presentation and observations, leaves environment capture and installed artifact association explicit for #481, and supplies no new callable backend for #907.

I saw the shared brief, inherited coordination messages and published #1021 assessments. I did not consult parallel drafts. The lexical checks used Python, the decoding probe used Lean, and the proposed bridges, snapshot lemma and environment control remain untested here. I ran no shared build or audit.
