import ProofCheck

/-! Independent byte example, witness alternatives and one-field failures. -/
namespace ReverseMath.Monitor.Restricted.File
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

def demonstration : Report :=
  ⟨false, .join .identity (.choose 7 9 (by decide) true)⟩

def sample : Bytes :=
  [82,1,1,1,0, 10,0, 11,7,9,7,9,1,21,22,21,22,23,24,25,9,25,7,26,0, 12,13, 33,30,32]

def request := Goal.both (.inductionOf false) .members

theorem exported : decode sample = .ok demonstration := (decode_iff _ _).mpr rfl

example : ∃ d, check request sample = .ok d :=
  (check_iff _ _).mpr ⟨demonstration, rfl, rfl⟩

example (B : Model.{0}) [RCA₀ B] : B.Models request.sentence := (sound exported).2.2 B

example : check (.both .members (.inductionOf false)) sample = .error .wrongTarget := by rfl

/-- Variation in names changes the file and leaves the arithmetic derivation intact. -/
theorem rename (x y : UInt8) (h : x ≠ y) :
    let r : Report := ⟨false, .join .identity (.choose x y h true)⟩
    decode r.encode = .ok r ∧ r.proof = demonstration.proof :=
  ⟨(decode_iff _ _).mpr rfl, rfl⟩

example : decode [82,1,1,1,0,10,0,11,2,3,2,3,1,21,22,21,22,23,24,25,3,25,2,26,0,
    12,13,33,30,32] = .ok ⟨false, .join .identity (.choose 2 3 (by decide) true)⟩ := rfl

/-- A different tree, matrix and bounded witness. -/
example : ∃ d, check (.both .members (.both (.inductionOf true) .members))
    [82,1,1,1,1,11,9,7,9,7,0,20,20,23,24,25,7,25,9,26,1,10,1,
     11,9,7,9,7,0,20,20,23,24,25,7,25,9,26,1,12,12,13,33,32,33,31,32] = .ok d :=
  (check_iff _ _).mpr ⟨⟨true, .join (.choose 9 7 (by decide) false)
    (.join .identity (.choose 9 7 (by decide) false))⟩, rfl, rfl⟩

example : decode (sample.set 9 7) = .error .capture := rfl
example : decode (sample.set 10 8) = .error .scope := rfl
example : decode (sample.set 10 9) = .error .wrongName := rfl
example : decode ((sample.set 10 9).set 11 7) = .error .wrongName := rfl
example : decode (sample.set 6 1) = .error .badScheme := rfl
example : decode (sample.set 2 0) = .error .badScheme := rfl
example : decode (sample.set 12 2) = .error .unbounded := rfl
example : decode (sample.set 12 0) = .error .badPremise := rfl
example : decode (sample.set 18 23) = .error .badRule := rfl
example : decode (sample.set 25 27) = .error .unsupported := rfl
example : decode (sample.set 28 31) = .error .wrongTarget := rfl
example : decode (sample.take 26) = .error .truncated := rfl
example : decode (sample ++ [13]) = .error .wrongTarget := rfl

end ReverseMath.Monitor.Restricted.File
