import ProofExamples

open ReverseMath.Monitor.Restricted.File

def main : List String → IO UInt32
  | ["export", path] => do
    let handle ← IO.FS.Handle.mk path .writeNew
    handle.write ⟨demonstration.encode.toArray⟩
    return 0
  | ["check", path] => do
    let raw ← IO.FS.readBinFile path
    match check request raw.data.toList with
    | .ok _ =>
      IO.println "Accepted induction (or) and two-member existence."
      return 0
    | .error fault =>
      IO.eprintln s!"Rejected {repr fault}"
      return 1
  | _ => do
    IO.eprintln "usage: export PATH | check PATH"
    return 2
