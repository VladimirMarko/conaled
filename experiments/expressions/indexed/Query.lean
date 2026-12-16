import Probe
import Examples.WordChunks
import Applications.Incremental.WeightBuild

namespace ChunkTrial
open StackMachine.Wiring Applications.Parallel.PrefixDAG Incremental.Cursor LookupTrial
open ScopedSharing ScopedSharing.Fast

def last : (n : Nat) → Port n
  | 0 => .input 0
  | n+1 => .gate (Fin.last n)

def chain (double : Bool) : (n : Nat) → Network n
  | 0 => .empty
  | n+1 => .push (chain double n) (last n) (if double then last n else .input 1)

def grow : (n : Nat) → Network (2*n)
  | 0 => .empty
  | n+1 => by
    rw [Nat.mul_succ]
    exact .push (.push (grow n) (last (2*n)) (last (2*n))) (last (2*n+1)) (.input 1)

abbrev Sample := View Bool (Multiplicative Nat)

def sample (net : Network n) (x y : List Bool) : Sample :=
  let slots := fun i : Nat => if i = 0 then x else y
  let l := measureOf bit x
  let r := measureOf bit y
  let measures := fun i : Nat => if i = 0 then l else r
  ⟨n,last n,index measures net,slots,measures⟩

def depth (rows : Array Nat) : Port n → Nat
  | .gate j => rows[j.val]?.getD 0
  | _ => 0
/-- Fixed field tariff for an arena with three distinguished handles
(empty and two inputs). Cost counters included in the build vector only.
One bit per node for reach, always zero here. -/
def prices (v : Sample) (rows : Chunks.Rows) (copies : Nat) :=
  let count := rows.foldl (fun n z => max n z.tree.info.count) 1
  let width := rows.foldl (fun n z => max n z.tree.info.width)
    (max (v.cached 0).width (v.cached 1).width)
  let edge := bits (copies+2)
  let internal := copies * (2*edge + bits count + bits width + 1)
  let directory := (v.n+1)*edge
  let charges := rows.foldl (fun n z => n + bits z.calls + bits z.copies) 0
  (internal,directory,charges)


def expand (v : Sample) : Nat → {n : Nat} → Port n → List Bool → List Bool
  | _,_,.input i,t => v.chunks i ++ t
  | _,_,.one,t => t
  | 0,_,.gate _,t => t
  | k+1,_,.gate i,t => match v.table[i.val]? with
    | none => t
    | some z => if z.data.width = 0 then t else expand v k z.left (expand v k z.right t)

def review (name : String) (v : Sample) (points : List Nat) : IO Unit := do
  let w := fun i => (v.cached i).width
  let rows := Chunks.build w v.table v.n
  let r := Chunks.fetch w rows v.root
  let levels := v.table.foldl (fun a e =>
    a.push (1 + max (depth a e.left) (depth a e.right))) #[]
  let calls := rows.foldl (fun n z => n+z.calls) 0
  let copies := rows.foldl (fun n z => n+z.copies) 0
  let data := v.table.foldl (fun n e => n + bits e.data.width + bits e.data.total.toAdd) 0
  let flat := if r.info.count ≤ 4096 then
    some (Weight.build (Chunks.layout w) r.items) else none
  let mut visits := 0
  if let some t := flat then
    let (u,count) := Chunks.emit v.chunks r []
    visits := count
    unless u == (Chunks.emit v.chunks t []).1 && u.length == v.info.width &&
        u == expand v v.n v.root [] do
      throw (IO.userError "enumeration")
  let mut costs := []
  for i in points do
    let a := v.get i
    let b := Chunks.get v.chunks r i
    let c := flat.map fun t => Chunks.get v.chunks t i
    unless a.1 == b.1 && c.all (fun z => z.1 == b.1) do throw (IO.userError "read")
    let offset := (r.covering i).map (fun x => x.2.1 + 1)
    costs := (a.2,b.2,(c.map Prod.snd).getD 0,offset.getD 0) :: costs
  IO.println s!"{name} {v.n} {depth levels v.root} {v.info.width} {data} {calls} {copies} {r.info.count} {visits} {prices v rows copies} {costs.reverse}"

def run : IO Unit := do
  review "discard" (load discard [false] [true]) [0,1]
  review "left" (sample (chain false 512) [false] [true]) [0,256,512,513]
  review "chunk" (sample (chain false 64) (List.replicate 8192 false) [true])
    [0,8191,8192,8255]
  for k in [10,64,128] do
    review s!"double{k}" (sample (chain true k) [false] [true]) [0,2^k-1,2^k]
    review s!"empty{k}" (sample (chain true k) [] [true]) [0,1]
    review s!"grow{k}" (sample (grow k) [false] [true]) [0,2^k,2^(k+1)-2]
  for (tag,c) in [("fast",emitFast 16),("direct",ScopedSharing.emit false 16 nested)] do
    let n := extent 16 16
    let m := extent 16 15
    let points := [0,1,m-1,m,m+1,2*m,2*m+1,2*m+2,2^64,n/2,n-1,n,n+1]
    let old := (load c [false] [true]).rope
    for first in [false,true] do
      let v := load c [first] [!first]
      for i in points do
        unless (Chunks.get v.chunks old i).1 == (oracle 16 16 i).map (· != first) do
          throw (IO.userError "rebind")
      review s!"{tag}{first}" v points


end ChunkTrial

#eval ChunkTrial.run
