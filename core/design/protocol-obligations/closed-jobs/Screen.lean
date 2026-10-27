import ClosedJobs

open Vive Concurrent ClosedJobs

structure Counts where
  nodes : Nat := 0
  finished : Nat := 0
  stranded : Nat := 0
  failed : Nat := 0
  exhausted : Nat := 0
  deriving Repr

private def add (x y : Counts) : Counts :=
  ⟨x.nodes+y.nodes, x.finished+y.finished, x.stranded+y.stranded,
    x.failed+y.failed, x.exhausted+y.exhausted⟩

/-- Count the complete scheduler tree, even when the checker can refuse early. -/
def explore (n id : Nat) : Nat → World Nat → Counts
  | 0, w => if terminal n id w then ⟨1,1,0,0,0⟩ else ⟨1,0,0,0,1⟩
  | fuel+1, w => Id.run do
    if terminal n id w then return ⟨1,1,0,0,0⟩
    let enabled := (List.range n).filter (ready w)
    if enabled.isEmpty then return ⟨1,0,1,0,0⟩
    return enabled.foldl (fun counts a => add counts (match tick w (.run a) with
      | .error _ => ⟨1,0,0,1,0⟩
      | .ok next => explore n id fuel next)) ⟨1,0,0,0,0⟩

def handoff : Transfer.Jobs 1 := [[.send 5 0], [.receive 5 0,.release 0]]
def relay (lastBox : Nat) : Transfer.Jobs 1 :=
  [[.send 5 0,.receive 6 0,.send lastBox 0], [.receive 5 0,.send 6 0],
    [.receive lastBox 0,.release 0]]

def main (argv : List String) : IO UInt32 := do
  let [shape, count, number] := argv | throw <| IO.userError "SHAPE SPECTATORS ID"
  let some k := count.toNat? | throw <| IO.userError "invalid spectator count"
  let some id := number.toNat? | throw <| IO.userError "invalid resource ID"
  let base ← match shape with
    | "handoff" => pure handoff
    | "race" => pure (relay 5)
    | "distinct" => pure (relay 7)
    | _ => throw <| IO.userError "unknown shape"
  let jobs := base ++ List.replicate k []
  let result ← IO.mkRef false
  let start ← IO.monoNanosNow
  result.set (closedAt id jobs)
  let stop ← IO.monoNanosNow
  let accepted ← result.get
  let c := explore jobs.length id (jobBudget jobs) (Transfer.workers [id] jobs)
  IO.println s!"{shape}\t{k}\t{id}\t{jobs.length}\t{jobBudget jobs}\t{accepted}\t{stop-start}\t{c.nodes}\t{c.finished}\t{c.stranded}\t{c.failed}\t{c.exhausted}"
  return if accepted == (c.stranded+c.failed+c.exhausted == 0 && c.finished > 0) then 0 else 1
