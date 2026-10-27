import Cached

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

inductive Method where
  | reference | reduced | cached

/-- Count both complete trees, even when an actual checker can refuse early. -/
def explore (method : Method) (keys : List Place) (n id : Nat) : Nat → World Nat → Counts
  | 0, w => if done w then ⟨1,1,0,0,0⟩ else ⟨1,0,0,0,1⟩
  | fuel+1, w => Id.run do
    let w := match method with | .cached => snapshot keys w | _ => w
    if done w then return ⟨1,1,0,0,0⟩
    let enabled := (List.range n).filter (match method with
      | .reference => ready w
      | .reduced | .cached => action w)
    if enabled.isEmpty then return ⟨1,0,1,0,0⟩
    return enabled.foldl (fun counts a => add counts (match tick w (.run a) with
      | .error _ => ⟨1,0,0,1,0⟩
      | .ok next => explore method keys n id fuel next)) ⟨1,0,0,0,0⟩
where done := match method with | .reference => terminal n id | .reduced | .cached => settled n id

def handoff : Transfer.Jobs 1 := [[.send 5 0], [.receive 5 0,.release 0]]
def relay (lastBox : Nat) : Transfer.Jobs 1 :=
  [[.send 5 0,.receive 6 0,.send lastBox 0], [.receive 5 0,.send 6 0],
    [.receive lastBox 0,.release 0]]

def chain (k : Nat) : Transfer.Jobs 1 :=
  [[.send 0 0]] ++ (List.range k).map (fun i => [.receive i 0,.send (i+1) 0]) ++
    [[.receive k 0,.release 0]]

/-- The coordinator waits for every worker. Any remaining receiver can take the next token. -/
def pool (k : Nat) : Transfer.Jobs 1 :=
  [(List.replicate k [.send 5 0,.receive 6 0]).flatten ++ [.release 0]] ++
    List.replicate k [.receive 5 0,.send 6 0]

private structure Tally where
  total : Nat := 0
  locallyChecked : Nat := 0
  completed : Nat := 0
  deriving Repr

private def auditOne (t : Tally) (jobs : Transfer.Jobs 1) : IO Tally := do
  let id := #[0,19,1000003][t.total % 3]!
  let raw := closedAt id jobs
  if ClosedJobs.check jobs != raw || checkCached jobs != raw then
    throw <| IO.userError s!"decision differs for {repr jobs} with ID {id}"
  return ⟨t.total+1,t.locallyChecked+(Transfer.checkJobs jobs).toNat,t.completed+raw.toNat⟩

private def audit : IO Unit := do
  let ops : List (Op (Fin 1)) := [.send 0 0,.send 1 0,.receive 0 0,.receive 1 0,.release 0]
  let codes := [[]] ++ ops.map ([·]) ++ ops.flatMap (fun x => ops.map (fun y => [x,y]))
  let mut tally : Tally := {}
  for a in codes do
    tally ← auditOne tally [a]
    for b in codes do
      tally ← auditOne tally [a,b]
      for c in codes do tally ← auditOne tally [a,b,c]
  IO.println s!"{tally.total}\t{tally.locallyChecked}\t{tally.completed}"

def main (argv : List String) : IO UInt32 := do
  if argv == ["audit"] then
    audit
    return 0
  let (arguments,decisionOnly) := match argv with
    | "decision" :: args => (args,true)
    | args => (args,false)
  let [name,shape,count,number] := arguments | throw <| IO.userError "METHOD SHAPE SIZE ID"
  let method ← match name with
    | "reference" => pure Method.reference
    | "reduced" => pure Method.reduced
    | "cached" => pure Method.cached
    | _ => throw <| IO.userError "unknown checker"
  let some k := count.toNat? | throw <| IO.userError "invalid size"
  let some id := number.toNat? | throw <| IO.userError "invalid resource ID"
  let jobs ← match shape with
    | "handoff" => pure (handoff ++ List.replicate k [])
    | "race" => pure (relay 5 ++ List.replicate k [])
    | "distinct" => pure (relay 7 ++ List.replicate k [])
    | "chain" => pure (chain k)
    | "pool" => pure (pool k)
    | _ => throw <| IO.userError "unknown shape"
  let result ← IO.mkRef false
  let start ← IO.monoNanosNow
  result.set (match method with
    | .reference => closedAt id jobs
    | .reduced => ClosedJobs.check jobs
    | .cached => checkCached jobs)
  let stop ← IO.monoNanosNow
  let accepted ← result.get
  if decisionOnly then
    IO.println s!"{name}\t{shape}\t{k}\t{id}\t{accepted}\t{stop-start}"
    return 0
  let c := explore method (usedPlaces jobs) jobs.length id (jobBudget jobs) (Transfer.workers [id] jobs)
  IO.println s!"{name}\t{shape}\t{k}\t{id}\t{jobs.length}\t{jobBudget jobs}\t{accepted}\t{stop-start}\t{c.nodes}\t{c.finished}\t{c.stranded}\t{c.failed}\t{c.exhausted}"
  return if accepted == (c.stranded+c.failed+c.exhausted == 0 && c.finished > 0) then 0 else 1
