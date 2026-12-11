-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Native
import Vive.Core.Reference.Machine

open Lean Vive.Core Vive.Core.Reference Vive.Core.Loops

private inductive Word where
  | lit (value : UInt64)
  | affine (slot : Nat) (scale offset : UInt64)
  | loaded (pc : Nat)
  | term (op : String) (a b : Word)
  deriving BEq, Inhabited

private abbrev Env := Array (Option Word)

private def plus (a b : Word) : Word := match a,b with
  | .lit x,.lit y => .lit (x+y)
  | .affine i s t,.lit k | .lit k,.affine i s t => .affine i s (t+k)
  | _,_ => .term "add" a b

private def times (a b : Word) : Word := match a,b with
  | .lit x,.lit y => .lit (x*y)
  | .affine i s t,.lit k | .lit k,.affine i s t => .affine i (s*k) (t*k)
  | _,_ => .term "mul" a b

private def binary (op : Bin) (a b : Word) : Except String Word :=
  match op with
  | .add => pure (plus a b)
  | .mul => pure (times a b)
  | .xor => pure (.term "xor" a b)
  | .band => pure (.term "and" a b)
  | .bor => pure (.term "or" a b)
  | _ => throw "unmodeled word operation"

private def concrete (input : Nat → UInt64) : Word → Except String UInt64
  | .lit value => pure value
  | .affine i scale offset => pure (input i * scale + offset)
  | .loaded i => pure (input i)
  | .term op a b => do
    let x ← concrete input a
    let y ← concrete input b
    match op with
    | "add" => pure (x+y)
    | "mul" => pure (x*y)
    | "xor" => pure (x^^^y)
    | "and" => pure (x&&&y)
    | "or" => pure (x|||y)
    | _ => throw "unknown symbolic operator"

/-- Ground the independent symbolic representation in the checked word semantics. -/
private def operationControls : Except String Unit := do
  let last : UInt64 := 0xffffffffffffffff
  for op in ([.add,.mul,.xor,.band,.bor] : List Bin) do
    for (x,y) in ([(0,0),(1,2),(3,5),(last,2),(last,last)] : List (UInt64 × UInt64)) do
      let input := fun i => if i == 0 then x else y
      let result := op.eval x y
      for (a,b) in [(Word.lit x,.affine 1 1 0),(.affine 0 1 0,.lit y),(.affine 0 1 0,.affine 1 1 0)] do
        unless (← concrete input (← binary op a b)) == result do
          throw s!"symbolic operator disagrees with checked semantics: {repr op}"

private def argument (env : Env) : Arg → Except String Word
  | .lit n => pure (.lit n)
  | .reg i => (env[i]?.join).elim (.error s!"unavailable word {i}") .ok

private def operand (env : Env) (words : Array Word) : Motion.Operand → Except String Word
  | .entry a => argument env a
  | .temp i => words[i]?.elim (.error s!"unavailable scratch {i}") .ok

private def initial (env : Env) (plan : Motion.Plan) : Except String (Array Word) := do
  let mut words := #[]
  for item in plan.items do
    let w ← match item.init with
      | .binary op a b => binary op (← operand env words a) (← operand env words b)
      | .linear a scale offset => pure (plus (times (← argument env a) (.lit scale)) (.lit offset))
      | _ => throw "unmodeled scratch initializer"
    words := words.push w
  return words

private def atHeader (p : CheckedProc) (r : Region) : Env :=
  p.decl.slots.toArray.zipIdx.map fun (slot,i) =>
    if slot.ty == .word && p.occupiedAt r.header i then some (.affine i 1 0) else none

private inductive Anticipation where
  | originalSite | total | allPaths
  | exitBypass | avoidingCycle | unknownCall | changedOperand | unsupported | budget

private def Anticipation.label : Anticipation → String
  | .originalSite => "original-site"
  | .total => "total"
  | .allPaths => "all-paths"
  | .exitBypass => "exit-bypass"
  | .avoidingCycle => "source-avoiding-cycle"
  | .unknownCall => "unknown-call-completion"
  | .changedOperand => "changed-operand-definition"
  | .unsupported => "unsupported"
  | .budget => "budget"

private inductive Visit where
  | enter (pc : Nat)
  | leave (pc : Nat)

/-- Follow the ordinary checked edges up to, but not through, the divide.
Only jumps, comparisons and transparent word writes are modeled. A write
to either input changes its reaching definition even if its value agrees.
An active DFS ancestor witnesses a cycle; a completed suffix at a diamond
does not. Calls need a completion argument, not just two continuations. -/
private def anticipate (p : CheckedProc) (anchor source : Nat) (budget := 128) : Anticipation := Id.run do
  let some (.step op ..) := p.code[source]? | return .unsupported
  if anchor >= p.code.size then return .unsupported
  if anchor == source then return .originalSite
  if !op.canTakeFailure then return .total
  let .divmod _ _ a b := op | return .unsupported
  for arg in [a,b] do
    if let .reg slot := arg then
      unless p.occupiedAt anchor slot do return .unsupported
  let mut work := [Visit.enter anchor]
  let mut active : Std.HashSet Nat := {}
  let mut complete : Std.HashSet Nat := {}
  for _ in [:budget] do
    let task :: rest := work | return .allPaths
    work := rest
    match task with
    | .leave pc =>
      active := active.erase pc
      complete := complete.insert pc
    | .enter pc =>
      if pc == source || complete.contains pc then continue
      if active.contains pc then return .avoidingCycle
      let some ins := p.code[pc]? | return .unsupported
      match ins with
      | .ret _ | .fault => return .exitBypass
      | .step (.call ..) .. => return .unknownCall
      | .step (.set dst _) .. | .step (.bin _ dst ..) .. =>
        if a == .reg dst || b == .reg dst then return .changedOperand
      | .jump _ | .step (.cmp ..) .. => pure ()
      | _ => return .unsupported
      active := active.insert pc
      work := ins.successors.map Visit.enter ++ .leave pc :: work
  return if work.isEmpty then .allPaths else .budget

/-- Anticipation is diagnostic evidence, not permission to move a refusal.
The selected plan must still pass the separate word availability/value checks. -/
private def Anticipation.placement : Anticipation → Except String Unit
  | .originalSite | .total => pure ()
  | other => throw s!"unproved placement of a fallible or unsupported operation: {other.label}"

private def placementMove (p : CheckedProc) (anchor source : Nat) : Except String Unit :=
  (anticipate p anchor source).placement

/-- Report what the validator found in each independently authored Core body;
the host driver owns the expected class and authorization for each control. -/
private def anticipationControls (program : Checked) : Except String Json := do
  let mut rows := []
  for name in ["div_guarded","div_cycle","div_call","div_changed","div_diamond","total_guarded"] do
    let p ← program.entry name
    let sites := p.code.toList.zipIdx.filterMap fun (ins,pc) =>
      if ins matches .step (.divmod ..) .. | .step (.bin .xor ..) .. then some pc else none
    let [source] := sites | throw s!"{name}: expected one candidate"
    if source == 0 then throw s!"{name}: missing proposed move"
    let row := fun (key : String) (anchor fuel : Nat) =>
      let result := anticipate p anchor source fuel
      (key, Json.mkObj [("class", toJson result.label), ("authorized", toJson result.placement.isOk)])
    rows := row name 0 128 :: rows
    if name == "div_guarded" then rows := row "same_site" source 128 :: rows
    if name == "div_diamond" then rows := row "exhausted_diamond" 0 1 :: rows
  return Json.mkObj rows

private def reachable (edges : Array (List Nat)) (entry : Nat) : Std.HashSet Nat := Id.run do
  let mut work := [entry]
  let mut seen : Std.HashSet Nat := {}
  while !work.isEmpty do
    let pc :: rest := work | break
    work := rest
    if !seen.contains pc then
      seen := seen.insert pc
      work := edges[pc]! ++ work
  return seen

private structure Cycle where
  members : Array Nat
  latches : Array Nat

/-- On the single-loop profile, take the intersection of forward and reverse
reachability from the header. Do not use optimizer membership to find paths. -/
private def checkedCycle (p : CheckedProc) (r : Region) : Except String Cycle := do
  unless p.code.size ≤ 128 && r.header < p.code.size && r.children.isEmpty do throw "unsupported motion region"
  let edges := p.code.map fun ins => (SSA.successors ins).map Prod.fst
  let mut reverse := Array.replicate edges.size ([] : List Nat)
  for (next,pc) in edges.toList.zipIdx do
    for dst in next do
      unless dst < edges.size do throw "checked edge out of range"
      reverse := reverse.modify dst (pc :: ·)
  let forward := reachable edges r.header
  let backward := reachable reverse r.header
  let members := (Array.range edges.size).filter fun i => forward.contains i && backward.contains i
  let latches := members.filter fun i => edges[i]!.contains r.header
  unless !latches.isEmpty && members.size == r.members.size && latches.size == r.latches.size &&
      members.all (fun i => r.contains i && r.members.contains i) && latches.all r.latches.contains do
    throw "selected region omits a checked loop member or backedge"
  return ⟨members,latches⟩

/-- Check scratch availability, totality, and that substitutions stay at the
original producing PC. -/
private def placement (p : CheckedProc) (r : Region) (plan : Motion.Plan) : Except String String := do
  unless p.code.size ≤ 128 && r.children.isEmpty && !plan.items.isEmpty && plan.items.size ≤ 8 &&
      plan.items.size == plan.positions.size do throw "unsupported motion region"
  for (ins,pc) in p.code.toList.zipIdx do
    if !r.contains pc then
      for (target,_) in SSA.successors ins do
        if r.contains target && target != r.header then throw "nonheader entry"
  for (item,i) in plan.items.toList.zipIdx do
    unless r.contains item.pc && plan.positions[item.pc]? == some i do throw "invalid scratch site"
    let .step (.bin op dst ..) .. := p.code[item.pc]! | throw "replacement is not a total word write"
    placementMove p r.header item.pc
    discard (binary op (.lit 0) (.lit 0))
    unless item.dst == dst do throw "scratch writes a different checked destination"
  discard (initial (atHeader p r) plan)
  let .step op yes no := p.code[r.header]! | throw "unmodeled entry gate"
  if (op matches .cmp ..) && (r.contains yes != r.contains no) then
    return "guarded"
  return "peeled"

private structure Edge where
  source : Nat
  target : Nat
  env : Env
  path : List Nat

private def outgoing (p : CheckedProc) (pc : Nat) (env : Env) : Except String (List (Nat × Env) × Option Word) := do
  let write := fun dst w => env.set! dst (some w)
  match p.code[pc]! with
  | .jump dst => return ([(dst,env)],none)
  | .step (.set dst a) yes _ => return ([(yes,write dst (← argument env a))],none)
  | .step (.bin op dst a b) yes _ =>
    let result ← binary op (← argument env a) (← argument env b)
    return ([(yes,write dst result)],some result)
  | .step (.cmp _ a b) yes no =>
    discard (argument env a); discard (argument env b)
    return ([(yes,env),(no,env)],none)
  | .step (.byteLoad dst _ idx _) yes no =>
    discard (argument env idx)
    return ([(yes,write dst (.loaded pc)),(no,env)],none)
  | _ => throw s!"unmodeled path instruction at {pc}"

/-- Compare checked word expressions at each replacement and re-establish the
scratch invariant on every syntactic completing edge. Acyclic one-lap paths
are enumerated independently of the selector's induction or form tables. -/
private def values (p : CheckedProc) (r : Region) (cycle : Cycle) (plan : Motion.Plan)
    (updates : Nat → UInt64 := fun _ => 1) : Except String (Nat × Nat) := do
  let start := atHeader p r
  let cache ← initial start plan
  let (edges,word) ← outgoing p r.header start
  unless word.isNone && (plan.at? r.header).isNone do throw "modeled header cannot be a substitution"
  let mut queue := edges.map fun (dst,env) => (⟨r.header,dst,env,[r.header]⟩ : Edge)
  let mut sites : Std.HashSet Nat := {}
  let mut backs : List Nat := []
  for _ in [:256] do
    let edge :: rest := queue | break
    queue := rest
    if !cycle.members.contains edge.target then continue
    if edge.target == r.header then
      if !backs.contains edge.source then backs := edge.source :: backs
      let next ← initial edge.env plan
      for (item,i) in plan.items.toList.zipIdx do
        let delta := updates edge.source * item.delta
        let advanced := if delta == 0 then cache[i]! else plus cache[i]! (.lit delta)
        unless next[i]! == advanced do throw s!"wrong recurrence on edge {edge.source} -> {r.header}"
      continue
    let pc := edge.target
    if edge.path.contains pc then throw "cyclic one-lap path"
    let (next,word) ← outgoing p pc edge.env
    if let some (i,_) := plan.at? pc then
      unless word == some cache[i]! do throw s!"wrong cached value at {pc}"
      sites := sites.insert i
    queue := next.map (fun (dst,env) => ⟨pc,dst,env,pc::edge.path⟩) ++ queue
  unless queue.isEmpty do throw "motion path budget"
  unless backs.length == cycle.latches.size && cycle.latches.all backs.contains && sites.size == plan.items.size do
    throw "incomplete scratch or backedge coverage"
  return (sites.size,backs.length)

private def expectError (topic start : String) (v : Except String α) : IO Unit := do
  match v with
  | .error e => unless e.startsWith start do throw (IO.userError s!"{topic}: unexpected rejection {e}")
  | .ok _ => throw (IO.userError s!"{topic}: accepted the mutant")

private def checkPlan (p : CheckedProc) (region : Region) (plan : Motion.Plan) : IO (String × Nat × Nat) := do
  let cycle ← IO.ofExcept (checkedCycle p region)
  let placementMode ← IO.ofExcept (placement p region plan)
  let (sites,edges) ← IO.ofExcept (values p region cycle plan)
  let some index := plan.items.findIdx? (fun row => row.init matches .binary .xor ..) |
    throw (IO.userError "missing XOR witness")
  let item := plan.items[index]!
  let .binary _ a b := item.init | throw (IO.userError "expected binary scratch")
  let wrongValue := {plan with items := plan.items.set! index {item with init := .binary .bor a b}}
  discard (IO.ofExcept (placement p region wrongValue))
  expectError "wrong word" "wrong cached value" (values p region cycle wrongValue)
  for latch in cycle.latches do
    for count in ([0,2] : List UInt64) do
      expectError "wrong update" "wrong recurrence" (values p region cycle plan (fun pc => if pc == latch then count else 1))
  return (placementMode,sites,edges)

private structure Case where
  bytes : List Nat
  start : UInt64
  x : UInt64
  y : UInt64
  mode : UInt64
  deriving FromJson

private def reference (program : Checked) (root : String) (row : Case) : Except String Json := do
  let p ← program.entry root
  let mem : Memory := {regions := #[ByteArray.mk (row.bytes.map Nat.toUInt8).toArray]}
  let slots : Slots := #[some (.byteView ⟨0,0,row.bytes.length⟩),some (.word row.start),
    some (.word row.x),some (.word row.y),some (.word row.mode),none,none,none]
  let (finish,_) ← Machine.exec program {} 300 (Machine.frame p slots) [] mem
  let .returned true slots := finish | throw "missing observed return"
  return toJson ((← [5,6,7].mapM fun n => readArg slots (.reg n)).map UInt64.toNat)

def main (args : List String) : IO Unit := do
  let [source,division,output] := args | throw (IO.userError "ValidateMotion.lean MOTION DIVISION OUTPUT_DIR")
  IO.ofExcept operationControls
  let root := "observe_motion"
  let symbol := "vive_motion_check"
  let program ← Vive.Compiler.load source
  let divProgram ← Vive.Compiler.load division
  let controls ← IO.ofExcept (anticipationControls divProgram)
  let (graph,_) ← IO.ofExcept (program.reachableNamed root)
  let tables := PreparedTables.forExports program false
  let prepared := tables.mapSuccess LinearByteFold.Analysis.ofWords
  let mut plans := #[]
  for enabled in [true,false] do
    let opts : Optimizer.Options := {loopLowering := enabled}
    let callable ← IO.ofExcept (Native.prepareCallable graph root symbol false false (options := opts))
    let lower := callable.lowering
    let selected := lower.planWorkers (tables.words lower.graph) prepared.find?
    for w in selected.workers do
      for body in w.bodies do
        for (goal,s) in body.targets do
          for chosen in s.chosen do
            if let .ordered (.motion r plan) := chosen.implementation then
              unless enabled && goal == .speed && ["chase","peeled"].contains w.proc.decl.name do
                throw (IO.userError "unexpected native selection")
              let (mode,sites,edges) ← checkPlan w.proc r plan
              plans := plans.push (Json.mkObj [("worker",toJson w.proc.decl.name),
                ("symbol",toJson (w.toModule.symbol w.proc.decl.name)),
                ("entry",toJson mode),("sites",toJson sites),("backedges",toJson edges)])
    let emit ← IO.ofExcept (prepareExports program [] (options := opts))
    let unit ← IO.ofExcept (emit root symbol .external)
    let inlineRoot : Native.InlineRoot := ⟨root, if callable.fuseResultAdapter then .always else .host⟩
    let workerText ← IO.ofExcept (Native.WorkerBody.render selected (some inlineRoot)
      (Native.Scan.kernelDefinitions lower.toModule) [callable.wrapper.code]
      (inlineWorkers := selected.requestedInlines {}))
    unless unit.unit.definitions == workerText do
      throw (IO.userError "validated worker bodies differ from the exported ones")
    IO.FS.writeFile ((System.FilePath.mk output) / (if enabled then "on.c" else "off.c")) unit.code
  let req ← (← IO.getStdin).getLine
  let cases : List Case ← IO.ofExcept (Json.parse req >>= fromJson?)
  let observations ← IO.ofExcept (cases.mapM (reference program root))
  IO.println (Json.mkObj [("anticipation",controls),("plans",.arr plans),("reference",toJson observations)]).compress
