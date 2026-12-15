-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Reference.Interleaving.Projected
import Vive.Core.Reference.Interleaving.UnwindProof
import Vive.Core.Reference.Interleaving.Waiting
import Vive.Core.Reference.Interleaving.Authority.Service
import Vive.Core.Reference.Interleaving.Authority.Check

open Vive.Core Vive.Core.Reference

private def serviceStart (text : String) : Result (Checked × Scheduler.Task × Scheduler.World) := do
  let loaded ← Vive.Compiler.fromSource text
  let (graph,_) ← loaded.prepareRoots "main"
  let (caller,grants) ← Vive.Compiler.Service.entry graph
  let (task,world) := Interleaving.Authority.boot caller (Array.replicate caller.decl.args.length none) grants {} 17
  let .ok _ := Interleaving.Authority.certify graph | throw "service lacks a grant plan"
  return (graph,task,world)

private def stranded : Result Unit := do
  let (graph,task,world) ← serviceStart (include_str "../design/protocol-obligations/fifo-progress/stranded-join.vive")
  for (turns,policy) in [(9,({} : RunPolicy)),(7,{denyAttempt := some 0})] do
    if (Interleaving.Waiting.exhibit graph {} policy task world (List.range (turns-1))).isOk then
      throw "the last sibling still has a return instruction"
    let _ ← Interleaving.Waiting.exhibit graph {} policy task world (List.range turns)
  let (stream,task,world) ← serviceStart (include_str "../bench/native/channel-stream.vive")
  let (launched,shared) ← Interleaving.Schedule.run stream {} {} task world (List.range 3)
  unless Interleaving.Waiting.blocked {} shared.protocols launched 1 && !Interleaving.Waiting.stalled {} shared.protocols launched do
    throw "the receiver should wait while the sender remains runnable"

private def results := include_str "../std/tests/sync/results.vive"

-- The job remains in the saved frame while a helper reads the flag. The
-- second helper receives custody and returns a different product on refusal.
private def delegated := results.replace "fn arm("
  ("fn arm(take job:Job, reject) -> ok:Accepted ! error:Rejected\n" ++
   "  invoke check_flag reject flag ?\n  invoke relay job flag ok error ?\n" ++
   "fn check_flag(x:word) -> y:word\n  y = x\nfn relay(")

private def keepJobs :=
"pub mobile resource Job<T> item:T
fn keep<T>(edit job:Job<T>)
  unpack job x
  pack job x
fn hold<T>(edit item:T)
  return
pub fn pair<T>(edit job:Job<T>, edit item:T) !{spawn}
  invoke parallel keep(edit job) | hold(edit item)?
  return
"

private def genericKeys :=
"record Row<T> item:T key:word derive copy forget
fn at<T>(rows:slice<Row<T>>, index:word):word
  return rows[index].key
fn first(k:word):word
  return k
pub fn pair<T>(row:&Row<T>, rows:slice<Row<T>>, index:word):word !{spawn}
  key := row.key
  invoke parallel first(key, a) | at(rows, index, b)?
  return a +% b
"

private def sharedLiteral :=
"fn stamp(edit dst:mutbytes, src:bytes)
  dst[0] = src[0]
fn read(src:bytes):word
  return src[0]
fn stage(edit dst:mutbytes):word !{spawn}
  invoke parallel stamp(edit dst,b\"*\") | read(b\"*\",x)?
  return x
pub fn caller(edit dst:mutbytes):word !{spawn}
  return stage(edit dst)?
"

private def writers := "proc put(dst:mutbytes, x:word) ok = err =\n" ++
  "  bytes.write dst 0 u16be x ?\n  return ok\nend\n" ++
  "pub proc pair(a:mutbytes, b:mutbytes, x:word, y:word) ok = err = !{spawn}\n" ++
  "  parallel put a x | put b y -> yes no no no no\nyes: return ok\nno: return err\nend"

private def site (p : Checked) (name : String) : Result Unit := do
  let q ← p.procedure name
  let [pc] := Parallel.gates q | throw s!"expected a dispatch in '{name}'"
  match Interleaving.certify p q pc with
  | .ok _ => return ()
  | .error e => throw s!"{reprStr e}"

private def whole (p : Checked) (name : String) : Result Unit :=
  match Interleaving.Execution.certify p name with
  | .ok _ => .ok ()
  | .error e => .error (reprStr e)

private def run (p : Checked) (name : String) (args : Slots) (memory : Memory)
    (allowed : Bool) (choose : Option Nat) : Result (Bool × Slots × Memory) := do
  let q ← p.procedure name
  let grants := Vive.Runtime.Service.Grants.ofEntry q.decl.capabilities.entry.model
  let policy := {admitParallel := allowed : RunPolicy}
  let some tick := choose | do
    let result ← Scheduler.execute p q args grants {} policy 64 memory
    let .returned ok slots := result.stop | throw s!"'{name}' faulted"
    return (ok,slots,result.memory)
  let (banks,start) := Scheduler.privateBanks {protocols := grants.shared, memory}
    (Vive.System.initial args.size).toArray q.decl.locals.length
  let task := Scheduler.Task.active {frame := Machine.frame q args, held := grants.initial 17, banks}
  let (.returned (.returned ok slots) .., world) ←
    Interleaving.Schedule.run p {} policy task start (List.replicate 64 tick)
    | throw s!"'{name}' did not return"
  return (ok,slots,world.memory)

private def word (x : UInt64) : Option Value := some (.word x)

private def hosted (p : Checked) (name : String) : Result Unit := do
  let c ← (Interleaving.Hosted.certify {records := p.records,procs := p.procs.map (·.decl)} p name).mapError reprStr
  discard ((Interleaving.Hosted.access c).mapError reprStr)
  discard ((Interleaving.Hosted.divide c).mapError reprStr)

private def bankExample (source : String) (cfg : Vive.Runtime.Service.RunOptions)
    (ok : Bool) (expected : List (Nat × UInt64)) (released : Array Nat) : Result Unit := do
  let p ← Vive.Compiler.fromSource source
  hosted p "main"
  let q ← p.procedure "main"
  let grants := Vive.Runtime.Service.Grants.ofEntry q.decl.capabilities.entry.model
  let result ← Scheduler.execute p q (Array.replicate q.decl.args.length none) grants cfg {} 1024 {}
  let .returned actual row := result.stop | throw "bank operation faulted"
  unless actual == ok && result.memory.released == released && result.memory.held == 0 do
    throw "bank operation changed an exit or lost an owner"
  for (i,value) in expected do
    unless (← readArg row (.reg i)) == value do throw s!"wrong bank result in slot {i}"

private def recursive : Result Unit := do
  let p ← Vive.Compiler.fromSource (include_str "recursive-workers.vive")
  whole p "write_pair"
  hosted p "write_pair"
  -- Feed the independent reader a stale body whose middle call lost
  -- permission to edit. Recursion must not restore the original grant.
  let readonly := {p with procs := p.procs.map fun q =>
    if q.decl.name != "descend" then q else
    {q with decl := {q.decl with args := q.decl.args.map fun s =>
      if s.ty == .mutbytes then {s with ty := .bytes} else s}}}
  let .error deny := Interleaving.Execution.certify readonly "write_pair"
    | throw "a nested reader reacquired a write grant"
  unless deny.procedure == "write_depth" && deny.pc.isSome do throw "missing recursive write site"
  if Interleaving.Hosted.permissions readonly (p.procs.map (·.decl.name)) then
    throw "delegation of read-only bytes granted write authority"
  let m : Memory := {owners := 2,held := 2,regions := #[⟨#[1,2,3,4]⟩]}
  let view := fun start len => some (Value.byteView ⟨0,start,len⟩)
  for schedule in [some 0,some 1,none] do
    for (l,r,on,want) in [(2,2,true,3),(2,1,true,1),(1,2,true,2),(1,1,true,0),(2,2,false,4)] do
      let args := #[view 0 l,view 2 r,word 2,word 1,some (.owner 0 #[0x1122]),some (.owner 1 #[0x3344]),none]
      let (true,slots,after) ← run p "write_pair" args m on schedule | throw "missing recursive result"
      let some (.owner 0 a) := slots[4]! | throw "first owner lost"
      let some (.owner 1 b) := slots[5]! | throw "second owner lost"
      let bytes : Array UInt8 := (if on && l == 2 then #[0x11,0x22] else #[1,2]) ++
        (if on && r == 2 then #[0x33,0x44] else #[3,4])
      unless (← readArg slots (.reg 6)) == want.toUInt64 && a == #[0x1122] && b == #[0x3344] && after.regions[0]!.data == bytes do
        throw "recursive join changed an owner, sibling bytes or exit"
  -- Decline only the left worker's recursive launch, after the pair
  -- was admitted. The sibling must finish and publish its write.
  let q ← p.procedure "write_pair"
  let args := #[view 0 2,view 2 2,word 2,word 1,some (.owner 0 #[0x1122]),some (.owner 1 #[0x3344]),none]
  let grants := Vive.Runtime.Service.Grants.ofEntry q.decl.capabilities.entry.model
  let (banks,start) := Scheduler.privateBanks {protocols := grants.shared,memory := m}
    (Vive.System.initial args.size).toArray q.decl.locals.length
  let admit := fun (_ : Nat) (a : Scheduler.Activation) =>
    a.frame.proc.decl.name != "write_depth" || (readArg a.frame.slots (.reg 1)).toOption != some 1
  let (.returned (.returned true slots) ..,world,_) ← Interleaving.Hosted.run Interleaving.Hosted.closed p {} {}
    (Interleaving.Execution.start q args banks) (start,()) (List.range 64) admit | throw "nested refusal lost its parent"
  let some (.owner 0 _) := slots[4]! | throw "nested refusal lost its owner"
  unless (← readArg slots (.reg 6)) == 2 && world.memory.regions[0]!.data == #[1,2,0x33,0x44] do
    throw "nested refusal disturbed its sibling"

private def objects (declarations : Checked) : Result Unit := do
  let (p,_) ← declarations.prepareRoots "replace"
  hosted p "replace"
  let (increment,_) ← declarations.prepareRoots "increment"
  hosted increment "increment"
  let narrow := {increment with procs := increment.procs.map fun q =>
    {q with decl := {q.decl with args := q.decl.args.map fun s =>
      if s.ty.isTypedView then {s with ty := .view true .octet} else s}}}
  if Interleaving.Hosted.permissions narrow ["increment"] then throw "a 32-bit store escaped an 8-bit view"
  -- The callee returns one editable record. Its two array elements
  -- occupy four bytes, with a padding byte earlier in the record.
  let m : Memory := {regions := #[⟨#[91,0,0,0,0,0,0,0,1,85,7,0,8,0,9,0,92]⟩]}
  for width in [7,8] do
    let args := #[some (Value.byteView ⟨0,8,width⟩),word 0,word 1,word 42,none]
    let (ok,_,after) ← run p "replace" args m true none
    let expected : Array UInt8 :=
      if width == 8 then #[91,0,0,0,0,0,0,0,1,85,42,0,42,0,42,0,92] else m.regions[0]!.data
    unless ok == (width == 8) && after.regions[0]!.data == expected do
      throw "typed view write escaped the record or changed bytes on refusal"

private def windows (paint : Checked) : Result Unit := do
  let split ← paint.procedure "paint_split"
  let halves ← paint.procedure "paint_halves"
  let selected := split.code.zipIdx.find? fun (x,_) => x matches .step (.call ..) ..
  let some (.step (.call _ _ xs ws) ..,pc) := selected | throw "missing window call"
  let overlap := ws.map fun w => {w with start := .lit 0}
  if decide (Interleaving.Hosted.Selections paint split pc halves xs overlap) then
    throw "an overlapping pair acquired exclusive access"

private def visitor : Result Unit := do
  let source ← Vive.Compiler.fromSource (include_str "../bench/byte-windows/visitor.vive")
  let (p,_) ← source.prepareRoots "paint_range"
  hosted p "paint_range"
  let m : Memory := {regions := #[⟨#[1,2,3,4]⟩]}
  for stop in [0,1] do
    let args := #[some (Value.byteView ⟨0,1,2⟩),word 0,word 2,word 8,word stop,none,none,none,none]
    let (true,row,after) ← run p "paint_range" args m true none | throw "missing visitor outcome"
    unless (← readArg row (.reg 6)) == (if stop == 0 then 2 else 19) &&
        after.regions[0]!.data == (if stop == 0 then #[1,8,8,4] else #[1,8,3,4]) do
      throw "dropping a visitor window lost a committed write or changed the parent"

private def unwind (graph : Checked) : Result Unit := do
  let (p,_) ← graph.prepareRoots "run"
  let source : Program := {records := p.records,procs := p.procs.map (·.decl)}
  let frame ← (FrameOccupancy.Composition.certifySupplied source p "run").mapError reprStr
  if (Interleaving.Hosted.check frame).isOk then throw "a faulting caller earned the ordinary return proof"
  let c ← (Interleaving.Hosted.unwind frame).mapError reprStr
  discard ((Interleaving.Hosted.accessFor p "run" c.frame.names).mapError reprStr)
  discard ((Interleaving.Hosted.divideFor p "run" c.frame.names).mapError reprStr)
  -- The callback faults after both workers have returned. The saved
  -- parents still own residents, and none may run another instruction.
  let args : Slots := #[word 2,some (.byteView ⟨0,1,8⟩),none]
  let g := Vive.Runtime.Service.Grants.ofEntry c.proc.decl.capabilities.entry.model
  let m : Memory := {regions := #[⟨Array.replicate 10 255⟩]}
  let result ← Scheduler.execute p c.proc args g {} {} 1024 m
  unless result.stop matches .fault _ do throw "the fault disappeared on rejoin"
  unless result.memory.held == 0 && result.memory.released == #[2,3,1,0] &&
      result.memory.regions[0]!.data == #[255,171,255,255,255,21,255,255,9,255] do
    throw "wrong cleanup order or extra writes after a joined fault"

private def exercise : Result Unit := do
  recursive
  stranded
  visitor
  let copies := include_str "../bench/optimizer/copy/moved.vive"
  bankExample copies {branch := false} true [(4,3)] #[0,1]
  bankExample copies {deny := some (0,1)} false [] #[0,1]
  let views := include_str "../bench/native/views.vive"
  bankExample views {} true [(2,5),(4,42)] #[0]
  bankExample views {branch := false} true [(2,100),(5,0)] #[0]
  bankExample (include_str "../bench/native/move.vive") {} true [(2,37),(3,9),(4,14)] #[0,2,1]
  let service := include_str "service.vive"
  for src in [service,service.replace "  set packet 713" "  locals spare:owner\n  set packet 713"] do
    let p ← Vive.Compiler.fromSource src
    hosted p "main"
    let (true,slots,m) ← run p "main" #[none,none,none] {} false none | throw "protocol workers did not rejoin"
    unless (← readArg slots (.reg 1)) == 713 && m.held == 0 && m.released == #[0] && slots[2]!.isNone do
      throw "channel receive or nested worker release failed"
  hosted (← Vive.Compiler.fromSource (include_str "handoff.vive")) "main"
  let forced ← Vive.Compiler.fromSource (include_str "../bench/native/idle-failure.vive")
  whole forced "main"
  let (true,out,_) ← run forced "main" #[none,none] {} false none | throw "unconditional launch refused"
  unless (← readArg out (.reg 0)) == 15 && (← readArg out (.reg 1)) == 25 do
    throw "unconditional join lost work on a sibling refusal"
  let p ← Vive.Compiler.fromSource results
  for q in ["outcomes","sum_byte","sum_point"] do whole p q
  site p "outcomes"
  site p "read_pair"
  site p "sum_point"
  let jobs ← Vive.Compiler.fromSource keepJobs
  let .ok _ := Interleaving.Entry.certify jobs "pair" | throw "cannot pass the two opaque inputs"
  let keys ← Vive.Compiler.fromSource genericKeys
  let .ok _ := Interleaving.Entry.certify keys "pair"
    | throw "cannot follow the declared keys across a generic parallel call"
  let (label,_) ← (← Vive.Compiler.fromSource sharedLiteral).prepareRoots "caller"
  let .ok _ := Interleaving.Entry.certify label "caller" | throw "cannot follow the helper’s byte literal"
  let nested ← Vive.Compiler.fromSource delegated
  site nested "outcomes"
  let forked ← Vive.Compiler.fromSource (include_str "../bench/concurrency/owned-channel/scalar-spawn.vive")
  site forked "spawn_twice"
  whole forked "spawn_twice"
  let data ← Vive.Compiler.fromSource writers
  site data "pair"
  let paint ← Vive.Compiler.fromSource (include_str "../bench/concurrency/joined-bytes/fill.vive")
  site paint "paint_halves"
  whole paint "read_shared"
  hosted paint "read_shared"
  hosted paint "paint_split"
  windows paint
  let some _ := Interleaving.Projected.certify? paint "paint_split"
    | throw "missing projected worker certificate"
  let readers ← Vive.Compiler.fromSource (include_str "../bench/owned-octets/joined-slice.vive")
  site readers "wrong"
  let source ← Vive.Compiler.fromSource (delegated.replace "unpack job id" "unpack job id\n  id = id +% 1")
  let .error gap := Interleaving.Entry.certify source "outcomes"
    | throw "a changed job payload earned the exact transfer certificate"
  unless gap.procedure == "relay" && gap.pc == some 1 do throw "lost the offending worker call site"
  for schedule in [some 0,some 1,none] do
    let pool := label.byteData.map ByteArray.mk
    let args : Slots := #[some (.byteView ⟨pool.size,0,1⟩),none]
    for allowed in [true,false] do
      let (ok,slots,m) ← run label "caller" args {regions := pool.push ⟨#[0]⟩} allowed schedule
      let want := label.byteData.push #[if allowed then 42 else 0]
      unless ok == allowed && m.regions.map ByteArray.data == want do throw "literal or destination changed unexpectedly"
      if ok then
        unless (← readArg slots (.reg 1)) == 42 do throw "wrong shared literal"
    let inputs := #[some (Value.record [.record [.octet 3,.word 8]]),some (.record [.octet 5,.word 2])]
    for allowed in [true,false] do
      let (ok,slots,_) ← run jobs "pair" inputs {} allowed schedule
      unless ok == allowed && (slots[0]! matches some (.record [.record [.octet 3,.word 8]])) &&
          (slots[1]! matches some (.record [.octet 5,.word 2])) do throw "an opaque input changed hands"
    let row (key : UInt64) := Value.record [.record [.octet 17],.word key]
    for i in [0,1] do
      let inputs := #[some (Value.reference (row 7)), some (.slice #[row 19] 0 1), word i, none]
      let (ok,slots,_) ← run keys "pair" inputs {} true schedule
      unless ok == (i == 0) do throw "unexpected key lookup outcome"
      if ok then
        unless (← readArg slots (.reg 3)) == 26 do throw "wrong keys"
    for (a,b,allowed,want) in [(23,10,true,35),(23,0,true,124),(0,10,true,311),(23,10,false,1033)] do
      let (true,slots,_) ← run forked "spawn_twice" #[word a,word b,none] {} allowed schedule | throw "nested failure"
      unless (← readArg slots (.reg 2)) == want do throw "wrong nested continuation"
    for (a,b,allowed,want) in [(0,0,true,39),(0,1,true,19),(1,0,true,290),(1,1,true,23),
                                (0,0,false,(10 : UInt64)-29)] do
      for program in [p,nested] do
        let (true,slots,_) ← run program "outcomes" #[word a,word b,none] {} allowed schedule | throw "missing result"
        unless (← readArg slots (.reg 2)) == want do throw "wrong worker outcomes"
    let (true,slots,_) ← run p "sum_byte" #[word 42,none] {} true schedule | throw "shared read refused"
    unless (← readArg slots (.reg 1)) == 86 do throw "aliased readers lost their input"
    let (false,rejected,_) ← run p "sum_byte" #[word 256,none] {} true schedule | throw "octet preflight succeeded"
    unless rejected[1]!.isNone do throw "preflight refusal initialized an output"
    for allowed in [false,true] do
      let (ok,slots,_) ← run p "sum_point" #[word 23,word 10,none] {} allowed schedule
      unless ok == allowed && slots[2]!.isSome == allowed do throw "wrong shared record exit"
      if ok then
        unless (← readArg slots (.reg 2)) == 66 do throw "local shared record references failed to join"
    let cells := #[Value.octet 7,.octet 9]
    let slice := fun stop => some (Value.slice cells 1 stop)
    for stop in [1,2] do
      let args := #[slice 2,slice stop,word 9,word 9,none]
      let (true,slots,_) ← run readers "wrong" args {} true schedule | throw "missing reader result"
      unless (← readArg slots (.reg 4)) == (if stop == 2 then 1 else 0) do throw "invalid resident selection"
    let view := fun start len => some (Value.byteView ⟨0,start,len⟩)
    let m : Memory := {regions := #[⟨#[4,5,6,7,8,9]⟩]}
    let (true,shared,afterRead) ← run paint "read_shared" #[view 1 4,word 5,word 5] m true schedule
      | throw "readers failed to share one input"
    let some (.byteView ⟨0,1,4⟩) := shared[0]! | throw "readers lost the original input"
    unless afterRead.regions[0]!.data == m.regions[0]!.data do throw "readers changed shared bytes"
    for pivot in [0,2,4,5] do
      let args := #[view 1 4,word pivot,word 1,word 2]
      let (ok,slots,after) ← run paint "paint_split" args m true schedule
      let some (.byteView ⟨0,1,4⟩) := slots[0]! | throw "parent descriptor changed"
      let expected : Array UInt8 := if !ok then m.regions[0]!.data else
        #[4] ++ Array.replicate pivot.toNat 1 ++ Array.replicate (4-pivot.toNat) 2 ++ #[9]
      unless ok == (pivot ≤ 4) && after.regions[0]!.data == expected do
        throw "window preflight or restoration changed the original view"
    for width in [1,2] do
      let args := #[view 1 2,view 3 width,word 0x1122,word 0x3344]
      let (ok,_,after) ← run data "pair" args m true schedule
      unless ok == (width == 2) && after.regions[0]!.data ==
        (if ok then #[4,0x11,0x22,0x33,0x44,9] else #[4,0x11,0x22,7,8,9]) do
        throw "disjoint writes or partial refusal changed the wrong bytes"

#eval show IO Unit from do
  IO.ofExcept (objects (← Vive.Compiler.load "tests/integration/object_views/access.vive"))
  IO.ofExcept exercise
  IO.ofExcept (unwind (← Vive.Compiler.load "examples/joined-sibling-fault-receiver/joined.vive"))
