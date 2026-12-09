-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower
import Vive.Core.Reference.Provider
import Vive.Examples.DurableKV.Journal
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Provider.Shared
import Vive.Core.Reference.Provider.CallbackAssets
import Vive.Core.Reference.Library.VisitLines
import Vive.Editor.Project
import Vive.Compiler.Load
import Vive.Compiler.Rendered.Callbacks.Lines
import Vive.Compiler.Rendered.Callbacks.Borrowed

open Vive Core Reference Provider

private def bySource (p : Checked) (name : String) : IO CheckedProc := do
  let some q := p.procs.find? (·.decl.sourceName == name) | throw <| IO.userError s!"missing {name}"
  return q

private def checkFrame (p : Checked) (q : CheckedProc) : IO Unit := do
  if let .error err := FrameOccupancy.Composition.certifySupplied (Compiler.Inspect.declarations p) p q.decl.name then
    throw <| IO.userError s!"{q.decl.sourceName}: {repr err}"

private def service : IO Checked := do
  let res ← IO.Process.output {cmd := "python3", args := #["tools/packages/editor.py","../examples/durable-kv/service"]}
  unless res.exitCode == 0 do throw <| IO.userError res.stderr
  let specs : Array Editor.PackageInput ← IO.ofExcept ((Lean.Json.parse res.stdout).bind Lean.fromJson?)
  let project ← Editor.Project.refresh {packages := specs} {} none
  let units ← specs.toList.mapM fun spec => do
    let a ← IO.ofExcept (project.images.get! spec.request.identity)
    return a.unit
  let prog ← IO.ofExcept (Compiler.Package.link units)
  let root ← bySource prog "service.main"
  -- Check the journal on its own and then through the parallel service.
  let commit ← bySource prog "commit"
  let linked := (← IO.ofExcept (prog.specializeRoots [commit.decl.name])).1
  unless (Examples.DurableKV.journal? linked commit.decl.name "vv_os_write" "vv_os_sync").isSome do
    throw <| IO.userError "missing standalone journal proof"
  return (← IO.ofExcept (prog.prepareRoots root.decl.name)).1

private def called (id : String) : Instr → Bool
  | .step (.call name ..) .. => name == id
  | _ => false

private def sync : NativeLeaf → Bool
  | .external symbol => symbol == "vv_os_sync"
  | _ => false

/-- Check the exact graphs used to build the server. The negative
    control connects commit refusal to the normal acknowledgement path. -/
private def guarded (p : Checked) : IO Unit := do
  let issue ← bySource p "os_sync_written"
  let leaf ← bySource p "os_sync_raw"
  let commit ← bySource p "commit"
  let run ← bySource p "journal.execute"
  let ack ← bySource p "acknowledge"
  let profile := fun graph => Vive.Examples.DurableKV.journal? graph commit.decl.name "vv_os_write" "vv_os_sync"
  unless (profile p).isSome && Vive.Examples.DurableKV.guardsAck run commit.decl.name ack.decl.name 1 do
    throw <| IO.userError "missing proof of short-write coverage on the journal descriptor"
  -- Syncing the stream kind instead of the file descriptor preserves
  -- the status edges but invalidates the same-descriptor proof.
  let wrong := issue.code.map fun ins =>
    match ins with
    | .step (.scalar i (.project j _)) y n => .step (.scalar i (.project j {indirect := true,fieldsRev := [1]})) y n
    | _ => ins
  let changedIssue := {issue with graph := SSA.build issue.decl wrong (SSA.signatures (p.procs.map (·.decl)))}
  let mixed := {p with procs := p.procs.map (fun q => if q.decl.name == issue.decl.name then changedIssue else q)}
  if (profile mixed).isSome then throw <| IO.userError "certified sync on the wrong descriptor"
  let cut := [commit.decl.name,issue.decl.name,leaf.decl.name]
  unless Requires.check p sync cut && run.code.any (called ack.decl.name) &&
      (Requires.avoids? cut run (called ack.decl.name)).isSome do
    throw <| IO.userError "successful journal sync is not a prerequisite for acknowledgement"
  let changed := run.code.map fun i =>
    match i with
    | .step op yes _ => if called commit.decl.name i then .step op yes yes else i
    | _ => i
  let mutant := {run with graph := SSA.build run.decl changed (SSA.signatures (p.procs.map (·.decl)))}
  if (Requires.avoids? cut mutant (called ack.decl.name)).isSome || Vive.Examples.DurableKV.guardsAck mutant commit.decl.name ack.decl.name 1 then
    throw <| IO.userError "certified acknowledgement after commit refusal"
  IO.println "KV acknowledgement requires complete writes and sync on the same descriptor. Both altered graphs failed certification."

private def checkProviders (p : Checked) : IO Unit := do
  let providers := p.procs.filter (·.decl.nativeLeaf.isSome)
  for q in providers do
    discard <| IO.ofExcept <| Provider.certify (Compiler.Inspect.declarations p) p q
  unless Shared.covered p do throw <| IO.userError "an unaccounted provider can move an owned value"
  let root ← bySource p "service.main"
  let cert ← match Interleaving.Hosted.certify (Compiler.Inspect.declarations p) p root.decl.name with
    | .error e => throw <| IO.userError s!"scheduler: {repr e}"
    | .ok c => pure c
  let journal ← bySource p "journal.execute"
  unless cert.frame.names.contains journal.decl.name && Interleaving.Hosted.views p cert.frame.names do
    throw <| IO.userError "missing proof of packet identity"
  IO.println s!"KV service.main qualifies for hosted scheduling with {providers.length} accounted providers."
  for name in ["commit","os_sync_written","os_read_at","journal.execute","exchange","worker"] do
    let q ← bySource p name
    checkFrame p q
    IO.println s!"Frame covered for {name}."

private inductive Failure where
  | never | sync | write | noProgress
  deriving BEq

private structure ServiceHost where
  request : List UInt8 := [0x56,0x4b,1,2,1,0,1,0,97,98]
  response : List UInt8 := []
  journal : List UInt8 := []
  waited : Bool := false
  peers : Nat := 0
  cancels : Nat := 0
  failure : Failure := .never
  events : List (String × UInt64) := []

/-- Deliver a one-byte key and value. Short writes force multiple
    calls to the real write loop. No file, socket or thread is opened. -/
private def os : Interleaving.Hosted.Driver ServiceHost := fun d args mem host => do
  let mut staged := Array.replicate d.args.length (some (Value.word 5))
  let mut host := host
  let mut mem := mem
  let mut ok := true
  match d.foreignSymbol with
  | some "vv_atomic_load" => staged := staged.set! 1 (some (.word (if host.cancels > 0 then 1 else 0)))
  | some "vv_atomic_store" => host := {host with cancels := host.cancels+1}
  | some "vv_os_monotonic" => staged := staged.set! 0 (some (.word 0))
  | some "vv_os_wait" => staged := staged.set! 3 (some (.word 1))
  | some "vv_os_read" =>
    let v ← readByteView args 1
    let bytes := host.request.take v.length
    for (byte,index) in bytes.zipIdx do
      mem := RepeatedStores.writeField v mem index byte.toUInt64 .u8
    host := {host with request := host.request.drop bytes.length}
    staged := staged.set! 2 (some (.word bytes.length.toUInt64))
  | some "vv_shared_new" => staged := staged.set! 1 (some (.word 19))
  | some "vv_shared_lock" =>
    if !host.waited then return (none,{host with waited := true})
  | some "vv_os_dup" =>
    staged := staged.set! 1 (some (.word (29 + host.peers.toUInt64)))
    host := {host with peers := host.peers+1}
  | some "vv_shared_unlock" | some "vv_shared_close" | some "vv_shared_release"
  | some "vv_shared_acquire" | some "vv_os_close" | some "vv_atomic_clone" | some "vv_atomic_release" =>
    pure ()
  | some "vv_os_write" =>
    let fd ← readArg args (.reg 0)
    let v ← readByteView args 2
    let mut bytes := (mem.regions[v.region]!.data.extract v.start (v.start + min 12 v.length)).toList
    if fd == 11 && !host.journal.isEmpty && (host.failure == .noProgress || host.failure == .write) then
      bytes := []
      ok := host.failure == .noProgress
    if fd == 11 then host := {host with journal := host.journal ++ bytes}
    else if fd == 17 then host := {host with response := host.response ++ bytes}
    else throw "unexpected destination"
    staged := staged.set! 3 (some (.word bytes.length.toUInt64))
  | some "vv_os_sync" => ok := host.failure != .sync
  | _ => throw s!"unexpected provider {d.sourceName}"
  let out : Effect := ⟨ok,commit d args staged ok,mem⟩
  if let some obs := d.providerEffect.bind fun c => observe d [] c args out then
    if let some (.word fd) := obs.resource then
      host := {host with events := (obs.label,fd) :: host.events}
  return (some out,host)

private abbrev World := ServiceHost × Shared.Bank

private def launch (p : Checked) (name : String) (args : Slots) (mem : Memory)
    (host : World) (policy : RunPolicy := {})
    (admit : Nat → Scheduler.Activation → Bool := fun _ _ => true) : IO (Bool × Slots × Memory × World) := do
  let q ← bySource p name
  let grants := Runtime.Service.Grants.ofEntry q.decl.capabilities.entry.model
  let (banks,start) := Scheduler.privateBanks {protocols := grants.shared,memory := mem}
    (System.initial args.size).toArray q.decl.locals.length
  let (task,world,host) ← IO.ofExcept <| Interleaving.Hosted.run (Shared.withBank os) p {} policy
    (Interleaving.Execution.start q args banks) (start,host) (List.range 2048) admit
  let .returned (.returned ok slots) .. := task | throw <| IO.userError s!"{name} did not return"
  return (ok,slots,world.memory,host)

private def exchange (p : Checked) : IO Unit := do
  let initial : World := ({},fun _ => .closed)
  let m : Memory := {regions := #[⟨Array.replicate 40 77⟩]}
  let (true,ix,mem,host) ← launch p "index.init" #[none] m initial | throw <| IO.userError "index init failed"
  let index ← IO.ofExcept <| liveAt ix 0
  let store := Value.record [.record [.word 11,.word 0],index,.word 0]
  let (true,shared,mem,host) ← launch p "shared_new" #[some store,none,none] mem host
    | throw <| IO.userError "could not entrust the store to its lock"
  let handles : Slots := #[some (.record [.word 17,.word 1]),shared[2]!,some (.record [.record [.word 23]])]
  let lock ← bySource p "shared_lock_raw"
  let acquire : Slots := #[some (.word 19),some (.word 1),none]
  let (some _,holding) ← IO.ofExcept <| Shared.withBank os lock.decl acquire mem ({host.1 with waited := true},host.2)
    | throw <| IO.userError "missing ledger transfer"
  if (Shared.withBank os lock.decl acquire mem holding).isOk then
    throw <| IO.userError "issued a second copy of a cell to a sibling"
  -- Three workers have two launch sites. Allow both, only the outer
  -- launch, or neither. Refuse packet allocation in started workers.
  let outer := fun (_ : Nat) (a : Scheduler.Activation) =>
    (readArg a.frame.slots (.reg 3)).toOption == some 3
  for (admit,peers,cancels) in [(fun _ _ => true,2,5),(outer,2,3),(fun _ _ => false,1,1)] do
    let (false,slots,_,(state,_)) ← launch p "workers" (handles ++ #[some (.word 3)]) mem host
      {maxElements := 0} admit | throw <| IO.userError "worker setup should have refused"
    let some (.record [.word 19]) := slots[1]! | throw <| IO.userError "lost shared handle"
    unless state.peers == peers && state.cancels == cancels do
      throw <| IO.userError s!"worker launch returned {state.peers} peers and {state.cancels} cancellations"
  -- The two mutable views share a region. Sentinels outside both must survive.
  let args := handles ++ #[some (.byteView ⟨0,2,22⟩),some (.byteView ⟨0,26,12⟩),none]
  let mut packet := []
  for (failure,label) in [(Failure.never,"success"),(.sync,"sync refusal"),(.write,"write refusal"),(.noProgress,"zero write")] do
    let refused := failure != .never
    let incomplete := failure == .write || failure == .noProgress
    let start := ({host.1 with failure},host.2)
    let (true,slots,mem,state,bank) ← launch p "exchange" args mem start | throw <| IO.userError "exchange failed"
    let expected : List UInt8 := if refused then [3,0,0,0,0,0,0,0,0,0,0,0] else [0,0,0,0,1,0,0,0,0,0,0,0]
    let actions := state.events.reverse.filter (fun p => ["write","sync","lock.acquire","lock.release"].contains p.1)
    if !refused then packet := state.journal
    let synced := if incomplete then [] else [("sync",(11 : UInt64))]
    unless state.response == expected && state.waited && (state.cancels != 0) == refused &&
        packet.length == 22 && state.journal == packet.take (if incomplete then 12 else 22) && state.request.isEmpty &&
        actions == [("lock.acquire",19),("write",11),("write",11)] ++ synced ++ [("lock.release",19),("write",17)] do
      throw <| IO.userError s!"unexpected exchange {state.response} {repr actions}"
    let bytes := mem.regions[0]!.data
    unless bytes == #[77,77] ++ packet.toArray ++ #[77,77] ++ state.response.toArray ++ #[77,77] do
      throw <| IO.userError "write outside the request and response views"
    let (true,_,mem,released) ← launch p "shared_release" #[slots[1]!] mem (state,bank)
      | throw <| IO.userError "share release failed"
    let (true,returned,_,_,bank) ← launch p "shared_close" #[shared[1]!,none] mem released
      | throw <| IO.userError "store still held"
    let some (.record [.record [.word 11,.word 0],_,.word failed]) := returned[1]!
      | throw <| IO.userError "lost store"
    unless (failed != 0) == refused && (bank 19 matches .closed) do throw <| IO.userError "bad close"
    IO.println s!"KV exchange through Reference. {label}, journal bytes = {state.journal.length}, reply = {state.response}."

private def runCallbacks (p : Checked) (policy : RunPolicy := {}) (second : UInt64 := 5) : Synchronous.Service Nat := fun driver inputs m turns => do
  let some (name,_) := driver.callback | throw "missing callback"
  let handler ← Machine.findProc p name
  if driver.foreignSymbol == some "visit_lines" then
    let (answer,mem,calls) ← Library.VisitLines.play p driver handler policy 200 inputs m []
    return (answer,mem,turns+calls.length)
  let tails : List Slots ← match driver.foreignSymbol with
    | some "vv_update" => pure [#[some (.word 2)], #[some (.word second)]]
    | _ => throw "unexpected callback driver"
  let mut current := inputs
  let mut mem := m
  let mut count := turns
  let mut success := true
  let mut total : UInt64 := 0
  for tail in tails do
    let args := callbackArgs current tail
    let (result,after) ← Machine.exec p policy 200 (Machine.frame handler args) [] mem
    let .returned ok slots := result | return (result,after,count+1)
    current := current.set! 0 slots[0]!
    count := count+1
    mem := after
    if !ok then
      success := false
      break
    if tail[tail.size-1]!.isNone then total := total + (← readArg slots (.reg tail.size))
  let staged := Array.replicate inputs.size (some (.word total))
  return (.returned success (commit driver current staged success),mem,count)

private def capturedViews : IO Unit := do
  let path ← IO.FS.realPath "tests/integration/foreign_callback/loans.vive"
  let request : Compiler.Rendered.Request := {symbol := "vive_score", options := {trusted := [path.toString]}}
  let built ← IO.ofExcept (Compiler.Rendered.Callbacks.produce request (← Compiler.load path) "score_weights")
  let some q := built.program.procs.find? (·.decl.callback.isSome) | throw <| IO.userError "missing callback"
  discard (IO.ofExcept (built.bind q.decl.name))
  let unit := built.output.unit
  for (old,new) in [(".state = a0",".state = a2"), ("ctx->state, ctx->state1","ctx->state1, ctx->state"),
                    ("if (status) *a3","if (!status) *a3")] do
    let changed := {unit with definitions := unit.definitions.map (·.replace old new)}
    if (Compiler.Rendered.Callbacks.bind built.program built.module_ changed q.decl.name).isOk then
      throw <| IO.userError ("accepted changed callback: " ++ new)

private def callbacks : IO Unit := do
  capturedViews
  let data := "a\nbb\nccc\n\nz\n".toUTF8
  let m : Memory := {regions := #[data]}
  let host ← IO.FS.readFile "tests/integration/foreign_callback/client.c"
  for (file,name) in [("foreign_callback/lines","score"),("foreign_callback/lines","cancel"),
                       ("foreign_callback/typed","weighted"),("objects/generic","visit_one")] do
    let path ← IO.FS.realPath ("tests/integration/" ++ file ++ ".vive")
    let prog ← Compiler.load path
    let (p,_) ← IO.ofExcept (prog.prepareRoots name)
    let root ← IO.ofExcept (Machine.findProc p name)
    let some leaf := p.procs.find? (·.decl.callback.isSome) | throw <| IO.userError "missing driver"
    let source := Compiler.Inspect.declarations p
    let cert ← IO.ofExcept (Provider.certify source p leaf)
    unless cert.accounts do throw <| IO.userError "callback outside resource accounting"
    let escaping := {leaf with decl := {leaf.decl with foreignMode := .localCall}}
    if (Provider.certify source p escaping).isOk then throw <| IO.userError "accepted escaping callback"
    checkFrame p root
    let request : Compiler.Rendered.Request := {symbol := "vive_" ++ name, options := {trusted := [path.toString]}}
    if name == "weighted" then
      let cert ← IO.ofExcept (Compiler.Rendered.Callbacks.Borrowed.certify .weigh request prog name)
      let some s := Compiler.Rendered.Callbacks.Borrowed.host cert host | throw <| IO.userError "incompatible call_weigh implementation"
      let d := cert.client.plan.binding
      let calls := Library.BorrowedCallback.once (k := .weigh) s.sample.packet
      let driver := d.driver calls {} d.handler.bound
      let args := Library.BorrowedCallback.slots (.word 21)
      let ret ← IO.ofExcept (driver.run cert.product.program {} 80 (Machine.frame cert.proc args) [] m [])
      let (.returned true slots,_,[turn]) := ret.val | throw <| IO.userError "unexpected weighted invocation"
      unless turn.reply == some 42 && (readArg slots (.reg 1)).toOption == some 42 do throw <| IO.userError "incorrect weight"
      IO.println "weighted callback certified and replayed."
      continue
    if name == "visit_one" then
      discard (IO.ofExcept (Compiler.Rendered.Callbacks.Borrowed.certify .read request prog name))
      IO.println "visit_one and its selected handler certified."
      continue
    let kind : Compiler.Rendered.Callbacks.Lines.Kind := if name == "score" then .score else .cancel
    discard (IO.ofExcept (Compiler.Rendered.Callbacks.Lines.certify kind host request prog name))
    if name == "cancel" then
      let args : Slots := #[some (.byteView ⟨0,0,8⟩),none]
      let (.fault _,_,1) ← IO.ofExcept ((runCallbacks p).run p {} 500 (Machine.frame root args) [] m 0)
        | throw <| IO.userError "line fault entered an ordinary continuation"
      IO.println "cancel propagated the first line fault."
      continue
    let samples : List (Slots × Nat × Option UInt64) := [
        (#[some (.byteView ⟨0,0,8⟩),some (.word 3),none],3,some 17),
        (#[some (.byteView ⟨0,8,4⟩),some (.word 1),none],3,some 6),
        (#[some (.byteView ⟨0,0,8⟩),some (.word 2),none],3,none),
        (#[some (.byteView ⟨0,0,0⟩),some (.word 0),none],0,some 0)]
    for (args,count,result) in samples do
      let run ← IO.ofExcept ((runCallbacks p).run p {} 500 (Machine.frame root args) [] m 0)
      let (.returned ok slots,_,calls) := run | throw <| IO.userError "unexpected callback fault"
      unless calls == count && ok == result.isSome &&
          (readArg slots (.reg (args.size-1))).toOption == result do
        throw <| IO.userError "unexpected callback return"
    IO.println s!"{name} callback certified and replayed."

/-- A provider can refuse after callbacks have changed an owning context.
    The caller gets the latest receiver, with the right capacity. -/
private def ownedCallback : IO Unit := do
  let p ← IO.ofExcept <| Compiler.fromSource "
record Stash data:buffer<word>
private fn replace(edit bag:Stash, n:word)
  let item:buffer<word>
  if n == 3
    fault()
  buffer.init item n ?
  unpack bag old
  drop old
  pack bag item

extern c noescape update(edit bag:Stash) = vv_update via replace

fn use(edit bag:Stash)
  invoke update bag ?

fn outer(edit bag:Stash, edit spare:Stash)
  invoke use bag ?
"
  let q ← IO.ofExcept (Machine.findProc p "use")
  let update ← IO.ofExcept (Machine.findProc p "update")
  let cert ← IO.ofExcept <| Provider.certify (Compiler.Inspect.declarations p) p update
  unless cert.accounts do throw <| IO.userError "cannot account for receiver edits"
  let policy : RunPolicy := {maxElements := 4}
  let driver := runCallbacks p policy
  let args : Slots := #[some (.record [.buffer 1 #[]])]
  let run ← IO.ofExcept (driver.run p policy 50 (Machine.frame q args) [] {held := 1} 0)
  let (.returned false slots,mem,2) := run | throw <| IO.userError "wrong callback outcomes"
  unless (slots[0]! matches some (.record [.buffer 2 _])) && mem.held == 2 do
    throw <| IO.userError "lost changes to the owned receiver on refusal"
  let outer ← IO.ofExcept (Machine.findProc p "outer")
  let pair := args.push (some (.record [.buffer 2 #[]]))
  let run ← IO.ofExcept ((runCallbacks p {} 3).run p {} 50 (Machine.frame outer pair) [] {held := 8} 0)
  let (.fault _,mem,2) := run | throw <| IO.userError "callback fault entered an ordinary continuation"
  unless mem.held == 5 && mem.attempts == 1 do throw <| IO.userError "wrong receiver or caller disposal"
  IO.println "Callback fault retired its replacement and the caller’s other buffer."
  IO.println "Driver refusal retained the edited buffer from a previous callback."

private def windows : IO Unit := do
  let p ← IO.ofExcept <| Compiler.fromSource
    "extern c threadsafe noescape fill(edit dst:mutbytes) -> n:word = vv_probe\nproc caller in dst:mutbytes start:word n?:word ok = n err =\n  call fill dst[start,1] n ?\n  return ok\nend"
  let q ← IO.ofExcept (Machine.findProc p "caller")
  let leaf ← IO.ofExcept (Machine.findProc p "fill")
  let some (.step (.call _ _ xs ws) ..) := (q.code[0]? : Option Instr) | throw <| IO.userError "missing windowed call"
  let row := Interleaving.inputs p q
  unless !ws.isEmpty && decide (Provider.Worker.Allowed leaf.decl row row xs ws) do
    throw <| IO.userError "mutable child view outside worker profile"
  if decide (Provider.Worker.Allowed leaf.decl (row.set! 0 (.bytes 0 false)) row xs ws) then
    throw <| IO.userError "worker wrote a read-only input"
  let driver : Driver Bool := fun d args mem _ => do
    let child ← readByteView args 0
    let after := RepeatedStores.writeField child mem 0 123 .u8
    return (⟨false,commit d args #[none,some (.word 999)] false,after⟩,true)
  for start in [1,3] do
    let args : Slots := #[some (.byteView ⟨0,0,3⟩),some (.word start),none]
    let m : Memory := {regions := #[⟨#[0,0,0]⟩]}
    let run ← IO.ofExcept (driver.run p {} 100 (Machine.frame q args) [] m false)
    let (.returned false slots,after,called) := run.val | throw <| IO.userError "unexpected status"
    let view ← IO.ofExcept (readByteView slots 0)
    let changed : Array UInt8 := if start == 1 then #[0,123,0] else #[0,0,0]
    unless called == (start == 1) && view.start == 0 && view.length == 3 &&
        slots[2]!.isNone && after.regions[0]!.data == changed do
      throw <| IO.userError "window refusal changed the caller outside its grant"
  IO.println "Provider refusal preserves the parent loan. Preflight refusal does not invoke the provider."

private def liveEdits : IO Unit := do
  let prog ← Compiler.load "tests/integration/object_providers/provider.vive"
  let (p,_) ← IO.ofExcept (prog.prepareRoots "advance")
  let q ← IO.ofExcept (Machine.findProc p "advance")
  let window := fun n => Value.record [.word n, .record [.word 0, .word 0]]
  let driver : Driver Unit := fun d args m _ => do
    let ok := (← readArg args (.reg 2)) != 0
    let current := (args.set! 0 (some (window 1))).set! 1 (some (.word 6))
    let staged := args.set! 3 (some (.word 5))
    return (⟨ok,commit d current staged ok,m⟩,())
  for accept in [false,true] do
    let args : Slots := #[some (window 0),some (.word (if accept then 1 else 0)),none]
    let run ← IO.ofExcept (driver.run p {} 50 (Machine.frame q args) [] {} ())
    let (.returned ok slots,_,_) := run.val | throw <| IO.userError "unexpected provider fault"
    unless ok == accept && (slots[0]! matches some (.record [.word 1, _])) &&
        (readArg slots (.reg 2)).toOption == (if ok then some 11 else none) do
      throw <| IO.userError "provider lost a live edit or published on refusal"

private def typedEdits : IO Unit := do
  let prog ← Compiler.load "tests/integration/object_providers/provider.vive"
  let (p,_) ← IO.ofExcept (prog.prepareRoots "revise")
  let q ← IO.ofExcept (Machine.findProc p "revise")
  let driver : Driver Unit := fun d args m _ => do
    let .view true elem := d.args[0]!.ty | throw "missing mutable view"
    let shape ← ObjectShape.ofType p.records elem
    let child ← readByteView args 0
    let accept := (← readArg args (.reg 1)) != 0
    let value := Value.record [.word 1, .record [.word 0, .word 0]]
    let mut after := m
    for i in [:child.length] do
      let out ← objectOp (args.push (some value)) after (.write 0 (.lit i.toUInt64) args.size shape)
      unless out.ok do throw "refused element edit"
      after := out.mem
    let staged := args.set! 2 (some (.word child.length.toUInt64))
    return (⟨accept,commit d args staged accept,after⟩,())
  for accept in [false,true] do
    let args : Slots := #[some (.byteView ⟨0,0,3⟩),some (.word 1),some (.word 2),
      some (.word (if accept then 1 else 0)),none]
    let bytes := (Array.replicate 96 (0 : UInt8)).set! 34 17
    let run ← IO.ofExcept (driver.run p {} 50 (Machine.frame q args) [] {regions := #[⟨bytes⟩]} ())
    let (.returned ok slots,after,_) := run.val | throw <| IO.userError "unexpected provider fault"
    let view ← IO.ofExcept (readByteView slots 0)
    unless ok == accept && view.start == 0 && view.length == 3 &&
        after.regions[0]!.data == (bytes.set! 32 1).set! 64 1 &&
        (readArg slots (.reg 4)).toOption == (if ok then some 2 else none) do
      throw <| IO.userError "provider changed the parent view, padding or result on refusal"

def main : IO Unit := do
  typedEdits
  liveEdits
  windows
  callbacks
  ownedCallback
  let p ← service
  guarded p
  exchange p
  checkProviders p
