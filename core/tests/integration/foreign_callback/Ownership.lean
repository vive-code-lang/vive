-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower
import Vive.Core.Reference.Provider
import Vive.Editor.Project
import Vive.Compiler.Load
import Vive.Compiler.Inspect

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
  let cut := [commit.decl.name,issue.decl.name,leaf.decl.name]
  unless Requires.check p sync cut && run.code.any (called ack.decl.name) &&
      (Requires.avoids? cut run (called ack.decl.name)).isSome do
    throw <| IO.userError "successful journal sync is not a prerequisite for acknowledgement"
  let changed := run.code.map fun i =>
    match i with
    | .step op yes _ => if called commit.decl.name i then .step op yes yes else i
    | _ => i
  let mutant := {run with graph := SSA.build run.decl changed (SSA.signatures (p.procs.map (·.decl)))}
  if (Requires.avoids? cut mutant (called ack.decl.name)).isSome then
    throw <| IO.userError "certified acknowledgement after commit refusal"
  IO.println "KV acknowledgement requires successful sync. Redirecting commit refusal invalidated the proof."

private def checkProviders (p : Checked) : IO Unit := do
  let providers := p.procs.filter (·.decl.nativeLeaf.isSome)
  for q in providers do
    discard <| IO.ofExcept <| Provider.certify (Compiler.Inspect.declarations p) p q
  IO.println s!"The linked KV service has {providers.length} direct provider declarations."
  for name in ["commit","os_sync_written","os_read_at","journal.execute","exchange","worker","service.main"] do
    let q ← bySource p name
    checkFrame p q
    IO.println s!"Frame covered for {name}."

private structure ServiceHost where
  request : List UInt8 := [0x56,0x4b,1,2,1,0,1,0,97,98]
  response : List UInt8 := []
  journal : List UInt8 := []
  store : Option Value := none
  stopped : Bool := false
  refuseSync : Bool := false
  events : List (String × UInt64) := []

/-- Deliver a one-byte key and value. Short writes force multiple
    calls to the real write loop. No file, socket or thread is opened. -/
private def os : Driver ServiceHost := fun d args mem host => do
  let mut staged := Array.replicate d.args.length (some (Value.word 5))
  let mut host := host
  let mut mem := mem
  let mut ok := true
  match d.foreignSymbol with
  | some "vv_atomic_load" => staged := staged.set! 1 (some (.word (if host.stopped then 1 else 0)))
  | some "vv_atomic_store" => host := {host with stopped := true}
  | some "vv_os_monotonic" => staged := staged.set! 0 (some (.word 0))
  | some "vv_os_wait" => staged := staged.set! 3 (some (.word 1))
  | some "vv_os_read" =>
    let v ← readByteView args 1
    let bytes := host.request.take v.length
    for (byte,index) in bytes.zipIdx do
      mem := RepeatedStores.writeField v mem index byte.toUInt64 .u8
    host := {host with request := host.request.drop bytes.length}
    staged := staged.set! 2 (some (.word bytes.length.toUInt64))
  | some "vv_shared_lock" =>
    let some value := host.store | throw "store already transferred"
    staged := staged.set! 2 (some value)
    host := {host with store := none}
  | some "vv_shared_unlock" =>
    unless host.store.isNone do throw "store returned twice"
    host := {host with store := args[1]!}
  | some "vv_os_write" =>
    let fd ← readArg args (.reg 0)
    let v ← readByteView args 2
    let bytes := (mem.regions[v.region]!.data.extract v.start (v.start + min 12 v.length)).toList
    if fd == 11 then host := {host with journal := host.journal ++ bytes}
    else if fd == 17 then host := {host with response := host.response ++ bytes}
    else throw "unexpected destination"
    staged := staged.set! 3 (some (.word bytes.length.toUInt64))
  | some "vv_os_sync" => ok := !host.refuseSync
  | _ => throw s!"unexpected provider {d.sourceName}"
  let out : Effect := ⟨ok,commit d args staged ok,mem⟩
  if let some obs := d.providerEffect.bind fun c => observe d [] c args out then
    if let some (.word fd) := obs.resource then
      host := {host with events := (obs.label,fd) :: host.events}
  return (out,host)

private def exchange (p : Checked) : IO Unit := do
  let init ← bySource p "index.init"
  let q ← bySource p "exchange"
  let m : Memory := {regions := #[⟨Array.replicate 22 0⟩, ⟨Array.replicate 12 0⟩]}
  let run ← IO.ofExcept (os.run p {} 1000 (Machine.frame init #[none]) [] m {})
  let (.returned true initial, mem, _) := run.val | throw <| IO.userError "index init failed"
  let index ← IO.ofExcept <| liveAt initial 0
  let store := Value.record [.record [.word 11,.word 0],index,.word 0]
  let args : Slots := #[some (.record [.word 17,.word 1]),some (.record [.word 19]),
    some (.record [.record [.word 23]]),some (.byteView ⟨0,0,22⟩),some (.byteView ⟨1,0,12⟩),none]
  for refused in [false,true] do
    let host := {store := some (.buffer 1 #[store]), refuseSync := refused : ServiceHost}
    let run ← IO.ofExcept (os.run p {} 20000 (Machine.frame q args) [] mem host)
    let (.returned true _, _, state) := run.val | throw <| IO.userError "exchange failed"
    let some (.buffer 1 items) := state.store | throw <| IO.userError "store still held"
    let [.record [_,_,.word failed]] := items.toList | throw <| IO.userError "lost store"
    let expected : List UInt8 := if refused then [3,0,0,0,0,0,0,0,0,0,0,0] else [0,0,0,0,1,0,0,0,0,0,0,0]
    let actions := state.events.reverse.filter (fun p => ["write","sync","lock.acquire","lock.release"].contains p.1)
    unless state.response == expected && state.stopped == refused && (failed != 0) == refused &&
        state.journal.length == 22 && state.request.isEmpty &&
        actions == [("lock.acquire",19),("write",11),("write",11),("sync",11),("lock.release",19),("write",17)] do
      throw <| IO.userError s!"unexpected exchange {state.response} {repr actions}"
    IO.println s!"KV exchange through Reference. Sync refused = {refused}, reply = {state.response}."

private def runCallbacks (p : Checked) : Driver Nat := fun driver inputs m turns => do
  let some (name,_) := driver.callback | throw "missing callback"
  let handler ← Machine.findProc p name
  let tails : List Slots ← match driver.foreignSymbol with
    | some "visit_lines" => do
      let data ← readByteView inputs 1
      if data.length == 0 then pure [] else
        pure <| [(0,1),(2,2),(5,3)].map fun (i,n) => #[some (.byteView ⟨data.region,i,n⟩),none]
    | some "call_weigh" =>
      pure [#[some (.reference (.record [.word 7,.word 65534])),some (.slice #[.word 3,.word 1] 0 2),none]]
    | _ => throw "unexpected callback driver"
  let mut current := inputs
  let mut mem := m
  let mut count := turns
  let mut success := true
  let mut total : UInt64 := 0
  for tail in tails do
    let args := callbackArgs current tail
    let (result,after) ← Machine.exec p {} 200 (Machine.frame handler args) [] mem
    let .returned ok slots := result | throw "callback fault"
    current := current.set! 0 slots[0]!
    count := count+1
    mem := after
    if !ok then
      success := false
      break
    total := total + (← readArg slots (.reg tail.size))
  let staged := Array.replicate inputs.size (some (.word total))
  return (⟨success,commit driver current staged success,mem⟩,count)

private def callbacks : IO Unit := do
  let data := "a\nbb\nccc".toUTF8
  let m : Memory := {regions := #[data]}
  for (file,name) in [("lines","score"),("typed","weighted")] do
    let prog ← Compiler.load ("tests/integration/foreign_callback/" ++ file ++ ".vive")
    let (p,_) ← IO.ofExcept (prog.prepareRoots name)
    let root ← IO.ofExcept (Machine.findProc p name)
    let some leaf := p.procs.find? (·.decl.callback.isSome) | throw <| IO.userError "missing driver"
    let source := Compiler.Inspect.declarations p
    discard <| IO.ofExcept (Provider.certify source p leaf)
    let escaping := {leaf with decl := {leaf.decl with foreignMode := .localCall}}
    if (Provider.certify source p escaping).isOk then throw <| IO.userError "accepted escaping callback"
    checkFrame p root
    let samples : List (Slots × Nat × Option UInt64) :=
      if file == "lines" then [
        (#[some (.byteView ⟨0,0,8⟩),some (.word 3),none],3,some 17),
        (#[some (.byteView ⟨0,0,8⟩),some (.word 2),none],3,none),
        (#[some (.byteView ⟨0,0,0⟩),some (.word 0),none],0,some 0)]
      else [(#[some (.word 21),none],1,some 42)]
    for (args,count,result) in samples do
      let run ← IO.ofExcept ((runCallbacks p).run p {} 500 (Machine.frame root args) [] m 0)
      let (.returned ok slots,_,calls) := run.val | throw <| IO.userError "unexpected callback fault"
      unless calls == count && ok == result.isSome &&
          (readArg slots (.reg (args.size-1))).toOption == result do
        throw <| IO.userError "unexpected callback return"
    IO.println s!"{name} callback certified and replayed."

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

def main : IO Unit := do
  windows
  callbacks
  let p ← service
  guarded p
  exchange p
  checkProviders p
